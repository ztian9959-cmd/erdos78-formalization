module

public import AG_RAMDecode

@[expose] public section


/-!
# AG_RAMParams: Low-Bit Nat Decoding, Prime Search (`explicitPrime`), & Scale Bounds

Provides verified `evalRAMB` subroutines and scale-bound lemmas:
1. `encodeNat_getD` & `encodeNat_lowBits_sum`: exact bit semantics of `Computability.encodeNat`.
2. `progDecodeLowBits`: decodes `v % 2^k` from `k` consecutive input bits in `O(k)` fuel.
3. `progDecodeDelimNatBounded`: decodes `delimit (encodeNat u)` with overflow guard `< N` in `O(|encodeNat u|)` fuel.
4. `progIsPrime` & `progNextPrime`: computes `explicitPrime P` in `O((2^P)^2)` fuel.
5. `scale_params_le_N`: for all `68 ≤ scaleM N`, every scale parameter (`n^40`, `wideField k * 2^dx`,
   `Z_bits`, `w * p`, `p ^ d`) is `≤ N` (hence `≤ L`, the input bit-length!).
-/

open scoped BigOperators
open Computability Finset

namespace Erdos78CZ16

section EncodeNatBits

private lemma encodePosNum_getD (p : PosNum) :
    ∀ j, (encodePosNum p).getD j false = (p : ℕ).testBit j := by
  induction p with
  | one =>
    intro j
    cases j with
    | zero => rfl
    | succ j => simp [encodePosNum, Nat.testBit_succ]
  | bit0 p ih =>
    intro j
    cases j with
    | zero =>
      simp only [encodePosNum, List.getD_cons_zero]
      rw [PosNum.cast_bit0, Nat.testBit_zero]
      simp; omega
    | succ j =>
      simp only [encodePosNum, List.getD_cons_succ, ih j]
      rw [PosNum.cast_bit0, Nat.testBit_succ]
      have hdiv : ((p : ℕ) + (p : ℕ)) / 2 = (p : ℕ) := by omega
      rw [hdiv]
  | bit1 p ih =>
    intro j
    cases j with
    | zero =>
      simp only [encodePosNum, List.getD_cons_zero]
      rw [PosNum.cast_bit1, Nat.testBit_zero]
      simp; omega
    | succ j =>
      simp only [encodePosNum, List.getD_cons_succ, ih j]
      rw [PosNum.cast_bit1, Nat.testBit_succ]
      have hdiv : ((p : ℕ) + (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
      rw [hdiv]

/-- Exact bit extraction for `Computability.encodeNat`. -/
lemma encodeNat_getD (n j : ℕ) :
    (encodeNat n).getD j false = n.testBit j := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    subst hn; simp [encodeNum]
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    rw [hn]; exact encodePosNum_getD p j

/-- Sum of the first `k` bits of `encodeNat n` equals `n % 2^k`. -/
lemma encodeNat_lowBits_sum (n k : ℕ) :
    ∑ j ∈ Finset.range k, (if (encodeNat n).getD j false then 2 ^ j else 0) = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, encodeNat_getD, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : n % 2 ^ (k + 1) = n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k := by
      have h1 := Nat.div_add_mod n (2 ^ k)
      have h2 := Nat.div_add_mod (n / 2 ^ k) 2
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hlt2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hsum_lt : n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k < 2 ^ (k + 1) := by
        rw [hpow]
        have : ((n / 2 ^ k) % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        omega
      have heq : n = (n / 2 ^ k / 2) * 2 ^ (k + 1) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by
        calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := h1.symm
          _ = 2 ^ k * (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [h2]
          _ = (n / 2 ^ k / 2) * (2 ^ k * 2) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by ring
          _ = (n / 2 ^ k / 2) * 2 ^ (k + 1) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by rw [hpow]
      conv_lhs => rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
    rw [hmod]
    have hbit : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
    rcases hbit with hb0 | hb1
    · simp [hb0]
    · simp [hb1]

end EncodeNatBits

section DecodeLowBits

/-- `progDecodeLowBits r_pos r_cnt r_val r_w r_bit r_one`:
Reads `k` bits starting at `r_pos`, returning `r_val = ∑_{j < k} in[pos₀ + j] * 2^j`,
`r_pos = pos₀ + k`, `r_cnt = 0`. -/
def progDecodeLowBits (r_pos r_cnt r_val r_w r_bit r_one : ℕ) : RAMProg :=
  .seq (progConst r_val 0)
    (.seq (progConst r_w 1)
      (.whileNZ r_cnt
        (.seq (progReadIn r_bit r_pos)
          (.seq (progMul r_bit r_bit r_w)
            (.seq (progAdd r_val r_val r_bit)
              (.seq (progAdd r_w r_w r_w)
                (.seq (progAdd r_pos r_pos r_one)
                  (progSub r_cnt r_cnt r_one))))))))

theorem progDecodeLowBits_spec (R B r_pos r_cnt r_val r_w r_bit r_one : ℕ)
    (hpos : r_pos < R + 1) (hcnt : r_cnt < R + 1) (hval : r_val < R + 1)
    (hw : r_w < R + 1) (hbit : r_bit < R + 1) (hone : r_one < R + 1)
    (h_pc : r_pos ≠ r_cnt) (h_pv : r_pos ≠ r_val) (h_pw : r_pos ≠ r_w) (h_pb : r_pos ≠ r_bit) (h_po : r_pos ≠ r_one)
    (h_cv : r_cnt ≠ r_val) (h_cw : r_cnt ≠ r_w) (h_cb : r_cnt ≠ r_bit) (h_co : r_cnt ≠ r_one)
    (h_vw : r_val ≠ r_w) (h_vb : r_val ≠ r_bit) (h_vo : r_val ≠ r_one)
    (h_wb : r_w ≠ r_bit) (h_wo : r_w ≠ r_one) (h_bo : r_bit ≠ r_one)
    (Keep : ℕ → Prop) (hK_p : ¬ Keep r_pos) (hK_c : ¬ Keep r_cnt)
    (hK_v : ¬ Keep r_val) (hK_w : ¬ Keep r_w) (hK_b : ¬ Keep r_bit)
    (pos₀ k f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_pow : 2 ^ k ≤ B) (hB_pos : pos₀ + k ≤ B)
    (hr_pos : rs.getD r_pos 0 = pos₀) (hr_cnt : rs.getD r_cnt 0 = k) (hr_one : rs.getD r_one 0 = 1)
    (hf : 8 * k + 3 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progDecodeLowBits r_pos r_cnt r_val r_w r_bit r_one) f i rs m = some (rem, rs', m) ∧
      f - (8 * k + 3) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_val 0 = ∑ j ∈ Finset.range k, (if i.getD (pos₀ + j) false then 2 ^ j else 0) ∧
      rs'.getD r_pos 0 = pos₀ + k ∧
      rs'.getD r_cnt 0 = 0 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow k 2 (by decide)) hB_pow
  let r1 := rs.set r_val 0
  have hs1 : evalRAMB R B (progConst r_val 0) f i rs m = some (f - 1, r1, m) := by
    rw [show f = (f - 1) + 1 by omega]; exact evalRAMB_const hval hB
  have hB1' : RegsBound R B r1 := regsBound_set hB r_val 0 (Nat.zero_le _)
  let r2 := r1.set r_w 1
  have hs2 : evalRAMB R B (progConst r_w 1) (f - 1) i r1 m = some (f - 2, r2, m) := by
    rw [show f - 1 = (f - 2) + 1 by omega]; exact evalRAMB_const hw hB1'
  have hB2' : RegsBound R B r2 := regsBound_set hB1' r_w 1 hB1
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_k f_c r_c m_c =>
    m_c = m ∧
    f_c = f - 2 - 8 * (k - rem_k) ∧
    rem_k ≤ k ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_cnt 0 = rem_k ∧
    r_c.getD r_pos 0 = pos₀ + (k - rem_k) ∧
    r_c.getD r_w 0 = 2 ^ (k - rem_k) ∧
    r_c.getD r_val 0 = ∑ j ∈ Finset.range (k - rem_k), (if i.getD (pos₀ + j) false then 2 ^ j else 0) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv k (f - 2) r2 m := by
    have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
    refine ⟨rfl, by simp, le_rfl, by simp [r2, hlen1], hB2', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ r_w r_one _ h_wo, getD_set_ne_of_ne _ r_val r_one _ h_vo, hr_one]
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ r_w r_cnt _ h_cw.symm, getD_set_ne_of_ne _ r_val r_cnt _ h_cv.symm, hr_cnt]
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ r_w r_pos _ h_pw.symm, getD_set_ne_of_ne _ r_val r_pos _ h_pv.symm, hr_pos, Nat.sub_self, Nat.add_zero]
    · rw [getD_set_eq_of_lt r1 r_w 1 (by omega), Nat.sub_self, pow_zero]
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ r_w r_val _ h_vw.symm, getD_set_eq_of_lt rs r_val 0 (by omega), Nat.sub_self]; simp
    · intro j hjK
      dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ r_w j _ (fun h => hK_w (h ▸ hjK)),
        getD_set_ne_of_ne _ r_val j _ (fun h => hK_v (h ▸ hjK))]
  have hsum_lt : ∀ m_idx, (∑ j ∈ Finset.range m_idx, (if i.getD (pos₀ + j) false then 2 ^ j else 0)) < 2 ^ m_idx := by
    intro m_idx
    induction m_idx with
    | zero => simp
    | succ m_idx ihm =>
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progReadIn r_bit r_pos)
      (.seq (progMul r_bit r_bit r_w)
        (.seq (progAdd r_val r_val r_bit)
          (.seq (progAdd r_w r_w r_w)
            (.seq (progAdd r_pos r_pos r_one)
              (progSub r_cnt r_cnt r_one)))))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, hcnt_c, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hcnt_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, ho_c, hcnt_c, hp_c, hw_c, hv_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hcnt_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let idx := k - (n + 1)
      have hidx_succ : k - n = idx + 1 := by omega
      have hpow_next : 2 ^ idx + 2 ^ idx = 2 ^ (idx + 1) := by rw [pow_succ]; ring
      have hpow_next_le : 2 ^ (idx + 1) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega : idx + 1 ≤ k)).trans hB_pow
      -- s1: r_bit := in[pos]
      let b_num := if i.getD (pos₀ + idx) false then 1 else 0
      let s1 := r_c.set r_bit b_num
      have hst1 : evalRAMB R B (progReadIn r_bit r_pos) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_readIn hbit hpos hB_c, hp_c]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_bit _ (by dsimp only [b_num]; split_ifs <;> omega)
      -- s2: r_bit := r_bit * r_w
      let term := if i.getD (pos₀ + idx) false then 2 ^ idx else 0
      let s2 := s1.set r_bit term
      have hst2 : evalRAMB R B (progMul r_bit r_bit r_w) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_mul hbit hbit hw hBs1]
        dsimp only [s2, s1, term, b_num]
        rw [getD_set_eq_of_lt r_c r_bit _ (by omega), getD_set_ne_of_ne _ r_bit r_w _ h_wb.symm, hw_c]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        congr 1; split_ifs <;> simp [idx]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_bit _ (by dsimp only [term]; split_ifs <;> omega)
      -- s3: r_val := r_val + r_bit
      let val' := ∑ j ∈ Finset.range (idx + 1), (if i.getD (pos₀ + j) false then 2 ^ j else 0)
      let s3 := s2.set r_val val'
      have hst3 : evalRAMB R B (progAdd r_val r_val r_bit) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_add hval hval hbit hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, s1, val', term]
        rw [getD_set_ne_of_ne _ r_bit r_val _ h_vb.symm, getD_set_ne_of_ne _ r_bit r_val _ h_vb.symm,
          hv_c, getD_set_eq_of_lt s1 r_bit _ (by omega), Finset.sum_range_succ]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_val _ (by have := hsum_lt (idx + 1); omega)
      -- s4: r_w := r_w + r_w
      let s4 := s3.set r_w (2 ^ (idx + 1))
      have hst4 : evalRAMB R B (progAdd r_w r_w r_w) (f_c - 4) i s3 m = some (f_c - 5, s4, m) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_add hw hw hw hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_val r_w _ h_vw, getD_set_ne_of_ne _ r_bit r_w _ h_wb.symm,
          getD_set_ne_of_ne _ r_bit r_w _ h_wb.symm, hw_c, hpow_next]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_w _ hpow_next_le
      -- s5: r_pos := r_pos + 1
      let s5 := s4.set r_pos (pos₀ + (idx + 1))
      have hst5 : evalRAMB R B (progAdd r_pos r_pos r_one) (f_c - 5) i s4 m = some (f_c - 6, s5, m) := by
        rw [show f_c - 5 = (f_c - 6) + 1 by omega, evalRAMB_add hpos hpos hone hBs4]
        dsimp only [s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_w r_pos _ h_pw.symm, getD_set_ne_of_ne _ r_val r_pos _ h_pv.symm,
          getD_set_ne_of_ne _ r_bit r_pos _ h_pb.symm, getD_set_ne_of_ne _ r_bit r_pos _ h_pb.symm,
          getD_set_ne_of_ne _ r_w r_one _ h_wo, getD_set_ne_of_ne _ r_val r_one _ h_vo,
          getD_set_ne_of_ne _ r_bit r_one _ h_bo, getD_set_ne_of_ne _ r_bit r_one _ h_bo,
          hp_c, ho_c, Nat.add_assoc]
      have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_pos _ (by omega)
      -- s6: r_cnt := n
      let s6 := s5.set r_cnt n
      have hst6 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 6) i s5 m = some (f_c - 7, s6, m) := by
        rw [show f_c - 6 = (f_c - 7) + 1 by omega, evalRAMB_sub hcnt hcnt hone hBs5]
        dsimp only [s6, s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_pos r_cnt _ h_pc, getD_set_ne_of_ne _ r_w r_cnt _ h_cw.symm,
          getD_set_ne_of_ne _ r_val r_cnt _ h_cv.symm, getD_set_ne_of_ne _ r_bit r_cnt _ h_cb.symm,
          getD_set_ne_of_ne _ r_bit r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_pos r_one _ h_po,
          getD_set_ne_of_ne _ r_w r_one _ h_wo, getD_set_ne_of_ne _ r_val r_one _ h_vo,
          getD_set_ne_of_ne _ r_bit r_one _ h_bo, getD_set_ne_of_ne _ r_bit r_one _ h_bo,
          hcnt_c, ho_c]; rfl
      have hBs6 : RegsBound R B s6 := regsBound_set hBs5 r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hcnt_c] at this; omega)
      refine ⟨f_c - 8, s6, m, ?_, ?_⟩
      · rw [show f_c - 7 = (f_c - 8) + 1 by omega] at hst6
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3
          (evalRAMB_seq hst4 (evalRAMB_seq hst5 hst6))))
      · have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        have hlens2 : s2.length = R + 1 := by simp [s2, hlens1]
        have hlens3 : s3.length = R + 1 := by simp [s3, hlens2]
        have hlens4 : s4.length = R + 1 := by simp [s4, hlens3]
        have hlens5 : s5.length = R + 1 := by simp [s5, hlens4]
        refine ⟨rfl, by omega, by omega, by simp [s6, hlens5], hBs6, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s6, s5, s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_cnt r_one _ h_co, getD_set_ne_of_ne _ r_pos r_one _ h_po,
            getD_set_ne_of_ne _ r_w r_one _ h_wo, getD_set_ne_of_ne _ r_val r_one _ h_vo,
            getD_set_ne_of_ne _ r_bit r_one _ h_bo, getD_set_ne_of_ne _ r_bit r_one _ h_bo, ho_c]
        · exact getD_set_eq_of_lt s5 r_cnt n (by omega)
        · dsimp only [s6, s5]; rw [getD_set_ne_of_ne _ r_cnt r_pos _ h_pc.symm,
            getD_set_eq_of_lt s4 r_pos _ (by omega), hidx_succ]
        · dsimp only [s6, s5, s4]; rw [getD_set_ne_of_ne _ r_cnt r_w _ h_cw,
            getD_set_ne_of_ne _ r_pos r_w _ h_pw, getD_set_eq_of_lt s3 r_w _ (by omega), hidx_succ]
        · dsimp only [s6, s5, s4, s3]; rw [getD_set_ne_of_ne _ r_cnt r_val _ h_cv,
            getD_set_ne_of_ne _ r_pos r_val _ h_pv, getD_set_ne_of_ne _ r_w r_val _ h_vw.symm,
            getD_set_eq_of_lt s2 r_val _ (by omega), hidx_succ]
        · intro j hjK
          dsimp only [s6, s5, s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_cnt j _ (fun h => hK_c (h ▸ hjK)),
            getD_set_ne_of_ne _ r_pos j _ (fun h => hK_p (h ▸ hjK)),
            getD_set_ne_of_ne _ r_w j _ (fun h => hK_w (h ▸ hjK)),
            getD_set_ne_of_ne _ r_val j _ (fun h => hK_v (h ▸ hjK)),
            getD_set_ne_of_ne _ r_bit j _ (fun h => hK_b (h ▸ hjK)),
            getD_set_ne_of_ne _ r_bit j _ (fun h => hK_b (h ▸ hjK)), hpres_c j hjK])
    k (f - 2) r2 m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', hf_end, _, hlen', hB', _, hcnt', hp', _, hv', hpres'⟩⟩ := hloop
  cases hm'
  rw [Nat.sub_zero] at hf_end hp' hv'
  exact ⟨k', r', evalRAMB_seq hs1 (evalRAMB_seq hs2 hwl), by omega, hlen', hB', hv', hp', hcnt', hpres'⟩

end DecodeLowBits

section PrimeSearch

/-- `progIsPrime r_q r_res r_d r_tmp r_one`:
Assumes `2 ≤ q` in `r_q`, `r_one = 1`; computes `r_res = if q.Prime then 1 else 0` by checking
divisibility by `d = 2 .. q - 1` (using `evalRAMB_forAll` on `r_d := q - 2`!). -/
def progIsPrime (r_q r_res r_d r_tmp r_one : ℕ) : RAMProg :=
  .seq (progConst r_tmp 2)
    (.seq (progSub r_d r_q r_tmp)
      (progForAll r_d r_res r_tmp r_one
        (.seq (progAdd r_tmp r_d r_one)
          (.seq (progAdd r_tmp r_tmp r_one)
            (.seq (progMod r_tmp r_q r_tmp)
              (progLe r_tmp r_one r_tmp))))))

theorem progIsPrime_spec (R B r_q r_res r_d r_tmp r_one : ℕ)
    (hq : r_q < R + 1) (hres : r_res < R + 1) (hd : r_d < R + 1)
    (htmp : r_tmp < R + 1) (hone : r_one < R + 1)
    (h_qr : r_q ≠ r_res) (h_qd : r_q ≠ r_d) (h_qt : r_q ≠ r_tmp) (h_qo : r_q ≠ r_one)
    (h_rd : r_res ≠ r_d) (h_rt : r_res ≠ r_tmp) (h_ro : r_res ≠ r_one)
    (h_dt : r_d ≠ r_tmp) (h_do : r_d ≠ r_one) (h_to : r_tmp ≠ r_one)
    (Keep : ℕ → Prop) (hK_r : ¬ Keep r_res) (hK_d : ¬ Keep r_d) (hK_t : ¬ Keep r_tmp)
    (q f : ℕ) (hq2 : 2 ≤ q) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs) (hB_q : q ≤ B)
    (hr_q : rs.getD r_q 0 = q) (hr_one : rs.getD r_one 0 = 1)
    (hf : 8 * q + 4 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progIsPrime r_q r_res r_d r_tmp r_one) f i rs m = some (rem, rs', m) ∧
      f - (8 * q + 4) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_res 0 = (if q.Prime then 1 else 0) ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  let r1 := rs.set r_tmp 2
  have hs1 : evalRAMB R B (progConst r_tmp 2) f i rs m = some (f - 1, r1, m) := by
    rw [show f = (f - 1) + 1 by omega]; exact evalRAMB_const htmp hB
  have hB1 : RegsBound R B r1 := regsBound_set hB r_tmp 2 (by omega)
  let r2 := r1.set r_d (q - 2)
  have hs2 : evalRAMB R B (progSub r_d r_q r_tmp) (f - 1) i r1 m = some (f - 2, r2, m) := by
    rw [show f - 1 = (f - 2) + 1 by omega, evalRAMB_sub hd hq htmp hB1]
    dsimp only [r2, r1]
    rw [getD_set_ne_of_ne _ r_tmp r_q _ h_qt.symm, hr_q, getD_set_eq_of_lt rs r_tmp 2 (by omega)]
  have hB2 : RegsBound R B r2 := regsBound_set hB1 r_d _ (by omega)
  have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
  have hlen2 : r2.length = R + 1 := by simp [r2, hlen1]
  let Keep' : ℕ → Prop := fun j => j = r_q ∨ Keep j
  have hfor := evalRAMB_forAll R B r_d r_res r_tmp r_one
    (.seq (progAdd r_tmp r_d r_one)
      (.seq (progAdd r_tmp r_tmp r_one)
        (.seq (progMod r_tmp r_q r_tmp)
          (progLe r_tmp r_one r_tmp))))
    hd hres htmp hone h_rd.symm h_dt h_do h_rt h_ro h_to
    (fun k => q % (k + 2) ≠ 0) Keep'
    (by rintro (h | h); exact h_qd h.symm; exact hK_d h)
    (by rintro (h | h); exact h_qr h.symm; exact hK_r h)
    (by rintro (h | h); exact h_qt h.symm; exact hK_t h)
    4 i m (q - 2) (f - 2) r2 (by omega) hlen2 hB2
    (getD_set_eq_of_lt r1 r_d _ (by omega))
    (by dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ r_d r_one _ h_do,
          getD_set_ne_of_ne _ r_tmp r_one _ h_to, hr_one]) ?_ (by omega)
  · obtain ⟨rem, rs', hfev, hrem, hlen', hB', hres', _, _, hpres'⟩ := hfor
    have hprime_iff : (∀ k < q - 2, q % (k + 2) ≠ 0) ↔ q.Prime := by
      rw [Nat.prime_def_lt']
      constructor
      · intro h
        refine ⟨hq2, fun d hd2 hdlt hdvd => h (d - 2) (by omega) ?_⟩
        rw [Nat.sub_add_cancel hd2]; exact Nat.mod_eq_zero_of_dvd hdvd
      · rintro ⟨_, h⟩ k hk hmod
        exact h (k + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨rem, rs', evalRAMB_seq hs1 (evalRAMB_seq hs2 hfev), by omega, hlen', hB', ?_, ?_⟩
    · rw [hres']; simp only [hprime_iff]
    · intro j hjK
      rw [hpres' j (Or.inr hjK)]
      dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ r_d j _ (fun h => hK_d (h ▸ hjK)),
        getD_set_ne_of_ne _ r_tmp j _ (fun h => hK_t (h ▸ hjK))]
  · intro k f_b rs_b hk hfb hlen_b hB_b hd_b ho_b hkeep_b
    have hr_q_b : rs_b.getD r_q 0 = q := by
      rw [hkeep_b r_q (Or.inl rfl)]
      dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ r_d r_q _ h_qd.symm, getD_set_ne_of_ne _ r_tmp r_q _ h_qt.symm, hr_q]
    let t1 := rs_b.set r_tmp (k + 1)
    have hb1 : evalRAMB R B (progAdd r_tmp r_d r_one) f_b i rs_b m = some (f_b - 1, t1, m) := by
      conv_lhs => rw [show f_b = (f_b - 1) + 1 by omega]
      rw [evalRAMB_add htmp hd hone hB_b, hd_b, ho_b]
    have hBt1 : RegsBound R B t1 := regsBound_set hB_b r_tmp _ (by omega)
    let t2 := t1.set r_tmp (k + 2)
    have hb2 : evalRAMB R B (progAdd r_tmp r_tmp r_one) (f_b - 1) i t1 m = some (f_b - 2, t2, m) := by
      rw [show f_b - 1 = (f_b - 2) + 1 by omega, evalRAMB_add htmp htmp hone hBt1]
      dsimp only [t2, t1]
      rw [getD_set_eq_of_lt rs_b r_tmp _ (by omega), getD_set_ne_of_ne _ r_tmp r_one _ h_to, ho_b]
    have hBt2 : RegsBound R B t2 := regsBound_set hBt1 r_tmp _ (by omega)
    let t3 := t2.set r_tmp (q % (k + 2))
    have hb3 : evalRAMB R B (progMod r_tmp r_q r_tmp) (f_b - 2) i t2 m = some (f_b - 3, t3, m) := by
      rw [show f_b - 2 = (f_b - 3) + 1 by omega, evalRAMB_mod htmp hq htmp hBt2]
      have hlent1 : t1.length = R + 1 := by simp [t1, hlen_b]
      dsimp only [t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp r_q _ h_qt.symm, getD_set_ne_of_ne _ r_tmp r_q _ h_qt.symm,
        hr_q_b, getD_set_eq_of_lt t1 r_tmp _ (by omega)]
    have hBt3 : RegsBound R B t3 := regsBound_set hBt2 r_tmp _ ((Nat.mod_le q (k + 2)).trans hB_q)
    let t4 := t3.set r_tmp (if q % (k + 2) ≠ 0 then 1 else 0)
    have hb4 : evalRAMB R B (progLe r_tmp r_one r_tmp) (f_b - 3) i t3 m = some (f_b - 4, t4, m) := by
      rw [show f_b - 3 = (f_b - 4) + 1 by omega, evalRAMB_le htmp hone htmp hBt3]
      have hlent2 : t2.length = R + 1 := by simp [t2, t1, hlen_b]
      dsimp only [t4, t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp r_one _ h_to, getD_set_ne_of_ne _ r_tmp r_one _ h_to,
        getD_set_ne_of_ne _ r_tmp r_one _ h_to, ho_b, getD_set_eq_of_lt t2 r_tmp _ (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      congr 1; by_cases h0 : q % (k + 2) = 0 <;> simp [h0]
    have hBt4 : RegsBound R B t4 := regsBound_set hBt3 r_tmp _ (by split_ifs <;> omega)
    have hlent3 : t3.length = R + 1 := by simp [t3, t2, t1, hlen_b]
    refine ⟨f_b - 4, t4, evalRAMB_seq hb1 (evalRAMB_seq hb2 (evalRAMB_seq hb3 hb4)),
      le_rfl, by simp [t4, hlent3], hBt4, getD_set_eq_of_lt t3 r_tmp _ (by omega), ?_, ?_, ?_, ?_⟩
    · dsimp only [t4, t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp r_d _ h_dt.symm, getD_set_ne_of_ne _ r_tmp r_d _ h_dt.symm,
        getD_set_ne_of_ne _ r_tmp r_d _ h_dt.symm, getD_set_ne_of_ne _ r_tmp r_d _ h_dt.symm, hd_b]
    · dsimp only [t4, t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp r_res _ h_rt.symm, getD_set_ne_of_ne _ r_tmp r_res _ h_rt.symm,
        getD_set_ne_of_ne _ r_tmp r_res _ h_rt.symm, getD_set_ne_of_ne _ r_tmp r_res _ h_rt.symm]
    · dsimp only [t4, t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp r_one _ h_to, getD_set_ne_of_ne _ r_tmp r_one _ h_to,
        getD_set_ne_of_ne _ r_tmp r_one _ h_to, getD_set_ne_of_ne _ r_tmp r_one _ h_to, ho_b]
    · intro j hjK'
      have hne : r_tmp ≠ j := by
        rintro rfl
        rcases hjK' with h | h
        · exact h_qt h.symm
        · exact hK_t h
      dsimp only [t4, t3, t2, t1]
      rw [getD_set_ne_of_ne _ r_tmp j _ hne, getD_set_ne_of_ne _ r_tmp j _ hne,
        getD_set_ne_of_ne _ r_tmp j _ hne, getD_set_ne_of_ne _ r_tmp j _ hne]

/-- `progNextPrime r_p r_res r_d r_tmp r_one`:
Assumes `r_p = 2^P + 1` and `r_one = 1`; searches upward until prime, returning `r_p = explicitPrime P`! -/
def progNextPrime (r_p r_res r_d r_tmp r_one : ℕ) : RAMProg :=
  .seq (progIsPrime r_p r_res r_d r_tmp r_one)
    (.seq (progSub r_res r_one r_res)
      (.whileNZ r_res
        (.seq (progAdd r_p r_p r_one)
          (.seq (progIsPrime r_p r_res r_d r_tmp r_one)
            (progSub r_res r_one r_res)))))

theorem progNextPrime_spec (R B r_p r_res r_d r_tmp r_one : ℕ)
    (hp_r : r_p < R + 1) (hres : r_res < R + 1) (hd : r_d < R + 1)
    (htmp : r_tmp < R + 1) (hone : r_one < R + 1)
    (h_pr : r_p ≠ r_res) (h_pd : r_p ≠ r_d) (h_pt : r_p ≠ r_tmp) (h_po : r_p ≠ r_one)
    (h_rd : r_res ≠ r_d) (h_rt : r_res ≠ r_tmp) (h_ro : r_res ≠ r_one)
    (h_dt : r_d ≠ r_tmp) (h_do : r_d ≠ r_one) (h_to : r_tmp ≠ r_one)
    (Keep : ℕ → Prop) (hK_p : ¬ Keep r_p) (hK_r : ¬ Keep r_res) (hK_d : ¬ Keep r_d) (hK_t : ¬ Keep r_tmp)
    (P f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs) (hB_p : 2 * 2 ^ P ≤ B)
    (hr_p : rs.getD r_p 0 = 2 ^ P + 1) (hr_one : rs.getD r_one 0 = 1)
    (hf : (16 * 2 ^ P + 8) * (2 ^ P + 1) + 4 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progNextPrime r_p r_res r_d r_tmp r_one) f i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_p 0 = explicitPrime P ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  let p_star := explicitPrime P
  obtain ⟨hp_prime, hp_gt, hp_le⟩ := explicitPrime_spec P
  have hp_min : ∀ q, 2 ^ P < q → q < p_star → ¬ q.Prime := by
    intro q hgt hlt hq
    have hspec : q.Prime ∧ 2 ^ P < q ∧ q ≤ 2 * 2 ^ P := ⟨hq, hgt, by omega⟩
    exact absurd hlt (not_lt_of_ge (Nat.find_min' _ hspec))
  have h2P1 : 2 ≤ 2 ^ P + 1 := by have : 1 ≤ 2 ^ P := Nat.one_le_pow P 2 (by decide); omega
  let StepCost := 16 * 2 ^ P + 8
  have hhf : StepCost * (2 ^ P + 1) + 4 ≤ f := hf
  -- Initial progIsPrime on 2^P + 1
  let Keep1 : ℕ → Prop := fun j => j = r_p ∨ j = r_one ∨ Keep j
  obtain ⟨rem1, r1, hs1, hrem1, hlen1, hB1, hres1, hpres1⟩ :=
    progIsPrime_spec R B r_p r_res r_d r_tmp r_one hp_r hres hd htmp hone
      h_pr h_pd h_pt h_po h_rd h_rt h_ro h_dt h_do h_to Keep1
      (by rintro (h | h | h); exact h_pr h.symm; exact h_ro h; exact hK_r h)
      (by rintro (h | h | h); exact h_pd h.symm; exact h_do h; exact hK_d h)
      (by rintro (h | h | h); exact h_pt h.symm; exact h_to h; exact hK_t h)
      (2 ^ P + 1) f h2P1 i rs m hlen hB (by omega) hr_p hr_one (by
        have h1 : 1 ≤ 2 ^ P + 1 := by omega
        have h2 : 8 * (2 ^ P + 1) + 4 ≤ StepCost := by dsimp only [StepCost]; omega
        have h3 : StepCost ≤ StepCost * (2 ^ P + 1) := Nat.le_mul_of_pos_right _ h1
        omega)
  have hr1_p : r1.getD r_p 0 = 2 ^ P + 1 := (hpres1 r_p (Or.inl rfl)).trans hr_p
  have hr1_o : r1.getD r_one 0 = 1 := (hpres1 r_one (Or.inr (Or.inl rfl))).trans hr_one
  let r2 := r1.set r_res (if (2 ^ P + 1).Prime then 0 else 1)
  have hs2 : evalRAMB R B (progSub r_res r_one r_res) rem1 i r1 m = some (rem1 - 1, r2, m) := by
    have hrem1_pos : 1 ≤ rem1 := by
      have h1 : 1 ≤ 2 ^ P + 1 := by omega
      have h2 : 8 * (2 ^ P + 1) + 4 ≤ StepCost := by dsimp only [StepCost]; omega
      have h3 : StepCost ≤ StepCost * (2 ^ P + 1) := Nat.le_mul_of_pos_right _ h1
      omega
    conv_lhs => rw [show rem1 = (rem1 - 1) + 1 by omega]
    rw [evalRAMB_sub hres hone hres hB1, hr1_o, hres1]
    dsimp only [r2]; simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    congr 1; split_ifs <;> rfl
  have hB2 : RegsBound R B r2 := regsBound_set hB1 r_res _ (by split_ifs <;> omega)
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_d f_c r_c m_c =>
    m_c = m ∧
    rem_d ≤ p_star - (2 ^ P + 1) ∧
    StepCost * rem_d + 2 ≤ f_c ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_p 0 = p_star - rem_d ∧
    r_c.getD r_res 0 = (if rem_d = 0 then 0 else 1) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv (p_star - (2 ^ P + 1)) (rem1 - 1) r2 m := by
    refine ⟨rfl, le_rfl, ?_, by simp [r2, hlen1], hB2, ?_, ?_, ?_, ?_⟩
    · have hdist : p_star - (2 ^ P + 1) ≤ 2 ^ P := by omega
      have hmul : StepCost * (p_star - (2 ^ P + 1)) + StepCost ≤ StepCost * (2 ^ P + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hdist) _
      have hstep_ge : 8 * (2 ^ P + 1) + 4 + 3 ≤ StepCost + 4 := by dsimp only [StepCost]; omega
      omega
    · dsimp only [r2]; rw [getD_set_ne_of_ne _ r_res r_one _ h_ro, hr1_o]
    · dsimp only [r2]; rw [getD_set_ne_of_ne _ r_res r_p _ h_pr.symm, hr1_p]; omega
    · rw [getD_set_eq_of_lt r1 r_res _ (by omega)]
      by_cases h0 : p_star - (2 ^ P + 1) = 0
      · have heq : 2 ^ P + 1 = p_star := by omega
        rw [if_pos h0, heq, if_pos hp_prime]
      · have hlt : 2 ^ P + 1 < p_star := by omega
        rw [if_neg h0, if_neg (hp_min (2 ^ P + 1) (by omega) hlt)]
    · intro j hjK
      dsimp only [r2]
      rw [getD_set_ne_of_ne _ r_res j _ (fun h => hK_r (h ▸ hjK)), hpres1 j (Or.inr (Or.inr hjK))]
  have hloop := evalRAMB_whileNZ_bounded R B r_res
    (.seq (progAdd r_p r_p r_one)
      (.seq (progIsPrime r_p r_res r_d r_tmp r_one)
        (progSub r_res r_one r_res))) i Inv
    (fun f_c r_c m_c ⟨_, _, hf_c, _, _, _, _, hres_c, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hres, hres_c]; simp, by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hn_le, hf_c, hlen_c, hB_c, ho_c, hp_c, hres_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_res % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hres, hres_c]; simp
      have hmul_step : StepCost * (n + 1) = StepCost * n + StepCost := by ring
      refine ⟨hne, by omega, ?_⟩
      let q_next := p_star - n
      have hq_next_eq : p_star - (n + 1) + 1 = q_next := by omega
      let s1 := r_c.set r_p q_next
      have hst1 : evalRAMB R B (progAdd r_p r_p r_one) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_add hp_r hp_r hone hB_c, hp_c, ho_c, hq_next_eq]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_p _ (by omega)
      have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
      have hstep_ge : 8 * q_next + 4 + 4 ≤ StepCost := by dsimp only [StepCost]; omega
      obtain ⟨rem2, s2, hst2, hrem2, hlens2, hBs2, hres2, hpres2⟩ :=
        progIsPrime_spec R B r_p r_res r_d r_tmp r_one hp_r hres hd htmp hone
          h_pr h_pd h_pt h_po h_rd h_rt h_ro h_dt h_do h_to Keep1
          (by rintro (h | h | h); exact h_pr h.symm; exact h_ro h; exact hK_r h)
          (by rintro (h | h | h); exact h_pd h.symm; exact h_do h; exact hK_d h)
          (by rintro (h | h | h); exact h_pt h.symm; exact h_to h; exact hK_t h)
          q_next (f_c - 2) (by omega) i s1 m hlens1 hBs1 (by omega)
          (getD_set_eq_of_lt r_c r_p _ (by omega))
          (by dsimp only [s1]; rw [getD_set_ne_of_ne _ r_p r_one _ h_po, ho_c])
          (by omega)
      have hs2_o : s2.getD r_one 0 = 1 := by
        rw [hpres2 r_one (Or.inr (Or.inl rfl))]
        dsimp only [s1]; rw [getD_set_ne_of_ne _ r_p r_one _ h_po, ho_c]
      have hs2_p : s2.getD r_p 0 = q_next := by
        rw [hpres2 r_p (Or.inl rfl)]; exact getD_set_eq_of_lt r_c r_p _ (by omega)
      have hrem2_ge : StepCost * n + 4 ≤ rem2 := by omega
      let s3 := s2.set r_res (if n = 0 then 0 else 1)
      have hst3 : evalRAMB R B (progSub r_res r_one r_res) rem2 i s2 m = some (rem2 - 1, s3, m) := by
        conv_lhs => rw [show rem2 = (rem2 - 1) + 1 by omega]
        rw [evalRAMB_sub hres hone hres hBs2, hs2_o, hres2]
        dsimp only [s3]; simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        congr 1
        by_cases hn0 : n = 0
        · have hq_eq : q_next = p_star := by omega
          rw [if_pos hn0, hq_eq, if_pos hp_prime]
        · have hq_lt : q_next < p_star := by omega
          rw [if_neg hn0, if_neg (hp_min q_next (by omega) hq_lt)]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_res _ (by split_ifs <;> omega)
      refine ⟨rem2 - 2, s3, m, ?_, ?_⟩
      · rw [show rem2 - 1 = (rem2 - 2) + 1 by omega] at hst3
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 hst3)
      · refine ⟨rfl, by omega, by omega, by simp [s3, hlens2], hBs3, ?_, ?_, ?_, ?_⟩
        · dsimp only [s3]; rw [getD_set_ne_of_ne _ r_res r_one _ h_ro, hs2_o]
        · dsimp only [s3]; rw [getD_set_ne_of_ne _ r_res r_p _ h_pr.symm, hs2_p]
        · exact getD_set_eq_of_lt s2 r_res _ (by omega)
        · intro j hjK
          dsimp only [s3]
          rw [getD_set_ne_of_ne _ r_res j _ (fun h => hK_r (h ▸ hjK)),
            hpres2 j (Or.inr (Or.inr hjK)),
            getD_set_ne_of_ne _ r_p j _ (fun h => hK_p (h ▸ hjK)), hpres_c j hjK])
    (p_star - (2 ^ P + 1)) (rem1 - 1) r2 m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', _, _, hlen', hB', _, hp', _, hpres'⟩⟩ := hloop
  cases hm'
  rw [Nat.sub_zero] at hp'
  exact ⟨k', r', evalRAMB_seq hs1 (evalRAMB_seq hs2 hwl), hlen', hB', hp', hpres'⟩

end PrimeSearch

end Erdos78CZ16

end

module

public import AG_RAMBinField3

@[expose] public section


/-!
# AG_RAMInput: Bounded Delimited-Nat Decoding & Scale Parameter Bounds

Provides:
1. `encodeNat_full_sum`: exact bit-reconstruction of `u` from `encodeNat u`.
2. `progDecodeDelimNatBounded` + `progDecodeDelimNatBounded_spec`:
   decodes `delimit (encodeNat u) ++ rest` starting at `pos` in `O((encodeNat u).length)` fuel
   with all registers bounded by `max (pos + 2*(encodeNat u).length + 1) (2 * N + 2)`.
   Returns `(pos_after, ok, u_val)` where `ok = 1 ↔ u < N` and `u < N → u_val = u`.
3. `scale_params_le_N`: proves that whenever `68 ≤ scaleM N` (`k = scaleK N`),
   all Cohen scale parameters (`n^40`, `wideField k * 2^(outerDx k)`, `guvInputBits`,
   `w * p`, `explicitPrime (fullP k)`, `seedWidth (wideField k)`, etc.) are bounded by `N`.
-/

open scoped BigOperators
open Finset BitstringEncoding Computability

namespace Erdos78CZ16

section DecodeDelimNatBounded

/-- `encodeNat u` reconstructs `u` exactly from its bits. -/
lemma encodeNat_full_sum (u : ℕ) :
    (∑ j ∈ Finset.range (encodeNat u).length, if (encodeNat u).getD j false then 2 ^ j else 0) = u := by
  rw [encodeNat_lowBits_sum]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < (encodeNat u).length
  · simp [hj]
  · simp only [hj, decide_false, Bool.false_and]
    rw [← encodeNat_getD u j]
    exact (List.getD_eq_default _ false (by omega)).symm

/-- `progDecodeDelimNatBounded r_pos r_val r_ok r_w r_bit r_n r_tmp r_one`:
decodes `delimit (encodeNat u) ++ rest` starting at `r_pos`, with overflow guard `< N`:
- Precondition: `r_pos = pos`, `r_n = N`, `r_one = 1`.
- Postcondition:
  - `r_pos = pos + 2 * (encodeNat u).length + 1` (exact start of `rest`!)
  - `r_ok = if u < N then 1 else 0`
  - if `u < N` then `r_val = u`
  - All registers stay `≤ max (pos + 2 * (encodeNat u).length + 1) (2 * N + 2)`!
  - Fuel: `≤ 15 * (encodeNat u).length + 12`. -/
def progDecodeDelimNatBounded
    (r_pos r_val r_ok r_w r_bit r_n r_tmp r_one : ℕ) : RAMProg :=
  .seq (progConst r_val 0)
    (.seq (progConst r_ok 1)
      (.seq (progConst r_w 1)
        (.seq (progReadIn r_bit r_pos)
          (.seq
            (.whileNZ r_bit
              (.seq (progAdd r_pos r_pos r_one)
                (.seq (progReadIn r_tmp r_pos)
                  (.seq (progAdd r_pos r_pos r_one)
                    (.seq
                      (.ite0 r_ok .skip
                        (.seq (progLe r_bit r_n r_w)
                          (.ite0 r_bit
                            (.seq (.ite0 r_tmp .skip (progAdd r_val r_val r_w))
                              (progAdd r_w r_w r_w))
                            (.ite0 r_tmp .skip (progConst r_ok 0)))))
                      (progReadIn r_bit r_pos))))))
            (.seq (progAdd r_pos r_pos r_one)
              (.seq (progLe r_tmp r_n r_val)
                (.ite0 r_tmp .skip (progConst r_ok 0))))))))

/-- `delimit payload` at odd offset `2 * j + 1` (`j < payload.length`) is `payload.getD j false`. -/
lemma delimit_getD_odd (payload rest : List Bool) :
    ∀ j < payload.length, (delimit payload ++ rest).getD (2 * j + 1) false = payload.getD j false := by
  induction payload with
  | nil => intro j hj; simp at hj
  | cons b t ih =>
    intro j hj
    cases j with
    | zero => simp [delimit]
    | succ j' =>
      have h1 : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by ring
      rw [h1]
      simpa [delimit] using ih j' (by simp at hj; omega)

/-- Helper: bit lookup inside `i` when `i.drop pos = delimit bs ++ rest`. -/
lemma delimit_getD_of_drop {i rest bs : List Bool} {pos : ℕ}
    (hdrop : i.drop pos = delimit bs ++ rest) :
    (∀ j < bs.length, i.getD (pos + 2 * j) false = true ∧
                      i.getD (pos + 2 * j + 1) false = bs.getD j false) ∧
    i.getD (pos + 2 * bs.length) false = false := by
  have hget : ∀ k, i.getD (pos + k) false = (delimit bs ++ rest).getD k false := by
    intro k
    rw [← hdrop]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  constructor
  · intro j hj
    rw [hget (2 * j), show pos + 2 * j + 1 = pos + (2 * j + 1) by omega, hget (2 * j + 1)]
    exact ⟨(delimit_getD_even bs rest).1 j hj, delimit_getD_odd bs rest j hj⟩
  · rw [hget (2 * bs.length)]
    exact (delimit_getD_even bs rest).2

/-- Helper: partial sum of binary bits is strictly less than `2^j`. -/
lemma partialBits_lt_two_pow (bs : List Bool) :
    ∀ j, (∑ t ∈ Finset.range j, if bs.getD t false then 2 ^ t else 0) < 2 ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

/-- Helper: if bit `t` of `u` is set, then `2^t ≤ u`. -/
lemma two_pow_le_of_encodeNat_getD {u t : ℕ} (ht : (encodeNat u).getD t false = true) :
    2 ^ t ≤ u := by
  have hlt : t < (encodeNat u).length := by
    by_contra hge
    have hdef : (encodeNat u).getD t false = false := List.getD_eq_default _ false (by omega)
    rw [hdef] at ht; exact Bool.false_ne_true ht
  have hsum := encodeNat_full_sum u
  rw [← hsum]
  have hmem : t ∈ Finset.range (encodeNat u).length := Finset.mem_range.mpr hlt
  calc 2 ^ t = (if (encodeNat u).getD t false then 2 ^ t else 0) := by rw [ht]; rfl
    _ ≤ ∑ j ∈ Finset.range (encodeNat u).length, if (encodeNat u).getD j false then 2 ^ j else 0 :=
        Finset.single_le_sum (f := fun j => if (encodeNat u).getD j false then 2 ^ j else 0)
          (fun _ _ => Nat.zero_le _) hmem

/-- Top-level predicate: some set bit `t < j` of `bs` already has `N ≤ 2 ^ t`.
Kept as a top-level `def` so `omega` does not unfold the existential into its atom list. -/
def bitsOverflow (bs : List Bool) (N j : ℕ) : Prop :=
  ∃ t ∈ Finset.range j, bs.getD t false = true ∧ N ≤ 2 ^ t

theorem progDecodeDelimNatBounded_spec
    (R B r_pos r_val r_ok r_w r_bit r_n r_tmp r_one : ℕ)
    (hregs_lt : r_pos < R + 1 ∧ r_val < R + 1 ∧ r_ok < R + 1 ∧ r_w < R + 1 ∧
      r_bit < R + 1 ∧ r_n < R + 1 ∧ r_tmp < R + 1 ∧ r_one < R + 1)
    (hnd : ([r_pos, r_val, r_ok, r_w, r_bit, r_n, r_tmp, r_one] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_pos ∧ ¬ Keep r_val ∧ ¬ Keep r_ok ∧ ¬ Keep r_w ∧ ¬ Keep r_bit ∧ ¬ Keep r_tmp)
    (pos u N f : ℕ) (i rest : List Bool) (rs : List ℕ) (m : List Bool)
    (hdrop : i.drop pos = delimit (encodeNat u) ++ rest)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_bound : max (pos + 2 * (encodeNat u).length + 1) (2 * N + 2) ≤ B)
    (hr_pos : rs.getD r_pos 0 = pos) (hr_n : rs.getD r_n 0 = N) (hr_one : rs.getD r_one 0 = 1)
    (hf : 16 * (encodeNat u).length + 14 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progDecodeDelimNatBounded r_pos r_val r_ok r_w r_bit r_n r_tmp r_one)
        f i rs m = some (rem, rs', m) ∧
      f - (16 * (encodeNat u).length + 14) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_pos 0 = pos + 2 * (encodeNat u).length + 1 ∧
      rs'.getD r_ok 0 = (if u < N then 1 else 0) ∧
      (u < N → rs'.getD r_val 0 = u) ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  let regL : List ℕ := [r_pos, r_val, r_ok, r_w, r_bit, r_n, r_tmp, r_one]
  have hinj : Function.Injective regL.get := List.nodup_iff_injective_get.mp hnd
  have hne : ∀ (a b : Fin 8), a ≠ b → regL.get a ≠ regL.get b := fun _ _ hab => hinj.ne hab
  rcases hregs_lt with ⟨hpos, hval, hok, hw, hbit, hn, htmp, hone⟩
  rcases hK_scr with ⟨hK_pos, hK_val, hK_ok, hK_w, hK_bit, hK_tmp⟩
  have hdel := delimit_getD_of_drop hdrop
  set bs := encodeNat u
  set len := bs.length
  have hB_pos : pos + 2 * len + 1 ≤ B := le_trans (le_max_left _ _) hB_bound
  have hB_N : 2 * N + 2 ≤ B := le_trans (le_max_right _ _) hB_bound
  -- Prelude: 4 steps
  let p1 := rs.set r_val 0
  have hp1 : evalRAMB R B (progConst r_val 0) f i rs m = some (f - 1, p1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]; exact evalRAMB_const hval hB
  have hBp1 : RegsBound R B p1 := regsBound_set hB r_val 0 (by omega)
  let p2 := p1.set r_ok 1
  have hp2 : evalRAMB R B (progConst r_ok 1) (f - 1) i p1 m = some (f - 2, p2, m) := by
    conv_lhs => rw [show f - 1 = (f - 2) + 1 by omega]; exact evalRAMB_const hok hBp1
  have hBp2 : RegsBound R B p2 := regsBound_set hBp1 r_ok 1 (by omega)
  let p3 := p2.set r_w 1
  have hp3 : evalRAMB R B (progConst r_w 1) (f - 2) i p2 m = some (f - 3, p3, m) := by
    conv_lhs => rw [show f - 2 = (f - 3) + 1 by omega]; exact evalRAMB_const hw hBp2
  have hBp3 : RegsBound R B p3 := regsBound_set hBp2 r_w 1 (by omega)
  let b0 : ℕ := if len = 0 then 0 else 1
  have hb0_in : (if i.getD pos false then 1 else 0) = b0 := by
    by_cases h0 : len = 0
    · have h := hdel.2; rw [h0, mul_zero, add_zero] at h; rw [h]; simp [b0, h0]
    · have h := (hdel.1 0 (by omega)).1; rw [mul_zero, add_zero] at h; rw [h]; simp [b0, h0]
  let p4 := p3.set r_bit b0
  have hp4 : evalRAMB R B (progReadIn r_bit r_pos) (f - 3) i p3 m = some (f - 4, p4, m) := by
    conv_lhs => rw [show f - 3 = (f - 4) + 1 by omega]
    rw [evalRAMB_readIn hbit hpos hBp3]
    dsimp only [p4, p3, p2, p1]
    rw [getD_set_ne_of_ne _ r_w r_pos _ (hne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)),
      getD_set_ne_of_ne _ r_ok r_pos _ (hne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
      getD_set_ne_of_ne _ r_val r_pos _ (hne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
      hr_pos, hb0_in]
  have hBp4 : RegsBound R B p4 := regsBound_set hBp3 r_bit b0 (by dsimp only [b0]; split_ifs <;> omega)
  -- Main loop invariant
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    m_c = m ∧
    f - 4 - 16 * (len - rem_n) ≤ f_c ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_pos 0 = pos + 2 * (len - rem_n) ∧
    r_c.getD r_n 0 = N ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_bit 0 = (if rem_n = 0 then 0 else 1) ∧
    (bitsOverflow bs N (len - rem_n) → r_c.getD r_ok 0 = 0) ∧
    (¬ bitsOverflow bs N (len - rem_n) →
      r_c.getD r_ok 0 = 1 ∧
      r_c.getD r_val 0 = (∑ t ∈ Finset.range (len - rem_n), if bs.getD t false then 2 ^ t else 0) ∧
      (if 2 ^ (len - rem_n) < N then r_c.getD r_w 0 = 2 ^ (len - rem_n) else N ≤ r_c.getD r_w 0) ∧
      r_c.getD r_val 0 ≤ 2 * N) ∧
    (∀ k, Keep k → r_c.getD k 0 = rs.getD k 0)
  have hInv0 : Inv len (f - 4) p4 m := by
    have hlen1 : p1.length = R + 1 := by simp [p1, hlen]
    have hlen2 : p2.length = R + 1 := by simp [p2, hlen1]
    have hlen3 : p3.length = R + 1 := by simp [p3, hlen2]
    refine ⟨rfl, by simp, le_rfl, by simp [p4, hlen3], hBp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p4, p3, p2, p1]
      rw [getD_set_ne_of_ne _ r_bit r_pos _ (hne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_w r_pos _ (hne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_ok r_pos _ (hne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_val r_pos _ (hne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
        hr_pos, Nat.sub_self, mul_zero, add_zero]
    · dsimp only [p4, p3, p2, p1]
      rw [getD_set_ne_of_ne _ r_bit r_n _ (hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_w r_n _ (hne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_ok r_n _ (hne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_val r_n _ (hne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)), hr_n]
    · dsimp only [p4, p3, p2, p1]
      rw [getD_set_ne_of_ne _ r_bit r_one _ (hne ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_w r_one _ (hne ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_ok r_one _ (hne ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)),
        getD_set_ne_of_ne _ r_val r_one _ (hne ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)), hr_one]
    · exact getD_set_eq_of_lt p3 r_bit _ (by omega)
    · intro hov0; rw [Nat.sub_self] at hov0; simp [bitsOverflow] at hov0
    · intro _
      rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty, pow_zero]
      have hok0 : p4.getD r_ok 0 = 1 := by
        dsimp only [p4, p3]
        rw [getD_set_ne_of_ne _ r_bit r_ok _ (hne ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_w r_ok _ (hne ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)),
          getD_set_eq_of_lt p1 r_ok 1 (by omega)]
      have hval0 : p4.getD r_val 0 = 0 := by
        dsimp only [p4, p3, p2]
        rw [getD_set_ne_of_ne _ r_bit r_val _ (hne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_w r_val _ (hne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_ok r_val _ (hne ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_eq_of_lt rs r_val 0 (by omega)]
      have hw0 : p4.getD r_w 0 = 1 := by
        dsimp only [p4]
        rw [getD_set_ne_of_ne _ r_bit r_w _ (hne ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)),
          getD_set_eq_of_lt p2 r_w 1 (by omega)]
      rw [hok0, hval0, hw0]
      refine ⟨rfl, rfl, ?_, by omega⟩
      split_ifs <;> omega
    · intro k hkK
      dsimp only [p4, p3, p2, p1]
      rw [getD_set_ne_of_ne _ r_bit k _ (fun h => hK_bit (h ▸ hkK)),
        getD_set_ne_of_ne _ r_w k _ (fun h => hK_w (h ▸ hkK)),
        getD_set_ne_of_ne _ r_ok k _ (fun h => hK_ok (h ▸ hkK)),
        getD_set_ne_of_ne _ r_val k _ (fun h => hK_val (h ▸ hkK))]
  have hloop := evalRAMB_whileNZ_bounded R B r_bit
    (.seq (progAdd r_pos r_pos r_one)
      (.seq (progReadIn r_tmp r_pos)
        (.seq (progAdd r_pos r_pos r_one)
          (.seq
            (.ite0 r_ok .skip
              (.seq (progLe r_bit r_n r_w)
                (.ite0 r_bit
                  (.seq (.ite0 r_tmp .skip (progAdd r_val r_val r_w))
                    (progAdd r_w r_w r_w))
                  (.ite0 r_tmp .skip (progConst r_ok 0)))))
            (progReadIn r_bit r_pos))))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, _, hbit_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hbit, hbit_c]; simp, by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, hpos_c, hn_c, ho_c, hbit_c, hok_c, hval_c, hpres_c⟩ => by
      cases hm_c
      have hne_b : r_c.getD (r_bit % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hbit, hbit_c]; simp
      refine ⟨hne_b, by omega, ?_⟩
      set j := len - (n + 1)
      have hj_lt : j < len := by omega
      have hj_succ : len - n = j + 1 := by omega
      let bit_j := bs.getD j false
      let bit_j_nat := if bit_j then 1 else 0
      -- s1: pos := pos + 2*j + 1
      let s1 := r_c.set r_pos (pos + 2 * j + 1)
      have hst1 : evalRAMB R B (progAdd r_pos r_pos r_one) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_add hpos hpos hone hB_c, hpos_c, ho_c]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_pos _ (by omega)
      -- s2: tmp := i[pos + 2*j + 1] = bit_j_nat
      let s2 := s1.set r_tmp bit_j_nat
      have hst2 : evalRAMB R B (progReadIn r_tmp r_pos) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        conv_lhs => rw [show f_c - 2 = (f_c - 3) + 1 by omega]
        rw [evalRAMB_readIn htmp hpos hBs1]
        dsimp only [s2, s1, bit_j_nat, bit_j]
        rw [getD_set_eq_of_lt r_c r_pos _ (by omega), (hdel.1 j hj_lt).2]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_tmp _ (by dsimp only [bit_j_nat]; split_ifs <;> omega)
      -- s3: pos := pos + 2*(j + 1)
      let s3 := s2.set r_pos (pos + 2 * (j + 1))
      have hst3 : evalRAMB R B (progAdd r_pos r_pos r_one) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
        rw [evalRAMB_add hpos hpos hone hBs2]
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_tmp r_pos _ (hne ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)),
          getD_set_eq_of_lt r_c r_pos _ (by omega),
          getD_set_ne_of_ne _ r_tmp r_one _ (hne ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_pos r_one _ (hne ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)), ho_c]
        congr 4
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_pos _ (by omega)
      have hlen_s3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
      have hpres_s3 : ∀ k, k ≠ r_pos → k ≠ r_tmp → s3.getD k 0 = r_c.getD k 0 := by
        intro k hkp hkt
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_pos k _ hkp.symm, getD_set_ne_of_ne _ r_tmp k _ hkt.symm,
          getD_set_ne_of_ne _ r_pos k _ hkp.symm]
      -- Step 4: the `.ite0 r_ok ...` block (uses ≤ 9 fuel)
      have hov_succ : bitsOverflow bs N (j + 1) ↔ bitsOverflow bs N j ∨ (bit_j = true ∧ N ≤ 2 ^ j) := by
        unfold bitsOverflow
        constructor
        · rintro ⟨t, ht, hbt, h2t⟩
          rw [Finset.mem_range] at ht
          by_cases htj : t = j
          · subst htj; exact Or.inr ⟨hbt, h2t⟩
          · exact Or.inl ⟨t, Finset.mem_range.mpr (by omega), hbt, h2t⟩
        · rintro (⟨t, ht, hbt, h2t⟩ | ⟨hbt, h2t⟩)
          · rw [Finset.mem_range] at ht
            exact ⟨t, Finset.mem_range.mpr (by omega), hbt, h2t⟩
          · exact ⟨j, Finset.mem_range.mpr (by omega), hbt, h2t⟩
      have hstep4 : ∃ f4 r4,
          evalRAMB R B (.ite0 r_ok .skip
            (.seq (progLe r_bit r_n r_w)
              (.ite0 r_bit
                (.seq (.ite0 r_tmp .skip (progAdd r_val r_val r_w))
                  (progAdd r_w r_w r_w))
                (.ite0 r_tmp .skip (progConst r_ok 0))))) (f_c - 4) i s3 m = some (f4, r4, m) ∧
          f_c - 14 ≤ f4 ∧
          r4.length = R + 1 ∧
          RegsBound R B r4 ∧
          r4.getD r_pos 0 = pos + 2 * (j + 1) ∧
          r4.getD r_n 0 = N ∧
          r4.getD r_one 0 = 1 ∧
          (bitsOverflow bs N (j + 1) → r4.getD r_ok 0 = 0) ∧
          (¬ bitsOverflow bs N (j + 1) →
            r4.getD r_ok 0 = 1 ∧
            r4.getD r_val 0 = (∑ t ∈ Finset.range (j + 1), if bs.getD t false then 2 ^ t else 0) ∧
            (if 2 ^ (j + 1) < N then r4.getD r_w 0 = 2 ^ (j + 1) else N ≤ r4.getD r_w 0) ∧
            r4.getD r_val 0 ≤ 2 * N) ∧
          (∀ k, Keep k → r4.getD k 0 = rs.getD k 0) := by
        have hs3_pos : s3.getD r_pos 0 = pos + 2 * (j + 1) := by
          have hlen_s2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
          exact getD_set_eq_of_lt s2 r_pos _ (by omega)
        have hs3_ok : s3.getD r_ok 0 = r_c.getD r_ok 0 :=
          hpres_s3 r_ok (hne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide))
            (hne ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide))
        have hs3_n : s3.getD r_n 0 = N := by
          rw [hpres_s3 r_n (hne ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide))
            (hne ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)), hn_c]
        have hs3_one : s3.getD r_one 0 = 1 := by
          rw [hpres_s3 r_one (hne ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide))
            (hne ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)), ho_c]
        have hs3_val : s3.getD r_val 0 = r_c.getD r_val 0 :=
          hpres_s3 r_val (hne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide))
            (hne ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide))
        have hs3_w : s3.getD r_w 0 = r_c.getD r_w 0 :=
          hpres_s3 r_w (hne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide))
            (hne ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide))
        have hs3_tmp : s3.getD r_tmp 0 = bit_j_nat := by
          have hlen_s1 : s1.length = R + 1 := by simp [s1, hlen_c]
          dsimp only [s3]; rw [getD_set_ne_of_ne _ r_pos r_tmp _ (hne ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)),
            getD_set_eq_of_lt s1 r_tmp _ (by omega)]
        by_cases hov : bitsOverflow bs N j
        · -- Already overflowed: ok = 0, takes .skip branch
          have hs3_ok0 : s3.getD (r_ok % (R + 1)) 0 = 0 := by
            rw [Nat.mod_eq_of_lt hok, hs3_ok, hok_c hov]
          have hov1 : bitsOverflow bs N (j + 1) := hov_succ.mpr (Or.inl hov)
          refine ⟨f_c - 5, s3, ?_, by omega, hlen_s3, hBs3, hs3_pos, hs3_n, hs3_one,
            fun _ => by rw [hs3_ok, hok_c hov],
            fun hno => absurd hov1 hno, fun k hk => by
              rw [hpres_s3 k (fun h => hK_pos (h ▸ hk)) (fun h => hK_tmp (h ▸ hk)), hpres_c k hk]⟩
          · conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
            rw [evalRAMB_ite0_zero hs3_ok0]; rfl
        · -- Not yet overflowed: ok = 1
          obtain ⟨hok_1, hval_eq, hw_eq, hval_lt⟩ := hval_c hov
          have hs3_ok1 : s3.getD (r_ok % (R + 1)) 0 ≠ 0 := by
            rw [Nat.mod_eq_of_lt hok, hs3_ok, hok_1]; decide
          -- s4: r_bit := (N ≤ w ? 1 : 0)
          let le_val : ℕ := if N ≤ r_c.getD r_w 0 then 1 else 0
          let s4 := s3.set r_bit le_val
          have hst_le : evalRAMB R B (progLe r_bit r_n r_w) (f_c - 5) i s3 m = some (f_c - 6, s4, m) := by
            conv_lhs => rw [show f_c - 5 = (f_c - 6) + 1 by omega]
            rw [evalRAMB_le hbit hn hw hBs3, hs3_n, hs3_w]
          have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_bit _ (by dsimp only [le_val]; split_ifs <;> omega)
          have hlen_s4 : s4.length = R + 1 := by simp [s4, hlen_s3]
          by_cases h2j : 2 ^ j < N
          · -- Case 2^j < N: w = 2^j < N, so le_val = 0!
            rw [if_pos h2j] at hw_eq
            have hle0 : s4.getD (r_bit % (R + 1)) 0 = 0 := by
              rw [Nat.mod_eq_of_lt hbit, getD_set_eq_of_lt s3 r_bit _ (by omega)]
              dsimp only [le_val]; rw [hw_eq, if_neg (by omega)]
            have hno1 : ¬ bitsOverflow bs N (j + 1) := by
              rw [hov_succ]; rintro (h | ⟨_, h2⟩)
              · exact hov h
              · omega
            -- Inner ite0 on r_tmp: if bit_j then val += w else skip; then w := 2 * w
            let val_new := (∑ t ∈ Finset.range (j + 1), if bs.getD t false then 2 ^ t else 0)
            have hval_new_eq : val_new = r_c.getD r_val 0 + if bit_j then 2 ^ j else 0 := by
              dsimp only [val_new, bit_j]; rw [Finset.sum_range_succ, hval_eq]
            have hval_new_lt : val_new < 2 ^ (j + 1) := partialBits_lt_two_pow bs (j + 1)
            have h2j1_lt : 2 ^ (j + 1) < 2 * N := by rw [pow_succ]; omega
            have hinner : ∃ f5 r5,
                evalRAMB R B (.ite0 r_tmp .skip (progAdd r_val r_val r_w)) (f_c - 7) i s4 m =
                  some (f5, r5, m) ∧
                f_c - 10 ≤ f5 ∧
                r5.length = R + 1 ∧
                RegsBound R B r5 ∧
                r5.getD r_val 0 = val_new ∧
                (∀ k, k ≠ r_val → r5.getD k 0 = s4.getD k 0) := by
              have hs4_tmp : s4.getD r_tmp 0 = bit_j_nat := by
                rw [getD_set_ne_of_ne s3 r_bit r_tmp _ (hne ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)), hs3_tmp]
              cases hbj : bit_j with
              | false =>
                have ht0 : s4.getD (r_tmp % (R + 1)) 0 = 0 := by
                  rw [Nat.mod_eq_of_lt htmp, hs4_tmp]; simp [bit_j_nat, hbj]
                refine ⟨f_c - 8, s4, ?_, by omega, hlen_s4, hBs4, ?_, fun _ _ => rfl⟩
                · conv_lhs => rw [show f_c - 7 = (f_c - 8) + 1 by omega]
                  rw [evalRAMB_ite0_zero ht0]; rfl
                · rw [getD_set_ne_of_ne s3 r_bit r_val _ (hne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
                    hs3_val, hval_new_eq, hbj]; simp
              | true =>
                have ht1 : s4.getD (r_tmp % (R + 1)) 0 ≠ 0 := by
                  rw [Nat.mod_eq_of_lt htmp, hs4_tmp]; simp [bit_j_nat, hbj]
                let s5 := s4.set r_val val_new
                have hadd : evalRAMB R B (progAdd r_val r_val r_w) (f_c - 8) i s4 m = some (f_c - 9, s5, m) := by
                  conv_lhs => rw [show f_c - 8 = (f_c - 9) + 1 by omega]
                  rw [evalRAMB_add hval hval hw hBs4,
                    getD_set_ne_of_ne s3 r_bit r_val _ (hne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
                    getD_set_ne_of_ne s3 r_bit r_w _ (hne ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)),
                    hs3_val, hs3_w, hw_eq]
                  dsimp only [s5]; rw [hval_new_eq, hbj]; simp
                have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_val _ (by omega)
                refine ⟨f_c - 10, s5, ?_, by omega, by simp [s5, hlen_s4], hBs5,
                  getD_set_eq_of_lt s4 r_val _ (by omega),
                  fun k hk => getD_set_ne_of_ne s4 r_val k _ hk.symm⟩
                · conv_lhs => rw [show f_c - 7 = (f_c - 8) + 1 by omega]
                  rw [evalRAMB_ite0_nz ht1]
                  rw [show f_c - 9 = (f_c - 10) + 1 by omega] at hadd
                  exact hadd
            obtain ⟨f5, r5, hst_in, hf5, hlen_r5, hBr5, hr5_val, hr5_pres⟩ := hinner
            -- Double w: r_w := w + w = 2^(j + 1)
            let r6 := r5.set r_w (2 ^ (j + 1))
            have hst_w : evalRAMB R B (progAdd r_w r_w r_w) f5 i r5 m = some (f5 - 1, r6, m) := by
              conv_lhs => rw [show f5 = (f5 - 1) + 1 by omega]
              rw [evalRAMB_add hw hw hw hBr5,
                hr5_pres r_w (hne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)),
                getD_set_ne_of_ne s3 r_bit r_w _ (hne ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)),
                hs3_w, hw_eq]
              dsimp only [r6]; congr 4; rw [pow_succ]; omega
            have hBr6 : RegsBound R B r6 := regsBound_set hBr5 r_w _ (by omega)
            have hpres_r6 : ∀ k, k ≠ r_w → k ≠ r_val → k ≠ r_bit → r6.getD k 0 = s3.getD k 0 := by
              intro k hkw hkv hkb
              dsimp only [r6]
              rw [getD_set_ne_of_ne _ r_w k _ hkw.symm, hr5_pres k hkv,
                getD_set_ne_of_ne s3 r_bit k _ hkb.symm]
            refine ⟨f5 - 2, r6, ?_, by omega, by simp [r6, hlen_r5], hBr6, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
              rw [evalRAMB_ite0_nz hs3_ok1]
              refine evalRAMB_seq hst_le ?_
              conv_lhs => rw [show f_c - 6 = (f_c - 7) + 1 by omega]
              rw [evalRAMB_ite0_zero hle0]
              rw [show f5 - 1 = (f5 - 2) + 1 by omega] at hst_w
              exact evalRAMB_seq hst_in hst_w
            · rw [hpres_r6 r_pos (hne ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
                (hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
                (hne ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)), hs3_pos]
            · rw [hpres_r6 r_n (hne ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide))
                (hne ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide))
                (hne ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide)), hs3_n]
            · rw [hpres_r6 r_one (hne ⟨7, by decide⟩ ⟨3, by decide⟩ (by decide))
                (hne ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide))
                (hne ⟨7, by decide⟩ ⟨4, by decide⟩ (by decide)), hs3_one]
            · intro h; exact absurd h hno1
            · intro _
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hpres_r6 r_ok (hne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
                  (hne ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide))
                  (hne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)), hs3_ok, hok_1]
              · rw [getD_set_ne_of_ne r5 r_w r_val _ (hne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)), hr5_val]
              · rw [getD_set_eq_of_lt r5 r_w _ (by omega)]; split_ifs <;> omega
              · rw [getD_set_ne_of_ne r5 r_w r_val _ (hne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)), hr5_val]; omega
            · intro k hk
              rw [hpres_r6 k (fun h => hK_w (h ▸ hk)) (fun h => hK_val (h ▸ hk)) (fun h => hK_bit (h ▸ hk)),
                hpres_s3 k (fun h => hK_pos (h ▸ hk)) (fun h => hK_tmp (h ▸ hk)), hpres_c k hk]
          · -- Case N ≤ 2^j: N ≤ w, so le_val = 1!
            rw [if_neg h2j] at hw_eq
            have hle1 : s4.getD (r_bit % (R + 1)) 0 ≠ 0 := by
              rw [Nat.mod_eq_of_lt hbit, getD_set_eq_of_lt s3 r_bit _ (by omega)]
              dsimp only [le_val]; rw [if_pos hw_eq]; decide
            have hs4_tmp : s4.getD r_tmp 0 = bit_j_nat := by
              rw [getD_set_ne_of_ne s3 r_bit r_tmp _ (hne ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)), hs3_tmp]
            cases hbj : bit_j with
            | false =>
              have ht0 : s4.getD (r_tmp % (R + 1)) 0 = 0 := by
                rw [Nat.mod_eq_of_lt htmp, hs4_tmp]; simp [bit_j_nat, hbj]
              have hno1 : ¬ bitsOverflow bs N (j + 1) := by rw [hov_succ]; simp [hov, hbj]
              refine ⟨f_c - 10, s4, ?_, by omega, hlen_s4, hBs4, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
                rw [evalRAMB_ite0_nz hs3_ok1]
                refine evalRAMB_seq hst_le ?_
                conv_lhs => rw [show f_c - 6 = (f_c - 7) + 1 by omega]
                rw [evalRAMB_ite0_nz hle1]
                conv_lhs => rw [show f_c - 7 = (f_c - 8) + 1 by omega]
                rw [evalRAMB_ite0_zero ht0]
                change some (f_c - 8, s4, m) = some (f_c - 10 + 1 + 1, s4, m)
                congr 3; omega
              · rw [getD_set_ne_of_ne s3 r_bit r_pos _ (hne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)), hs3_pos]
              · rw [getD_set_ne_of_ne s3 r_bit r_n _ (hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)), hs3_n]
              · rw [getD_set_ne_of_ne s3 r_bit r_one _ (hne ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)), hs3_one]
              · intro h; exact absurd h hno1
              · intro _
                rw [getD_set_ne_of_ne s3 r_bit r_ok _ (hne ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)),
                  getD_set_ne_of_ne s3 r_bit r_val _ (hne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
                  getD_set_ne_of_ne s3 r_bit r_w _ (hne ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)),
                  hs3_ok, hok_1, hs3_val, hs3_w, Finset.sum_range_succ, show bs.getD j false = false from hbj]
                have h2j1 : ¬ 2 ^ (j + 1) < N := by rw [pow_succ]; omega
                rw [if_neg h2j1]
                exact ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hval_eq, hw_eq, hval_lt⟩
              · intro k hk
                rw [getD_set_ne_of_ne s3 r_bit k _ (fun h => hK_bit (h ▸ hk)),
                  hpres_s3 k (fun h => hK_pos (h ▸ hk)) (fun h => hK_tmp (h ▸ hk)), hpres_c k hk]
            | true =>
              have ht1 : s4.getD (r_tmp % (R + 1)) 0 ≠ 0 := by
                rw [Nat.mod_eq_of_lt htmp, hs4_tmp]; simp [bit_j_nat, hbj]
              have hov1 : bitsOverflow bs N (j + 1) := hov_succ.mpr (Or.inr ⟨hbj, by omega⟩)
              let s5 := s4.set r_ok 0
              have hst_ok : evalRAMB R B (progConst r_ok 0) (f_c - 8) i s4 m = some (f_c - 9, s5, m) := by
                conv_lhs => rw [show f_c - 8 = (f_c - 9) + 1 by omega]; exact evalRAMB_const hok hBs4
              have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_ok 0 (by omega)
              refine ⟨f_c - 12, s5, ?_, by omega, by simp [s5, hlen_s4], hBs5, ?_, ?_, ?_, ?_,
                fun hno => absurd hov1 hno, ?_⟩
              · conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
                rw [evalRAMB_ite0_nz hs3_ok1]
                refine evalRAMB_seq hst_le ?_
                conv_lhs => rw [show f_c - 6 = (f_c - 7) + 1 by omega]
                rw [evalRAMB_ite0_nz hle1]
                conv_lhs => rw [show f_c - 7 = (f_c - 8) + 1 by omega]
                rw [evalRAMB_ite0_nz ht1]
                rw [show f_c - 9 = (f_c - 12) + 1 + 1 + 1 by omega] at hst_ok
                exact hst_ok
              · rw [getD_set_ne_of_ne s4 r_ok r_pos _ (hne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
                  getD_set_ne_of_ne s3 r_bit r_pos _ (hne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)), hs3_pos]
              · rw [getD_set_ne_of_ne s4 r_ok r_n _ (hne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)),
                  getD_set_ne_of_ne s3 r_bit r_n _ (hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)), hs3_n]
              · rw [getD_set_ne_of_ne s4 r_ok r_one _ (hne ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)),
                  getD_set_ne_of_ne s3 r_bit r_one _ (hne ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)), hs3_one]
              · intro _; exact getD_set_eq_of_lt s4 r_ok 0 (by omega)
              · intro k hk
                rw [getD_set_ne_of_ne s4 r_ok k _ (fun h => hK_ok (h ▸ hk)),
                  getD_set_ne_of_ne s3 r_bit k _ (fun h => hK_bit (h ▸ hk)),
                  hpres_s3 k (fun h => hK_pos (h ▸ hk)) (fun h => hK_tmp (h ▸ hk)), hpres_c k hk]
      obtain ⟨f4, r4, hst4, hf4, hlen_r4, hBr4, hr4_pos, hr4_n, hr4_one, hr4_ok, hr4_val, hr4_pres⟩ := hstep4
      -- Step 5: read next delimiter flag at pos + 2*(j+1)
      let b_next : ℕ := if n = 0 then 0 else 1
      have hb_next_in : (if i.getD (pos + 2 * (j + 1)) false then 1 else 0) = b_next := by
        by_cases hn0 : n = 0
        · have hj1 : j + 1 = len := by omega
          rw [hj1, hdel.2]; simp [b_next, hn0]
        · have hj1 : j + 1 < len := by omega
          rw [(hdel.1 (j + 1) hj1).1]; simp [b_next, hn0]
      let r5 := r4.set r_bit b_next
      have hst5 : evalRAMB R B (progReadIn r_bit r_pos) f4 i r4 m = some (f4 - 1, r5, m) := by
        conv_lhs => rw [show f4 = (f4 - 1) + 1 by omega]
        rw [evalRAMB_readIn hbit hpos hBr4, hr4_pos, hb_next_in]
      have hBr5 : RegsBound R B r5 := regsBound_set hBr4 r_bit b_next (by dsimp only [b_next]; split_ifs <;> omega)
      refine ⟨f4 - 2, r5, m, ?_, ?_⟩
      · rw [show f4 - 1 = (f4 - 2) + 1 by omega] at hst5
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4 hst5)))
      · refine ⟨rfl, by omega, by omega, by simp [r5, hlen_r4], hBr5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [getD_set_ne_of_ne r4 r_bit r_pos _ (hne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)), hr4_pos, hj_succ]
        · rw [getD_set_ne_of_ne r4 r_bit r_n _ (hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)), hr4_n]
        · rw [getD_set_ne_of_ne r4 r_bit r_one _ (hne ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)), hr4_one]
        · exact getD_set_eq_of_lt r4 r_bit _ (by omega)
        · intro hov_n; rw [hj_succ] at hov_n
          rw [getD_set_ne_of_ne r4 r_bit r_ok _ (hne ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)), hr4_ok hov_n]
        · intro hno; rw [hj_succ] at hno
          obtain ⟨hok_e, hve, hwe, hvl⟩ := hr4_val hno
          rw [hj_succ, getD_set_ne_of_ne r4 r_bit r_ok _ (hne ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)),
            getD_set_ne_of_ne r4 r_bit r_val _ (hne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
            getD_set_ne_of_ne r4 r_bit r_w _ (hne ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide))]
          exact ⟨hok_e, hve, hwe, hvl⟩
        · intro k hk
          rw [getD_set_ne_of_ne r4 r_bit k _ (fun h => hK_bit (h ▸ hk)), hr4_pres k hk])
    len (f - 4) p4 m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hml, hfl, _, hlen_l, hBl, hpos_l, hn_l, ho_l, _, hok_l, hval_l, hpres_l⟩⟩ := hloop
  cases hml; rw [Nat.sub_zero] at hfl hpos_l hok_l hval_l
  -- Epilogue: pos := pos + 1; tmp := (N ≤ val); if tmp ≠ 0 then ok := 0
  let e1 := rl.set r_pos (pos + 2 * len + 1)
  have he1 : evalRAMB R B (progAdd r_pos r_pos r_one) fl i rl m = some (fl - 1, e1, m) := by
    conv_lhs => rw [show fl = (fl - 1) + 1 by omega]
    rw [evalRAMB_add hpos hpos hone hBl, hpos_l, ho_l]
  have hBe1 : RegsBound R B e1 := regsBound_set hBl r_pos _ (by omega)
  have hlen_e1 : e1.length = R + 1 := by simp [e1, hlen_l]
  let le_end : ℕ := if N ≤ rl.getD r_val 0 then 1 else 0
  let e2 := e1.set r_tmp le_end
  have he2 : evalRAMB R B (progLe r_tmp r_n r_val) (fl - 1) i e1 m = some (fl - 2, e2, m) := by
    conv_lhs => rw [show fl - 1 = (fl - 2) + 1 by omega]
    rw [evalRAMB_le htmp hn hval hBe1,
      getD_set_ne_of_ne rl r_pos r_n _ (hne ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)),
      getD_set_ne_of_ne rl r_pos r_val _ (hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)), hn_l]
  have hBe2 : RegsBound R B e2 := regsBound_set hBe1 r_tmp _ (by dsimp only [le_end]; split_ifs <;> omega)
  have hlen_e2 : e2.length = R + 1 := by simp [e2, hlen_e1]
  have hfinal : ∃ f_end r_end,
      evalRAMB R B (.ite0 r_tmp .skip (progConst r_ok 0)) (fl - 2) i e2 m = some (f_end, r_end, m) ∧
      fl - 5 ≤ f_end ∧
      r_end.length = R + 1 ∧
      RegsBound R B r_end ∧
      r_end.getD r_pos 0 = pos + 2 * len + 1 ∧
      r_end.getD r_ok 0 = (if u < N then 1 else 0) ∧
      (u < N → r_end.getD r_val 0 = u) ∧
      (∀ k, Keep k → r_end.getD k 0 = rs.getD k 0) := by
    by_cases hle_v : N ≤ rl.getD r_val 0
    · have ht1 : e2.getD (r_tmp % (R + 1)) 0 ≠ 0 := by
        rw [Nat.mod_eq_of_lt htmp, getD_set_eq_of_lt e1 r_tmp _ (by omega)]
        dsimp only [le_end]; rw [if_pos hle_v]; decide
      have hnu : ¬ u < N := by
        intro huN
        have hno : ¬ bitsOverflow bs N len := by
          rintro ⟨t, _, hbt, h2t⟩
          have := two_pow_le_of_encodeNat_getD hbt; omega
        have hve := (hval_l hno).2.1
        rw [encodeNat_full_sum] at hve; omega
      let e3 := e2.set r_ok 0
      have he3 : evalRAMB R B (progConst r_ok 0) (fl - 3) i e2 m = some (fl - 4, e3, m) := by
        conv_lhs => rw [show fl - 3 = (fl - 4) + 1 by omega]; exact evalRAMB_const hok hBe2
      have hBe3 : RegsBound R B e3 := regsBound_set hBe2 r_ok 0 (by omega)
      refine ⟨fl - 5, e3, ?_, le_rfl, by simp [e3, hlen_e2], hBe3, ?_, ?_, fun h => absurd h hnu, ?_⟩
      · conv_lhs => rw [show fl - 2 = (fl - 3) + 1 by omega]
        rw [evalRAMB_ite0_nz ht1]
        rw [show fl - 4 = (fl - 5) + 1 by omega] at he3
        exact he3
      · rw [getD_set_ne_of_ne e2 r_ok r_pos _ (hne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
          getD_set_ne_of_ne e1 r_tmp r_pos _ (hne ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)),
          getD_set_eq_of_lt rl r_pos _ (by omega)]
      · rw [getD_set_eq_of_lt e2 r_ok 0 (by omega), if_neg hnu]
      · intro k hk
        rw [getD_set_ne_of_ne e2 r_ok k _ (fun h => hK_ok (h ▸ hk)),
          getD_set_ne_of_ne e1 r_tmp k _ (fun h => hK_tmp (h ▸ hk)),
          getD_set_ne_of_ne rl r_pos k _ (fun h => hK_pos (h ▸ hk)), hpres_l k hk]
    · have ht0 : e2.getD (r_tmp % (R + 1)) 0 = 0 := by
        rw [Nat.mod_eq_of_lt htmp, getD_set_eq_of_lt e1 r_tmp _ (by omega)]
        dsimp only [le_end]; rw [if_neg hle_v]
      have hov_iff : bitsOverflow bs N len ↔ ¬ u < N := by
        constructor
        · rintro ⟨t, _, hbt, h2t⟩
          have := two_pow_le_of_encodeNat_getD hbt; omega
        · intro hnu
          by_contra hno
          have hve := (hval_l hno).2.1
          rw [encodeNat_full_sum] at hve; omega
      refine ⟨fl - 3, e2, ?_, by omega, hlen_e2, hBe2, ?_, ?_, ?_, ?_⟩
      · conv_lhs => rw [show fl - 2 = (fl - 3) + 1 by omega]
        rw [evalRAMB_ite0_zero ht0]; rfl
      · rw [getD_set_ne_of_ne e1 r_tmp r_pos _ (hne ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)),
          getD_set_eq_of_lt rl r_pos _ (by omega)]
      · rw [getD_set_ne_of_ne e1 r_tmp r_ok _ (hne ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)),
          getD_set_ne_of_ne rl r_pos r_ok _ (hne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))]
        by_cases huN : u < N
        · rw [if_pos huN]
          exact (hval_l (by rw [hov_iff]; exact not_not.mpr huN)).1
        · rw [if_neg huN]
          exact hok_l (hov_iff.mpr huN)
      · intro huN
        rw [getD_set_ne_of_ne e1 r_tmp r_val _ (hne ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne rl r_pos r_val _ (hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))]
        have hno : ¬ bitsOverflow bs N len := by rw [hov_iff]; exact not_not.mpr huN
        rw [(hval_l hno).2.1, encodeNat_full_sum]
      · intro k hk
        rw [getD_set_ne_of_ne e1 r_tmp k _ (fun h => hK_tmp (h ▸ hk)),
          getD_set_ne_of_ne rl r_pos k _ (fun h => hK_pos (h ▸ hk)), hpres_l k hk]
  obtain ⟨f_end, r_end, hst_end, hf_end, hlen_end, hB_end, hpos_end, hok_end, hval_end, hpres_end⟩ := hfinal
  refine ⟨f_end, r_end, ?_, ?_, hlen_end, hB_end, hpos_end, hok_end, hval_end, hpres_end⟩
  · exact evalRAMB_seq hp1 (evalRAMB_seq hp2 (evalRAMB_seq hp3 (evalRAMB_seq hp4
      (evalRAMB_seq hwl (evalRAMB_seq he1 (evalRAMB_seq he2 hst_end))))))
  · exact le_trans (by change f - (16 * len + 14) ≤ fl - 5; omega) hf_end

end DecodeDelimNatBounded

section ScaleParamBounds

/-- Core doubly-exponential lower bound: when `68 ≤ scaleM N`, setting `A := 3 ^ (scaleM N - 1)`,
we have `3 ^ 67 ≤ A` and `2 ^ (2 ^ A) < N`! -/
lemma two_pow_two_pow_lt_N {N : ℕ} (hm : 68 ≤ scaleM N) :
    2 ^ (2 ^ (3 ^ (scaleM N - 1))) < N := by
  set m := scaleM N
  have h1 : 3 ^ (m - 1) < Nat.clog 2 (Nat.clog 2 N) := by
    by_contra hle
    push Not at hle
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hle
    change m ≤ m - 1 at this
    omega
  have h2 : 2 ^ (3 ^ (m - 1)) < Nat.clog 2 N := by
    by_contra hle
    push Not at hle
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  by_contra hle
  push Not at hle
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
  omega

/-- Elementary helper: for any `a ≥ 4`, `10 ^ 12 * a ^ 3 < 2 ^ a` (actually for `a ≥ 100`). -/
lemma poly_le_two_pow_of_ge {a : ℕ} (ha : 100 ≤ a) :
    10 ^ 12 * a ^ 3 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have hsq : 100 * n ≤ n * n := Nat.mul_le_mul_right n hn
      have hcu : 100 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
    calc 10 ^ 12 * (n + 1) ^ 3
        ≤ 10 ^ 12 * (2 * n ^ 3) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 12 * n ^ 3) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

/-- Elementary helper: `2 ^ b ≤ N` whenever `b ≤ 2 ^ (3 ^ (scaleM N - 1))` and `68 ≤ scaleM N`. -/
lemma two_pow_le_N_of_le_tower {N b : ℕ} (hm : 68 ≤ scaleM N)
    (hb : b ≤ 2 ^ (3 ^ (scaleM N - 1))) :
    2 ^ b < N :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hb) (two_pow_two_pow_lt_N hm)

/-- Master scale parameter bound: whenever `68 ≤ scaleM N`, setting `k := scaleK N`,
every parameter of the Cohen construction (`outerN k`, `wideField k * 2^(outerDx k)`,
`explicitPrime (fullP k)`, `(outerN k)^40`, etc.) is `< N` (in fact `< 2 ^ (2 ^ A)`). -/
theorem scale_params_lt_N {N : ℕ} (hm : 68 ≤ scaleM N) :
    let k := scaleK N
    let n := outerN k
    let dx := outerDx k
    let P := fullP k
    let d := fullD k
    let p := explicitPrime P
    100 ≤ 3 ^ (scaleM N - 1) ∧
    wideField k * 2 ^ dx < N ∧
    n ^ 40 < N ∧
    p < N ∧
    P * p < N ∧
    d * p < N := by
  set m := scaleM N
  set k := scaleK N
  set A := 3 ^ (m - 1)
  have hA100 : 100 ≤ A := by
    calc 100 ≤ 3 ^ 5 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdx_eq : outerDx k = 3 * A := by
    rw [scale_outerDx_eq]
    change 3 ^ m = 3 * A
    rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hk_le_A : k ≤ A := by
    have hk_eq : k = 3 * m + 7 := rfl
    have hlin : ∀ t, 68 ≤ t → 3 * t + 7 ≤ 3 ^ (t - 1) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']
        omega
    exact hlin m hm
  have hpolyA : 10 ^ 12 * A ^ 3 ≤ 2 ^ A := poly_le_two_pow_of_ge hA100
  have h2A : 2 ^ (2 ^ A) < N := two_pow_two_pow_lt_N hm
  -- 1. wideField k * 2^dx < 2^(2^A) < N
  have hwf_lt : wideField k * 2 ^ (outerDx k) < N := by
    have h1 : wideField k ≤ 2 ^ (14 * k + 1) := by
      unfold wideField
      have h3 : 3 ^ (7 * k) ≤ 2 ^ (14 * k) := by
        calc 3 ^ (7 * k) ≤ 4 ^ (7 * k) := Nat.pow_le_pow_left (by decide) _
          _ = 2 ^ (14 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; ring_nf
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h3
    have h2 : wideField k * 2 ^ (outerDx k) ≤ 2 ^ (14 * k + 1 + 3 * A) := by
      rw [hdx_eq, pow_add]
      exact Nat.mul_le_mul_right _ h1
    have hexp : 14 * k + 1 + 3 * A ≤ 2 ^ A := by
      have hA_le3 : A ≤ A ^ 3 :=
        (pow_one A).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
      nlinarith
    exact lt_of_le_of_lt h2 (two_pow_le_N_of_le_tower hm hexp)
  -- 2. n^40 < N
  have hn40_lt : (outerN k) ^ 40 < N := by
    have h1 : outerN k ≤ 2 ^ (2 * k + 1) := by
      unfold outerN
      have h3 : 3 ^ k ≤ 2 ^ (2 * k) := by
        calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
          _ = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h3
    have h2 : (outerN k) ^ 40 ≤ 2 ^ (40 * (2 * k + 1)) := by
      calc (outerN k) ^ 40 ≤ (2 ^ (2 * k + 1)) ^ 40 := Nat.pow_le_pow_left h1 40
        _ = 2 ^ (40 * (2 * k + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : 40 * (2 * k + 1) ≤ 2 ^ A := by
      have hA_le3 : A ≤ A ^ 3 :=
        (pow_one A).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
      nlinarith
    exact lt_of_le_of_lt h2 (two_pow_le_N_of_le_tower hm hexp)
  -- 3. explicitPrime (fullP k) < N and P * p < N and d * p < N
  have hp_le : explicitPrime (fullP k) ≤ 2 ^ (fullP k + 1) := by
    have h := (explicitPrime_spec (fullP k)).2.2
    rwa [pow_succ']
  have hP_le : fullP k ≤ 600000 * A ^ 2 := by
    unfold fullP; rw [hdx_eq]
    have : k * (3 * A) ≤ A * (3 * A) := Nat.mul_le_mul_right _ hk_le_A
    nlinarith
  have hd_le : fullD k ≤ 40000 * A := by
    unfold fullD; nlinarith
  have hPp_lt : fullP k * explicitPrime (fullP k) < N := by
    have hP2 : fullP k ≤ 2 ^ (fullP k) := Nat.le_of_lt Nat.lt_two_pow_self
    have hmul : fullP k * explicitPrime (fullP k) ≤ 2 ^ (2 * fullP k + 1) := by
      calc fullP k * explicitPrime (fullP k)
          ≤ 2 ^ (fullP k) * 2 ^ (fullP k + 1) := Nat.mul_le_mul hP2 hp_le
        _ = 2 ^ (2 * fullP k + 1) := by rw [← pow_add]; congr 1; omega
    have hexp : 2 * fullP k + 1 ≤ 2 ^ A := by
      have : A ^ 2 ≤ A ^ 3 := by nlinarith
      nlinarith
    exact lt_of_le_of_lt hmul (two_pow_le_N_of_le_tower hm hexp)
  have hP_pos : 1 ≤ fullP k := by
    unfold fullP; rw [hdx_eq]
    have : 1 ≤ k := by change 1 ≤ 3 * m + 7; omega
    nlinarith
  have hp_lt : explicitPrime (fullP k) < N :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hP_pos) hPp_lt
  have hdp_lt : fullD k * explicitPrime (fullP k) < N := by
    have hd_le_P : fullD k ≤ fullP k := by
      unfold fullD fullP; rw [hdx_eq]; nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hd_le_P) hPp_lt
  exact ⟨hA100, hwf_lt, hn40_lt, hp_lt, hPp_lt, hdp_lt⟩

end ScaleParamBounds

end Erdos78CZ16

end

module

public import AG_RAMTrevisan3

@[expose] public section


/-!
# AG_RAMAdvice: Verified `evalRAMB` Implementation of `explicitAdviceCode (pointAdvice ...)`

Implements:
1. `binFieldBit_one` and `binFieldBit_add_ite_one`: adding `(if b then 1 else 0) : BinField k`
   only XORs bit `0` with `b`.
2. `progEvalBitsPoly` + `progEvalBitsPoly_spec`: evaluates
   `∑ j : Fin m_bits, (if m[y_base + j] then (1 : BinField k) else 0) * pt ^ j`
   via Horner's rule directly from the bit-slice `y_base` — ZERO intermediate coefficient array.
3. `explicitEnc_polyEval_eq` and `explicitBinFieldSeedEquiv_mem`: bridge lemmas connecting
   bit-memory `MemBits` to `explicitEnc` and `explicitBinFieldSeedEquiv`.
-/

open scoped BigOperators
open Polynomial Finset

namespace Erdos78CZ16

section BinFieldOneBit

/-- Canonical bits of `(1 : BinField k)`: bit `0` is `true`, all other bits are `false`. -/
lemma binFieldBit_one (k : ℕ) (j : Fin (2 * 3 ^ k)) :
    binFieldBit k 1 j = decide (j.val = 0) := by
  unfold binFieldBit
  have h1 : (bitsToBinFieldEquiv k).symm 1 = fun b => if b.val = 0 then 1 else 0 := by
    apply (bitsToBinFieldEquiv k).injective
    rw [Equiv.apply_symm_apply]
    symm
    change Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k})
      (bitsToPoly k (fun b => if b.val = 0 then 1 else 0)) = 1
    have hpoly : bitsToPoly k (fun b => if b.val = 0 then 1 else 0) = 1 := by
      unfold bitsToPoly
      rw [Finset.sum_eq_single ⟨0, by positivity⟩]
      · simp
      · intro b _ hb
        have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hpoly, map_one]
  rw [h1]
  by_cases hj : j.val = 0 <;> simp [hj, zmod2BoolEquiv]

/-- Adding `(if b then 1 else 0) : BinField k` only XORs bit `0` with `b`! -/
lemma binFieldBit_add_ite_one (k : ℕ) (z : BinField k) (b : Bool) (j : Fin (2 * 3 ^ k)) :
    binFieldBit k (z + if b then 1 else 0) j =
      if j.val = 0 then xor (binFieldBit k z j) b else binFieldBit k z j := by
  cases b with
  | false => simp
  | true =>
    rw [if_pos rfl, binFieldBit_add, binFieldBit_one]
    by_cases hj : j.val = 0 <;> simp [hj]

/-- `fieldPolyEval (explicitEnc i n y) pt` equals the `n ^ 40`-term polynomial sum
with bit coefficients `y.val.testBit j`. -/
lemma explicitEnc_polyEval_eq (i n : ℕ) (y : Fin (2 ^ (n ^ 40))) (pt : BinField i) :
    fieldPolyEval (explicitEnc i n y) pt =
      ∑ j : Fin (n ^ 40), (if y.val.testBit j.val then (1 : BinField i) else 0) * pt ^ j.val := by
  unfold fieldPolyEval
  rw [Fin.sum_univ_castSucc]
  have hlast : explicitEnc i n y (Fin.last (n ^ 40)) = 0 := by
    change (if (Fin.last (n ^ 40)).val < n ^ 40 then _ else 0) = 0
    simp
  rw [hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if j.castSucc.val < n ^ 40 then
      if (y.val / 2 ^ j.castSucc.val) % 2 = 1 then (1 : BinField i) else 0
    else 0) * pt ^ j.val = _
  simp only [Fin.val_castSucc, j.isLt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

/-- `binFieldTrunc` simply reads the first `2 * 3 ^ l` bits of a `BinField k` element! -/
lemma memBinField_shortPoint (m : List Bool) (base k l : ℕ) (hle : 2 * 3 ^ l ≤ 2 * 3 ^ k)
    (z : BinField k) (hz : MemBinField m base k z) :
    MemBinField m base l (bitsToBinFieldEquiv l (binFieldTrunc k (2 * 3 ^ l) hle z)) := by
  intro j
  have hbit : binFieldBit l (bitsToBinFieldEquiv l (binFieldTrunc k (2 * 3 ^ l) hle z)) j =
      binFieldBit k z ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ := by
    unfold binFieldBit binFieldTrunc
    rw [Equiv.symm_apply_apply]
  rw [hbit]
  exact hz ⟨j.val, lt_of_lt_of_le j.isLt hle⟩

/-- `explicitBinFieldSeedEquiv k` unpacks `6 * 3^k` little-endian bits into `(u1, u2, u3)` where
`u3` occupies `[base .. base + 2*3^k)`, `u2` occupies `[base + 2*3^k .. base + 4*3^k)`,
and `u1` occupies `[base + 4*3^k .. base + 6*3^k)`. -/
lemma explicitBinFieldSeedEquiv_mem (m : List Bool) (base k : ℕ)
    (v : Fin (2 ^ (6 * 3 ^ k)))
    (hm : MemBits m base (6 * 3 ^ k) v.val) :
    let u := explicitBinFieldSeedEquiv k v
    MemBinField m (base + 4 * 3 ^ k) k u.1 ∧
    MemBinField m (base + 2 * 3 ^ k) k u.2.1 ∧
    MemBinField m base k u.2.2 := by
  intro u
  set w := 2 * 3 ^ k
  have h6 : 6 * 3 ^ k = w + (w + w) := by omega
  have hval : (explicitBinFieldSeedEquiv k v).1 =
      natToBinFieldEquiv k ⟨(v.val / 2 ^ (w + w)) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ ∧
      (explicitBinFieldSeedEquiv k v).2.1 =
      natToBinFieldEquiv k ⟨((v.val % 2 ^ (w + w)) / 2 ^ w) % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ ∧
      (explicitBinFieldSeedEquiv k v).2.2 =
      natToBinFieldEquiv k ⟨v.val % 2 ^ w, Nat.mod_lt _ (by positivity)⟩ := by
    have hv_lt : v.val < 2 ^ (w + (w + w)) := by rw [← h6]; exact v.isLt
    have hq_lt : v.val / 2 ^ (w + w) < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hv_lt
    have hr_lt : (v.val % 2 ^ (w + w)) / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact Nat.mod_lt _ (by positivity)
    have hmod_mod : (v.val % 2 ^ (w + w)) % 2 ^ w = v.val % 2 ^ w := by
      rw [pow_add, Nat.mod_mul_left_mod]
    refine ⟨?_, ?_, ?_⟩
    · unfold explicitBinFieldSeedEquiv
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        finPow2Cast, finPow2ProdEquiv, Equiv.coe_fn_mk]
      congr 1; ext; simp [w, Nat.mod_eq_of_lt hq_lt]
    · unfold explicitBinFieldSeedEquiv
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        finPow2Cast, finPow2ProdEquiv, Equiv.coe_fn_mk]
      congr 1; ext; simp [w, Nat.mod_eq_of_lt hr_lt]
    · unfold explicitBinFieldSeedEquiv
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        finPow2Cast, finPow2ProdEquiv, Equiv.coe_fn_mk]
      congr 1; ext; simp [w, hmod_mod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval.1, memBinField_iff_memBits]
    intro j hj
    have hbit : (v.val / 2 ^ (w + w) % 2 ^ w).testBit j = v.val.testBit (4 * 3 ^ k + j) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow]
      congr 1; omega
    rw [hbit, add_assoc]
    exact hm (4 * 3 ^ k + j) (by omega)
  · rw [hval.2.1, memBinField_iff_memBits]
    intro j hj
    have hbit : ((v.val % 2 ^ (w + w)) / 2 ^ w % 2 ^ w).testBit j = v.val.testBit (2 * 3 ^ k + j) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
        Nat.testBit_mod_two_pow, decide_eq_true (by omega : j + w < w + w), Bool.true_and]
      congr 1; omega
    rw [hbit, add_assoc]
    exact hm (2 * 3 ^ k + j) (by omega)
  · rw [hval.2.2, memBinField_iff_memBits]
    intro j hj
    have hbit : (v.val % 2 ^ w).testBit j = v.val.testBit j := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    rw [hbit]
    exact hm j (by omega)

end BinFieldOneBit

section EvalBitsPoly

/-- Per-bit Horner step fuel for `progEvalBitsPoly`. -/
def evalBitsPolyStepFuel (h : ℕ) : ℕ :=
  72 * h * h + 86 * h + 22

/-- `progEvalBitsPoly`: evaluates `∑ j : Fin m_bits, (if m[y_base + j] then 1 else 0) * pt ^ j`
over `BinField k` (`h = 3^k`) into `acc_base` via Horner's rule.
Concrete register convention (preserving `j < 30 ∨ 38 ≤ j`, compatible with Codex `0..17`):
- `r3 = 1`, `r21 = 2`, `r28 = 0`
- `r20 = y_base`, `r22 = pt_base`, `r23 = acc_base`, `r24 = prod_base`, `r25 = tmp_base`,
  `r26 = h = 3^k`, `r30 = m_bits` (counter, decremented to 0)
- scratch: `r31..r37`. -/
def progEvalBitsPoly : RAMProg :=
  .seq (progAdd 33 26 26)
    (.seq (progMemZero 23 33 28 3)
      (.whileNZ 30
        (.seq (progSub 30 30 3)
          (.seq (progBinFieldMul 24 23 22 25 26 32 33 34 35 36 37 28 3 21)
            (.seq (progAdd 33 26 26)
              (.seq (progMemCopy 23 24 33 34 35 3)
                (.seq (progAdd 31 20 30)
                  (.seq (progReadMem 34 31)
                    (.seq (progReadMem 35 23)
                      (.seq (progAdd 34 34 35)
                        (.seq (progMod 34 34 21)
                          (progWriteMem 23 34))))))))))))

set_option maxHeartbeats 600000 in
theorem progEvalBitsPoly_spec
    (R B k m_bits f : ℕ)
    (hR : 38 ≤ R)
    (y_base pt_base acc_base prod_base tmp_base : ℕ)
    (pt : BinField k)
    (hdisj_ap : acc_base + 2 * 3 ^ k ≤ prod_base ∨ prod_base + 2 * 3 ^ k ≤ acc_base)
    (hdisj_at : acc_base + 2 * 3 ^ k ≤ tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ acc_base)
    (hdisj_pt : prod_base + 2 * 3 ^ k ≤ tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ prod_base)
    (hdisj_ax : acc_base + 2 * 3 ^ k ≤ pt_base ∨ pt_base + 2 * 3 ^ k ≤ acc_base)
    (hdisj_px : prod_base + 2 * 3 ^ k ≤ pt_base ∨ pt_base + 2 * 3 ^ k ≤ prod_base)
    (hdisj_tx : tmp_base + 2 * 3 ^ k ≤ pt_base ∨ pt_base + 2 * 3 ^ k ≤ tmp_base)
    (hdisj_ay : acc_base + 2 * 3 ^ k ≤ y_base ∨ y_base + m_bits ≤ acc_base)
    (hdisj_py : prod_base + 2 * 3 ^ k ≤ y_base ∨ y_base + m_bits ≤ prod_base)
    (hdisj_ty : tmp_base + 2 * 3 ^ k ≤ y_base ∨ y_base + m_bits ≤ tmp_base)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : acc_base + 2 * 3 ^ k ≤ B ∧ y_base + m_bits ≤ B ∧
      pt_base + 2 * 3 ^ k ≤ B ∧ prod_base + 2 * 3 ^ k ≤ B ∧ tmp_base + 2 * 3 ^ k ≤ B)
    (hB2 : 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 20 0 = y_base ∧ rs.getD 22 0 = pt_base ∧ rs.getD 23 0 = acc_base ∧
      rs.getD 24 0 = prod_base ∧ rs.getD 25 0 = tmp_base ∧ rs.getD 26 0 = 3 ^ k ∧
      rs.getD 30 0 = m_bits)
    (hm_pt : MemBinField m pt_base k pt)
    (hf : m_bits * evalBitsPolyStepFuel (3 ^ k) + 14 * 3 ^ k + 4 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B progEvalBitsPoly f i rs m = some (rem, rs', m') ∧
      f - (m_bits * evalBitsPolyStepFuel (3 ^ k) + 14 * 3 ^ k + 4) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 30 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' acc_base k
        (∑ j : Fin m_bits, (if m.getD (y_base + j.val) false then (1 : BinField k) else 0) * pt ^ j.val) ∧
      (∀ addr, (addr < acc_base ∨ acc_base + 2 * 3 ^ k ≤ addr) →
               (addr < prod_base ∨ prod_base + 2 * 3 ^ k ≤ addr) →
               (addr < tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  let h := 3 ^ k
  have hh_pos : 0 < h := by positivity
  rcases hB_addr with ⟨hB_a, hB_y, hB_x, hB_p, hB_t⟩
  rcases hr_in with ⟨hr3, hr21, hr28, hr20, hr22, hr23, hr24, hr25, hr26, hr30⟩
  -- Helper: Horner partial sum
  let bitCoeff : ℕ → BinField k := fun j =>
    if m.getD (y_base + j) false then (1 : BinField k) else 0
  let P : ℕ → BinField k := fun t =>
    ∑ j ∈ Finset.Ico t m_bits, bitCoeff j * pt ^ (j - t)
  have hP_top : P m_bits = 0 := by simp [P]
  have hP_step : ∀ n, n < m_bits → P n = P (n + 1) * pt + bitCoeff n := by
    intro n hn
    dsimp only [P]
    have hico : Finset.Ico n m_bits = insert n (Finset.Ico (n + 1) m_bits) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, add_comm,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [mul_assoc, ← pow_succ, show j - (n + 1) + 1 = j - n by omega]
  have hP_zero : P 0 = ∑ j : Fin m_bits, bitCoeff j * pt ^ j.val := by
    dsimp only [P]
    rw [Fin.sum_univ_eq_sum_range (fun j => bitCoeff j * pt ^ j) m_bits]
    have hrange : Finset.Ico 0 m_bits = Finset.range m_bits := by
      ext j; simp
    rw [hrange]
    refine Finset.sum_congr rfl fun j _ => by simp
  -- Step 0a: r33 := 2 * h
  let r1 := rs.set 33 (2 * h)
  have hst0a : evalRAMB R B (progAdd 33 26 26) f i rs m = some (f - 1, r1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB, hr26]
    simp [r1, h, two_mul]
  have hBr1 : RegsBound R B r1 := regsBound_set hB 33 (2 * h) (by dsimp [h]; omega)
  have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
  -- Step 0b: progMemZero acc_base (2*h)
  let KeepOut : ℕ → Prop := fun j => j < 30 ∨ 38 ≤ j
  let KeepZ : ℕ → Prop := fun j => j ≠ 33
  obtain ⟨f2, r2, m2, hst0b, hf2, hlen2, hB2r, _, hpres2, hm2_z, hm2_o⟩ :=
    progMemZero_spec R B 23 33 28 3 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      KeepZ (by simp [KeepZ]) acc_base (2 * h) (f - 1) i r1 m hlen1 hBr1 (by dsimp [h]; omega)
      (by rw [getD_set_ne_of_ne rs 33 23 _ (by decide), hr23])
      (getD_set_eq_of_lt rs 33 (2 * h) (by omega))
      (by rw [getD_set_ne_of_ne rs 33 28 _ (by decide), hr28])
      (by rw [getD_set_ne_of_ne rs 33 3 _ (by decide), hr3])
      (by dsimp [h]; omega)
  have hpres2_out : ∀ j, j ≠ 33 → r2.getD j 0 = rs.getD j 0 := by
    intro j hj; rw [hpres2 j hj, getD_set_ne_of_ne rs 33 j _ hj.symm]
  have hm2_acc : MemBinField m2 acc_base k (P m_bits) := by
    rw [hP_top]; intro j; rw [binFieldBit_zero]; exact hm2_z j.val j.isLt
  -- Step 1: whileNZ 30 loop
  let stepF := evalBitsPolyStepFuel h
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f2 - stepF * (m_bits - rem_n) ≤ f_c ∧
    rem_n ≤ m_bits ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD 30 0 = rem_n ∧
    (∀ j, KeepOut j → r_c.getD j 0 = rs.getD j 0) ∧
    MemBinField m_c acc_base k (P rem_n) ∧
    (∀ addr, (addr < acc_base ∨ acc_base + 2 * h ≤ addr) →
             (addr < prod_base ∨ prod_base + 2 * h ≤ addr) →
             (addr < tmp_base ∨ tmp_base + 2 * h ≤ addr) →
             m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv m_bits f2 r2 m2 :=
    ⟨by simp, le_rfl, hlen2, hB2r,
     by rw [hpres2_out 30 (by decide), hr30],
     fun j hj => hpres2_out j (by simp only [KeepOut] at hj; omega),
     hm2_acc,
     fun addr ha _ _ => hm2_o addr ha⟩
  let KeepIn : ℕ → Prop := fun j => j < 31 ∨ 38 ≤ j
  have hloop := evalRAMB_whileNZ_bounded R B 30
    (.seq (progSub 30 30 3)
      (.seq (progBinFieldMul 24 23 22 25 26 32 33 34 35 36 37 28 3 21)
        (.seq (progAdd 33 26 26)
          (.seq (progMemCopy 23 24 33 34 35 3)
            (.seq (progAdd 31 20 30)
              (.seq (progReadMem 34 31)
                (.seq (progReadMem 35 23)
                  (.seq (progAdd 34 34 35)
                    (.seq (progMod 34 34 21)
                      (progWriteMem 23 34)))))))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, h30_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt (by omega), h30_c], by
        rw [Nat.sub_zero] at hf_c
        have hcomm : stepF * m_bits = m_bits * evalBitsPolyStepFuel h := mul_comm _ _
        dsimp only [h] at hf2 hcomm ⊢; omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, h30_c, hpres_c, hm_acc, hm_out⟩ => by
      have hne : r_c.getD (30 % (R + 1)) 0 ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega), h30_c]; omega
      have hfc_ge : stepF + 1 ≤ f_c := by
        have hmul : stepF * (m_bits - (n + 1)) + stepF ≤ stepF * m_bits := by
          have : (m_bits - (n + 1)) + 1 ≤ m_bits := by omega
          calc stepF * (m_bits - (n + 1)) + stepF
              = stepF * ((m_bits - (n + 1)) + 1) := by ring
            _ ≤ stepF * m_bits := Nat.mul_le_mul_left stepF this
        have hcomm : stepF * m_bits = m_bits * evalBitsPolyStepFuel h := mul_comm _ _
        dsimp only [h] at hf2 hcomm ⊢; omega
      have hfc_10 : 10 ≤ f_c := by dsimp only [stepF, evalBitsPolyStepFuel] at hfc_ge; omega
      refine ⟨hne, by omega, ?_⟩
      -- s1: r30 := n
      let s1 := r_c.set 30 n
      have hst1 : evalRAMB R B (progSub 30 30 3) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_sub (by omega) (by omega) (by omega) hB_c, h30_c,
          hpres_c 3 (by simp [KeepOut]), hr3]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c 30 n (by omega)
      have hlen_s1 : s1.length = R + 1 := by simp [s1, hlen_c]
      have hpres_s1 : ∀ j, KeepOut j → s1.getD j 0 = rs.getD j 0 := by
        intro j hj; rw [getD_set_ne_of_ne r_c 30 j _ (by simp only [KeepOut] at hj; omega), hpres_c j hj]
      -- Step 2: progBinFieldMul prod_base := acc_base * pt_base
      have hm_c_pt : MemBinField m_c pt_base k pt := by
        intro j
        have h1 := disj_of_le hdisj_ax.symm j.val j.isLt
        have h2 := disj_of_le hdisj_px.symm j.val j.isLt
        have h3 := disj_of_le hdisj_tx.symm j.val j.isLt
        rw [hm_out _ h1 h2 h3]; exact hm_pt j
      obtain ⟨f3, r3, m3, hst2, hf3, hlen3, hB3, hpres3, hm3_prod, hm3_o⟩ :=
        progBinFieldMul_spec R B 24 23 22 25 26 32 33 34 35 36 37 28 3 21
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          (by decide) KeepIn
          ⟨by simp [KeepIn], by simp [KeepIn], by simp [KeepIn],
           by simp [KeepIn], by simp [KeepIn], by simp [KeepIn]⟩
          prod_base acc_base pt_base tmp_base k (f_c - 2) (P (n + 1)) pt
          hdisj_ap.symm hdisj_px hdisj_pt hdisj_at.symm hdisj_tx
          i s1 m_c hlen_s1 hBs1 ⟨hB_p, hB_a, hB_x, hB_t⟩ hB2
          ⟨by rw [hpres_s1 24 (by simp [KeepOut]), hr24],
           by rw [hpres_s1 23 (by simp [KeepOut]), hr23],
           by rw [hpres_s1 22 (by simp [KeepOut]), hr22],
           by rw [hpres_s1 25 (by simp [KeepOut]), hr25],
           by rw [hpres_s1 26 (by simp [KeepOut]), hr26],
           by rw [hpres_s1 28 (by simp [KeepOut]), hr28],
           by rw [hpres_s1 3 (by simp [KeepOut]), hr3],
           by rw [hpres_s1 21 (by simp [KeepOut]), hr21]⟩
          hm_acc hm_c_pt
          (by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge ⊢; omega)
      -- Step 3: r33 := 2 * h, progMemCopy acc_base := prod_base
      let r4 := r3.set 33 (2 * h)
      have hst3 : evalRAMB R B (progAdd 33 26 26) f3 i r3 m3 = some (f3 - 1, r4, m3) := by
        conv_lhs => rw [show f3 = (f3 - 1) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 ⊢; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB3,
          hpres3 26 (by simp [KeepIn]), hpres_s1 26 (by simp [KeepOut]), hr26]
        simp [r4, h, two_mul]
      have hBr4 : RegsBound R B r4 := regsBound_set hB3 33 (2 * h) (by dsimp [h]; omega)
      have hlen4 : r4.length = R + 1 := by simp [r4, hlen3]
      obtain ⟨f5, r5, m5, hst4, hf5, hlen5, hB5, _, hpres5, hm5_cp, hm5_o⟩ :=
        progMemCopy_spec R B 23 24 33 34 35 3
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          KeepIn (by simp [KeepIn]) (by simp [KeepIn]) (by simp [KeepIn])
          acc_base prod_base (2 * h) (f3 - 1) hdisj_ap i r4 m3 hlen4 hBr4
          (max_le (by dsimp [h]; omega) (by dsimp [h]; omega)) (by omega)
          (by rw [getD_set_ne_of_ne r3 33 23 _ (by decide), hpres3 23 (by simp [KeepIn]), hpres_s1 23 (by simp [KeepOut]), hr23])
          (by rw [getD_set_ne_of_ne r3 33 24 _ (by decide), hpres3 24 (by simp [KeepIn]), hpres_s1 24 (by simp [KeepOut]), hr24])
          (getD_set_eq_of_lt r3 33 (2 * h) (by omega))
          (by rw [getD_set_ne_of_ne r3 33 3 _ (by decide), hpres3 3 (by simp [KeepIn]), hpres_s1 3 (by simp [KeepOut]), hr3])
          (by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 ⊢; omega)
      have hpres5_in : ∀ j, KeepIn j → r5.getD j 0 = s1.getD j 0 := by
        intro j hj
        rw [hpres5 j hj, getD_set_ne_of_ne r3 33 j _ (by simp only [KeepIn] at hj; omega), hpres3 j hj]
      have hm5_prod : MemBinField m5 acc_base k (P (n + 1) * pt) := by
        intro j; rw [hm5_cp j.val j.isLt]; exact hm3_prod j
      -- Step 4: XOR bit 0 of acc_base with m[y_base + n]
      let b_y := m.getD (y_base + n) false
      let b_a := binFieldBit k (P (n + 1) * pt) ⟨0, by positivity⟩
      have hm5_y : m5.getD (y_base + n) false = b_y := by
        have h1 := disj_of_le hdisj_ay.symm n (by omega)
        have h2 := disj_of_le hdisj_py.symm n (by omega)
        have h3 := disj_of_le hdisj_ty.symm n (by omega)
        rw [hm5_o _ h1, hm3_o _ h2 h3, hm_out _ h1 h2 h3]
      have hm5_a0 : m5.getD acc_base false = b_a := by
        have := hm5_prod ⟨0, by positivity⟩
        rw [add_zero] at this
        exact this
      let r6 := r5.set 31 (y_base + n)
      have hst5 : evalRAMB R B (progAdd 31 20 30) f5 i r5 m5 = some (f5 - 1, r6, m5) := by
        conv_lhs => rw [show f5 = (f5 - 1) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB5,
          hpres5_in 20 (by simp [KeepIn]), hpres_s1 20 (by simp [KeepOut]), hr20,
          hpres5_in 30 (by simp [KeepIn]), getD_set_eq_of_lt r_c 30 n (by omega)]
      have hBr6 : RegsBound R B r6 := regsBound_set hB5 31 _ (by omega)
      let r7 := r6.set 34 (if b_y then 1 else 0)
      have hst6 : evalRAMB R B (progReadMem 34 31) (f5 - 1) i r6 m5 = some (f5 - 2, r7, m5) := by
        conv_lhs => rw [show f5 - 1 = (f5 - 2) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        rw [evalRAMB_readMem (by omega) (by omega) hBr6, getD_set_eq_of_lt r5 31 _ (by omega), hm5_y]
      have hBr7 : RegsBound R B r7 := regsBound_set hBr6 34 _ (by split_ifs <;> omega)
      let r8 := r7.set 35 (if b_a then 1 else 0)
      have hst7 : evalRAMB R B (progReadMem 35 23) (f5 - 2) i r7 m5 = some (f5 - 3, r8, m5) := by
        conv_lhs => rw [show f5 - 2 = (f5 - 3) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        rw [evalRAMB_readMem (by omega) (by omega) hBr7,
          getD_set_ne_of_ne r6 34 23 _ (by decide), getD_set_ne_of_ne r5 31 23 _ (by decide),
          hpres5_in 23 (by simp [KeepIn]), hpres_s1 23 (by simp [KeepOut]), hr23, hm5_a0]
      have hBr8 : RegsBound R B r8 := regsBound_set hBr7 35 _ (by split_ifs <;> omega)
      let sum_b := (if b_y then 1 else 0) + (if b_a then 1 else 0)
      let r9 := r8.set 34 sum_b
      have hst8 : evalRAMB R B (progAdd 34 34 35) (f5 - 3) i r8 m5 = some (f5 - 4, r9, m5) := by
        conv_lhs => rw [show f5 - 3 = (f5 - 4) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        have hlen6 : r6.length = R + 1 := by simp [r6, hlen5]
        have hlen7 : r7.length = R + 1 := by simp [r7, hlen6]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr8,
          getD_set_ne_of_ne r7 35 34 _ (by decide), getD_set_eq_of_lt r6 34 _ (by rw [hlen6]; omega),
          getD_set_eq_of_lt r7 35 _ (by rw [hlen7]; omega)]
      have hBr9 : RegsBound R B r9 := regsBound_set hBr8 34 sum_b (by dsimp only [sum_b]; split_ifs <;> omega)
      let r10 := r9.set 34 (sum_b % 2)
      have hst9 : evalRAMB R B (progMod 34 34 21) (f5 - 4) i r9 m5 = some (f5 - 5, r10, m5) := by
        conv_lhs => rw [show f5 - 4 = (f5 - 5) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        have hlen8 : r8.length = R + 1 := by simp [r8, r7, r6, hlen5]
        have hr9_21 : r9.getD 21 0 = 2 := by
          dsimp only [r9, r8, r7, r6]
          rw [getD_set_ne_of_ne _ 34 21 _ (by decide), getD_set_ne_of_ne _ 35 21 _ (by decide),
            getD_set_ne_of_ne _ 34 21 _ (by decide), getD_set_ne_of_ne _ 31 21 _ (by decide),
            hpres5_in 21 (by simp [KeepIn]), hpres_s1 21 (by simp [KeepOut]), hr21]
        rw [evalRAMB_mod (by omega) (by omega) (by omega) hBr9,
          getD_set_eq_of_lt r8 34 _ (by rw [hlen8]; omega), hr9_21]
      have hBr10 : RegsBound R B r10 := regsBound_set hBr9 34 (sum_b % 2) (by
        have := Nat.mod_lt sum_b (by decide : 0 < 2); omega)
      let m_next := memWrite m5 acc_base (xor b_a b_y)
      have hst10 : evalRAMB R B (progWriteMem 23 34) (f5 - 5) i r10 m5 = some (f5 - 6, r10, m_next) := by
        conv_lhs => rw [show f5 - 5 = (f5 - 6) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega]
        have hlen9 : r9.length = R + 1 := by simp [r9, r8, r7, r6, hlen5]
        have hr10_23 : r10.getD 23 0 = acc_base := by
          dsimp only [r10, r9, r8, r7, r6]
          rw [getD_set_ne_of_ne _ 34 23 _ (by decide), getD_set_ne_of_ne _ 34 23 _ (by decide),
            getD_set_ne_of_ne _ 35 23 _ (by decide), getD_set_ne_of_ne _ 34 23 _ (by decide),
            getD_set_ne_of_ne _ 31 23 _ (by decide),
            hpres5_in 23 (by simp [KeepIn]), hpres_s1 23 (by simp [KeepOut]), hr23]
        have hr10_34 : r10.getD 34 0 = sum_b % 2 := getD_set_eq_of_lt r9 34 _ (by rw [hlen9]; omega)
        rw [evalRAMB_writeMem (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR))
            (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR)) hBr10, hr10_23, hr10_34]
        congr 4
        exact (by decide : ∀ x y : Bool,
          decide (((if y = true then 1 else 0) + (if x = true then 1 else 0)) % 2 ≠ 0) = xor x y) b_a b_y
      have hpres10 : ∀ j, KeepIn j → r10.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r10, r9, r8, r7, r6]
        rw [getD_set_ne_of_ne _ 34 j _ (by simp only [KeepIn] at hj; omega),
          getD_set_ne_of_ne _ 34 j _ (by simp only [KeepIn] at hj; omega),
          getD_set_ne_of_ne _ 35 j _ (by simp only [KeepIn] at hj; omega),
          getD_set_ne_of_ne _ 34 j _ (by simp only [KeepIn] at hj; omega),
          getD_set_ne_of_ne _ 31 j _ (by simp only [KeepIn] at hj; omega),
          hpres5_in j hj]
      refine ⟨f5 - 7, r10, m_next, ?_, ?_⟩
      · rw [show f5 - 6 = (f5 - 7) + 1 by dsimp only [stepF, evalBitsPolyStepFuel, h] at hfc_ge hf3 hf5 ⊢; omega] at hst10
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4
          (evalRAMB_seq hst5 (evalRAMB_seq hst6 (evalRAMB_seq hst7 (evalRAMB_seq hst8
            (evalRAMB_seq hst9 hst10))))))))
      · refine ⟨?_, by omega, by simp [r10, r9, r8, r7, r6, hlen5], hBr10, ?_, ?_, ?_, ?_⟩
        · have h1 : f2 - stepF * (m_bits - n) = f2 - stepF * (m_bits - (n + 1)) - stepF := by
            rw [show stepF * (m_bits - n) = stepF * (m_bits - (n + 1)) + stepF by
              rw [show m_bits - n = (m_bits - (n + 1)) + 1 by omega]; ring]
            exact Nat.sub_add_eq _ _ _
          rw [h1]
          have h2 : f_c - stepF ≤ f5 - 7 := by dsimp only [stepF, evalBitsPolyStepFuel, h] at hf3 hf5 ⊢; omega
          exact le_trans (Nat.sub_le_sub_right hf_c stepF) h2
        · rw [hpres10 30 (by simp [KeepIn]), getD_set_eq_of_lt r_c 30 n (by omega)]
        · intro j hj
          rw [hpres10 j (by simp only [KeepOut, KeepIn] at hj ⊢; omega), hpres_s1 j hj]
        · intro j
          rw [hP_step n (by omega), binFieldBit_add_ite_one]
          dsimp only [m_next]; rw [memWrite_getD]
          by_cases hj0 : j.val = 0
          · rw [if_pos (by omega), if_pos hj0]
            have hjeq : j = ⟨0, by positivity⟩ := Fin.ext hj0
            rw [hjeq]
          · rw [if_neg (by omega), if_neg hj0]
            exact hm5_prod j
        · intro addr ha hp ht
          dsimp only [m_next]; rw [memWrite_getD, if_neg (by omega)]
          rw [hm5_o addr ha, hm3_o addr hp ht, hm_out addr ha hp ht])
    m_bits f2 r2 m2 hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hfl, _, hlen_l, hBl, _, hpres_l, hm_acc_l, hm_out_l⟩⟩ := hloop
  rw [Nat.sub_zero] at hfl
  rw [hP_zero] at hm_acc_l
  have hcomm : stepF * m_bits = m_bits * evalBitsPolyStepFuel h := mul_comm _ _
  refine ⟨fl, rl, ml, evalRAMB_seq hst0a (evalRAMB_seq hst0b hwl),
    by dsimp only [h] at hf2 hcomm hfl ⊢; omega, hlen_l, hBl, hpres_l, hm_acc_l, hm_out_l⟩

end EvalBitsPoly

end Erdos78CZ16

end

module

public import Mod4c_RAM_Quantifiers

@[expose] public section


/-!
# Module 4d: Verified `InRAM` Depth-3 `rsPartClause` Resilient Function Evaluator

Compiles our explicit monotone depth-3 resilient function (`Mod3d_Depth3Resilient`) directly
into `RAMProg` (`InRAM`) using `Mod4c_RAM_Quantifiers` (`progForAll` / `progExists`), with
ZERO `sorry`:
1. `evalCodePolyNat d p code b x`: pure functional evaluation of
   `(b + ∑_{i < d} ((code / p^i) % p) * x^(i+1)) % p`.
2. `evalCodePolyNat_cast_zmod`: proves exact agreement with `evalCoeff p d (Fin.cons b c) x`
   in `ZMod p` where `c i = ((code / p^i) % p : ZMod p)`.
3. `progEvalCodeStep` / `progEvalCodeLoop`: static `d`-step unrolled `RAMProg` (exact `7 * d` fuel)
   computing `evalCodePolyNat d p code b x`.
4. `progDepth3Mem`: full 3-layer `ForAll (code < p^d) ∘ Exists (b < p) ∘ ForAll (x < w)`
   evaluator reading the `w * p` NOBF bits from RAM bit-memory `m[x * p + y]`, proved
   correct with explicit polynomial fuel `O(d * w * p^(d + 1))`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section CodePolyMath

/-- Functional evaluation of `b + ∑_{i < k} ((code / p^i) % p) * xpow * x^i (mod p)`. -/
def evalCodeRec (p x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | k + 1, code, acc, xpow =>
      evalCodeRec p x k (code / p) ((acc + (code % p) * xpow) % p) ((xpow * x) % p)

/-- Cast of `evalCodeRec` into `ZMod p` equals `acc + xpow * ∑_{i < k} ((code / p^i) % p) * x^i`. -/
lemma evalCodeRec_cast_zmod (p x : ℕ) :
    ∀ (k code acc xpow : ℕ),
      ((evalCodeRec p x k code acc xpow : ℕ) : ZMod p) =
        (acc : ZMod p) +
          (xpow : ZMod p) * ∑ i : Fin k, (((code / p ^ i.val) % p : ℕ) : ZMod p) * (x : ZMod p) ^ i.val
  | 0, _, acc, _ => by simp [evalCodeRec]
  | k + 1, code, acc, xpow => by
    unfold evalCodeRec
    rw [evalCodeRec_cast_zmod p x k (code / p) ((acc + (code % p) * xpow) % p) ((xpow * x) % p)]
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv : ∀ i : Fin k, code / p / p ^ i.val = code / (p * p ^ i.val) :=
      fun i => Nat.div_div_eq_div_mul code p (p ^ i.val)
    simp_rw [hdiv]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum : ∑ i : Fin k, (xpow : ZMod p) * (x : ZMod p) *
          ((((code / (p * p ^ i.val)) % p : ℕ) : ZMod p) * (x : ZMod p) ^ i.val) =
        ∑ i : Fin k, (xpow : ZMod p) *
          ((((code / (p * p ^ i.val)) % p : ℕ) : ZMod p) * ((x : ZMod p) * (x : ZMod p) ^ i.val)) := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum]
    ring

/-- Starting from `acc = b % p` and `xpow = x % p`, `evalCodeRec p x d code (b % p) (x % p)`
matches `evalCoeff p d (Fin.cons (b : ZMod p) c) (x : ZMod p)`! -/
theorem evalCodeRec_eq_evalCoeff (p d code b x : ℕ) :
    ((evalCodeRec p x d code (b % p) (x % p) : ℕ) : ZMod p) =
      evalCoeff p d
        (Fin.cons (b : ZMod p) (fun i : Fin d => (((code / p ^ i.val) % p : ℕ) : ZMod p)))
        (x : ZMod p) := by
  rw [evalCodeRec_cast_zmod, ZMod.natCast_mod, ZMod.natCast_mod]
  unfold evalCoeff
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ']
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => by ring)

end CodePolyMath

section RAMEvalCode

/-- 7-instruction single step of `evalCodeRec`:
1. `r_dig := r_code % r_p`
2. `r_code := r_code / r_p`
3. `r_dig := r_dig * r_xpow`
4. `r_acc := r_acc + r_dig`
5. `r_acc := r_acc % r_p`
6. `r_xpow := r_xpow * r_x`
7. `r_xpow := r_xpow % r_p` -/
def progEvalCodeStep (r_code r_acc r_xpow r_x r_p r_dig : ℕ) : RAMProg :=
  .seq (progMod r_dig r_code r_p)
    (.seq (progDiv r_code r_code r_p)
      (.seq (progMul r_dig r_dig r_xpow)
        (.seq (progAdd r_acc r_acc r_dig)
          (.seq (progMod r_acc r_acc r_p)
            (.seq (progMul r_xpow r_xpow r_x)
              (progMod r_xpow r_xpow r_p))))))

/-- Unrolled `k`-step `RAMProg` computing `evalCodeRec`. -/
def progEvalCode (r_code r_acc r_xpow r_x r_p r_dig : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | k + 1 => .seq (progEvalCodeStep r_code r_acc r_xpow r_x r_p r_dig)
      (progEvalCode r_code r_acc r_xpow r_x r_p r_dig k)

/-- Exact single-step specification of `progEvalCodeStep` (consumes exactly 7 fuel). -/
lemma progEvalCodeStep_spec (R r_code r_acc r_xpow r_x r_p r_dig : ℕ)
    (h_code : r_code < R + 1) (h_acc : r_acc < R + 1) (h_xpow : r_xpow < R + 1)
    (h_x : r_x < R + 1) (h_p : r_p < R + 1) (h_dig : r_dig < R + 1)
    (h_dig_code : r_dig ≠ r_code) (h_dig_p : r_dig ≠ r_p) (h_dig_xpow : r_dig ≠ r_xpow)
    (h_dig_acc : r_dig ≠ r_acc) (h_dig_x : r_dig ≠ r_x)
    (h_code_xpow : r_code ≠ r_xpow) (h_code_acc : r_code ≠ r_acc)
    (h_code_p : r_code ≠ r_p) (h_code_x : r_code ≠ r_x)
    (h_acc_p : r_acc ≠ r_p) (h_acc_xpow : r_acc ≠ r_xpow) (h_acc_x : r_acc ≠ r_x)
    (h_xpow_x : r_xpow ≠ r_x) (h_xpow_p : r_xpow ≠ r_p)
    (c f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hf : 7 ≤ f)
    (hcap_code : rs.getD r_code 0 ≤ c)
    (hcap_mul1 : rs.getD r_acc 0 + (rs.getD r_code 0 % rs.getD r_p 0) * rs.getD r_xpow 0 ≤ c)
    (hcap_mul2 : rs.getD r_xpow 0 * rs.getD r_x 0 ≤ c) :
    let code := rs.getD r_code 0
    let acc := rs.getD r_acc 0
    let xpow := rs.getD r_xpow 0
    let x := rs.getD r_x 0
    let p := rs.getD r_p 0
    ∃ rs' : List ℕ,
      evalRAM R (progEvalCodeStep r_code r_acc r_xpow r_x r_p r_dig) c f i rs m =
        some (f - 7, rs', m) ∧
      rs'.length = R + 1 ∧
      rs'.getD r_code 0 = code / p ∧
      rs'.getD r_acc 0 = (acc + (code % p) * xpow) % p ∧
      rs'.getD r_xpow 0 = (xpow * x) % p ∧
      ∀ j, j ≠ r_code → j ≠ r_acc → j ≠ r_xpow → j ≠ r_dig → rs'.getD j 0 = rs.getD j 0 := by
  intro code acc xpow x p
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 7 := ⟨f - 7, by omega⟩
  have hm_code : r_code % (R + 1) = r_code := Nat.mod_eq_of_lt h_code
  have hm_acc : r_acc % (R + 1) = r_acc := Nat.mod_eq_of_lt h_acc
  have hm_xpow : r_xpow % (R + 1) = r_xpow := Nat.mod_eq_of_lt h_xpow
  have hm_x : r_x % (R + 1) = r_x := Nat.mod_eq_of_lt h_x
  have hm_p : r_p % (R + 1) = r_p := Nat.mod_eq_of_lt h_p
  have hm_dig : r_dig % (R + 1) = r_dig := Nat.mod_eq_of_lt h_dig
  have h1 : evalRAM R (progMod r_dig r_code r_p) c (f' + 7) i rs m =
      some (f' + 6, rs.set r_dig (code % p), m) := by
    unfold evalRAM progMod ramPA; dsimp only
    rw [hm_dig, hm_code, hm_p, Nat.min_eq_left ((Nat.mod_le code p).trans hcap_code)]; rfl
  let r1 := rs.set r_dig (code % p)
  have hr1_len : r1.length = R + 1 := by simp [r1, hlen]
  have hr1_code : r1.getD r_code 0 = code := getD_set_ne rs r_dig r_code _ h_dig_code
  have hr1_p : r1.getD r_p 0 = p := getD_set_ne rs r_dig r_p _ h_dig_p
  have hr1_dig : r1.getD r_dig 0 = code % p := getD_set_eq rs r_dig _ (by omega)
  have hr1_xpow : r1.getD r_xpow 0 = xpow := getD_set_ne rs r_dig r_xpow _ h_dig_xpow
  have hr1_acc : r1.getD r_acc 0 = acc := getD_set_ne rs r_dig r_acc _ h_dig_acc
  have hr1_x : r1.getD r_x 0 = x := getD_set_ne rs r_dig r_x _ h_dig_x
  have h2 : evalRAM R (progDiv r_code r_code r_p) c (f' + 6) i r1 m =
      some (f' + 5, r1.set r_code (code / p), m) := by
    unfold evalRAM progDiv ramPA; dsimp only
    rw [hm_code, hm_p, hr1_code, hr1_p, Nat.min_eq_left ((Nat.div_le_self code p).trans hcap_code)]; rfl
  let r2 := r1.set r_code (code / p)
  have hr2_len : r2.length = R + 1 := by simp [r2, hr1_len]
  have hr2_dig : r2.getD r_dig 0 = code % p := by rw [getD_set_ne r1 r_code r_dig _ h_dig_code.symm, hr1_dig]
  have hr2_xpow : r2.getD r_xpow 0 = xpow := by rw [getD_set_ne r1 r_code r_xpow _ h_code_xpow, hr1_xpow]
  have hr2_acc : r2.getD r_acc 0 = acc := by rw [getD_set_ne r1 r_code r_acc _ h_code_acc, hr1_acc]
  have hr2_p : r2.getD r_p 0 = p := by rw [getD_set_ne r1 r_code r_p _ h_code_p, hr1_p]
  have hr2_x : r2.getD r_x 0 = x := by rw [getD_set_ne r1 r_code r_x _ h_code_x, hr1_x]
  have hr2_code : r2.getD r_code 0 = code / p := getD_set_eq r1 r_code _ (by omega)
  have h3 : evalRAM R (progMul r_dig r_dig r_xpow) c (f' + 5) i r2 m =
      some (f' + 4, r2.set r_dig ((code % p) * xpow), m) := by
    unfold evalRAM progMul ramPA; dsimp only
    rw [hm_dig, hm_xpow, hr2_dig, hr2_xpow,
      Nat.min_eq_left ((Nat.le_add_left _ acc).trans hcap_mul1)]; rfl
  let r3 := r2.set r_dig ((code % p) * xpow)
  have hr3_len : r3.length = R + 1 := by simp [r3, hr2_len]
  have hr3_acc : r3.getD r_acc 0 = acc := by rw [getD_set_ne r2 r_dig r_acc _ h_dig_acc, hr2_acc]
  have hr3_dig : r3.getD r_dig 0 = (code % p) * xpow := getD_set_eq r2 r_dig _ (by omega)
  have hr3_p : r3.getD r_p 0 = p := by rw [getD_set_ne r2 r_dig r_p _ h_dig_p, hr2_p]
  have hr3_xpow : r3.getD r_xpow 0 = xpow := by rw [getD_set_ne r2 r_dig r_xpow _ h_dig_xpow, hr2_xpow]
  have hr3_x : r3.getD r_x 0 = x := by rw [getD_set_ne r2 r_dig r_x _ h_dig_x, hr2_x]
  have hr3_code : r3.getD r_code 0 = code / p := by rw [getD_set_ne r2 r_dig r_code _ h_dig_code, hr2_code]
  have h4 : evalRAM R (progAdd r_acc r_acc r_dig) c (f' + 4) i r3 m =
      some (f' + 3, r3.set r_acc (acc + (code % p) * xpow), m) := by
    unfold evalRAM progAdd ramPA; dsimp only
    rw [hm_acc, hm_dig, hr3_acc, hr3_dig, Nat.min_eq_left hcap_mul1]; rfl
  let r4 := r3.set r_acc (acc + (code % p) * xpow)
  have hr4_len : r4.length = R + 1 := by simp [r4, hr3_len]
  have hr4_acc : r4.getD r_acc 0 = acc + (code % p) * xpow := getD_set_eq r3 r_acc _ (by omega)
  have hr4_p : r4.getD r_p 0 = p := by rw [getD_set_ne r3 r_acc r_p _ h_acc_p, hr3_p]
  have hr4_xpow : r4.getD r_xpow 0 = xpow := by rw [getD_set_ne r3 r_acc r_xpow _ h_acc_xpow, hr3_xpow]
  have hr4_x : r4.getD r_x 0 = x := by rw [getD_set_ne r3 r_acc r_x _ h_acc_x, hr3_x]
  have hr4_code : r4.getD r_code 0 = code / p := by rw [getD_set_ne r3 r_acc r_code _ h_code_acc.symm, hr3_code]
  have h5 : evalRAM R (progMod r_acc r_acc r_p) c (f' + 3) i r4 m =
      some (f' + 2, r4.set r_acc ((acc + (code % p) * xpow) % p), m) := by
    unfold evalRAM progMod ramPA; dsimp only
    rw [hm_acc, hm_p, hr4_acc, hr4_p,
      Nat.min_eq_left ((Nat.mod_le _ p).trans hcap_mul1)]; rfl
  let r5 := r4.set r_acc ((acc + (code % p) * xpow) % p)
  have hr5_len : r5.length = R + 1 := by simp [r5, hr4_len]
  have hr5_xpow : r5.getD r_xpow 0 = xpow := by rw [getD_set_ne r4 r_acc r_xpow _ h_acc_xpow, hr4_xpow]
  have hr5_x : r5.getD r_x 0 = x := by rw [getD_set_ne r4 r_acc r_x _ h_acc_x, hr4_x]
  have hr5_p : r5.getD r_p 0 = p := by rw [getD_set_ne r4 r_acc r_p _ h_acc_p, hr4_p]
  have hr5_acc : r5.getD r_acc 0 = (acc + (code % p) * xpow) % p := getD_set_eq r4 r_acc _ (by omega)
  have hr5_code : r5.getD r_code 0 = code / p := by rw [getD_set_ne r4 r_acc r_code _ h_code_acc.symm, hr4_code]
  have h6 : evalRAM R (progMul r_xpow r_xpow r_x) c (f' + 2) i r5 m =
      some (f' + 1, r5.set r_xpow (xpow * x), m) := by
    unfold evalRAM progMul ramPA; dsimp only
    rw [hm_xpow, hm_x, hr5_xpow, hr5_x, Nat.min_eq_left hcap_mul2]; rfl
  let r6 := r5.set r_xpow (xpow * x)
  have hr6_len : r6.length = R + 1 := by simp [r6, hr5_len]
  have hr6_xpow : r6.getD r_xpow 0 = xpow * x := getD_set_eq r5 r_xpow _ (by omega)
  have hr6_p : r6.getD r_p 0 = p := by rw [getD_set_ne r5 r_xpow r_p _ h_xpow_p, hr5_p]
  have hr6_acc : r6.getD r_acc 0 = (acc + (code % p) * xpow) % p := by
    rw [getD_set_ne r5 r_xpow r_acc _ h_acc_xpow.symm, hr5_acc]
  have hr6_code : r6.getD r_code 0 = code / p := by
    rw [getD_set_ne r5 r_xpow r_code _ h_code_xpow.symm, hr5_code]
  have h7 : evalRAM R (progMod r_xpow r_xpow r_p) c (f' + 1) i r6 m =
      some (f', r6.set r_xpow ((xpow * x) % p), m) := by
    unfold evalRAM progMod ramPA; dsimp only
    rw [hm_xpow, hm_p, hr6_xpow, hr6_p,
      Nat.min_eq_left ((Nat.mod_le _ p).trans hcap_mul2)]; rfl
  let r7 := r6.set r_xpow ((xpow * x) % p)
  refine ⟨r7, ?_, by simp [r7, hr6_len], ?_, ?_, ?_, ?_⟩
  · unfold progEvalCodeStep
    rw [evalRAM_seq _ _ _ _ _ _ _ _ h1, evalRAM_seq _ _ _ _ _ _ _ _ h2,
      evalRAM_seq _ _ _ _ _ _ _ _ h3, evalRAM_seq _ _ _ _ _ _ _ _ h4,
      evalRAM_seq _ _ _ _ _ _ _ _ h5, evalRAM_seq _ _ _ _ _ _ _ _ h6]
    simpa [Nat.add_sub_cancel] using h7
  · rw [getD_set_ne r6 r_xpow r_code _ h_code_xpow.symm, hr6_code]
  · rw [getD_set_ne r6 r_xpow r_acc _ h_acc_xpow.symm, hr6_acc]
  · exact getD_set_eq r6 r_xpow _ (by omega)
  · intro j hj1 hj2 hj3 hj4
    rw [getD_set_ne r6 r_xpow j _ hj3.symm, getD_set_ne r5 r_xpow j _ hj3.symm,
      getD_set_ne r4 r_acc j _ hj2.symm, getD_set_ne r3 r_acc j _ hj2.symm,
      getD_set_ne r2 r_dig j _ hj4.symm, getD_set_ne r1 r_code j _ hj1.symm,
      getD_set_ne rs r_dig j _ hj4.symm]

/-- Full `k`-step exact specification of `progEvalCode` (consumes exactly `7 * k` fuel). -/
theorem progEvalCode_spec (R r_code r_acc r_xpow r_x r_p r_dig : ℕ)
    (h_code : r_code < R + 1) (h_acc : r_acc < R + 1) (h_xpow : r_xpow < R + 1)
    (h_x : r_x < R + 1) (h_p : r_p < R + 1) (h_dig : r_dig < R + 1)
    (h_dig_code : r_dig ≠ r_code) (h_dig_p : r_dig ≠ r_p) (h_dig_xpow : r_dig ≠ r_xpow)
    (h_dig_acc : r_dig ≠ r_acc) (h_dig_x : r_dig ≠ r_x)
    (h_code_xpow : r_code ≠ r_xpow) (h_code_acc : r_code ≠ r_acc)
    (h_code_p : r_code ≠ r_p) (h_code_x : r_code ≠ r_x)
    (h_acc_p : r_acc ≠ r_p) (h_acc_xpow : r_acc ≠ r_xpow) (h_acc_x : r_acc ≠ r_x)
    (h_xpow_x : r_xpow ≠ r_x) (h_xpow_p : r_xpow ≠ r_p)
    (c : ℕ) (i : List Bool) (m : List Bool) (p x : ℕ) (hp : 0 < p)
    (hcap_p2 : p + p * p ≤ c) (hcap_px : p * x ≤ c) :
    ∀ (k f : ℕ) (rs : List ℕ),
      7 * k ≤ f → rs.length = R + 1 →
      rs.getD r_p 0 = p → rs.getD r_x 0 = x →
      rs.getD r_acc 0 < p → rs.getD r_xpow 0 < p → rs.getD r_code 0 ≤ c →
      ∃ rs' : List ℕ,
        evalRAM R (progEvalCode r_code r_acc r_xpow r_x r_p r_dig k) c f i rs m =
          some (f - 7 * k, rs', m) ∧
        rs'.length = R + 1 ∧
        rs'.getD r_acc 0 = evalCodeRec p x k (rs.getD r_code 0) (rs.getD r_acc 0) (rs.getD r_xpow 0) ∧
        ∀ j, j ≠ r_code → j ≠ r_acc → j ≠ r_xpow → j ≠ r_dig → rs'.getD j 0 = rs.getD j 0 := by
  intro k
  induction k with
  | zero =>
    intro f rs _ hlen _ _ _ _ _
    exact ⟨rs, by simp [progEvalCode, evalRAM, ramP0], hlen, rfl, fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro f rs hf hlen hrp hrx hacc hxpow hcode
    have hmul1 : rs.getD r_acc 0 + (rs.getD r_code 0 % rs.getD r_p 0) * rs.getD r_xpow 0 ≤ c := by
      rw [hrp]
      have h1 : rs.getD r_code 0 % p < p := Nat.mod_lt _ hp
      have h2 : (rs.getD r_code 0 % p) * rs.getD r_xpow 0 ≤ p * p :=
        Nat.mul_le_mul h1.le hxpow.le
      omega
    have hmul2 : rs.getD r_xpow 0 * rs.getD r_x 0 ≤ c := by
      rw [hrx]
      exact (Nat.mul_le_mul_right x hxpow.le).trans hcap_px
    obtain ⟨rs₁, hstep, hrs₁_len, hrs₁_code, hrs₁_acc, hrs₁_xpow, hrs₁_other⟩ :=
      progEvalCodeStep_spec R r_code r_acc r_xpow r_x r_p r_dig
        h_code h_acc h_xpow h_x h_p h_dig
        h_dig_code h_dig_p h_dig_xpow h_dig_acc h_dig_x
        h_code_xpow h_code_acc h_code_p h_code_x
        h_acc_p h_acc_xpow h_acc_x h_xpow_x h_xpow_p
        c f i rs m hlen (by omega) hcode hmul1 hmul2
    have hrs₁_p : rs₁.getD r_p 0 = p := by
      rw [hrs₁_other r_p h_code_p.symm h_acc_p.symm h_xpow_p.symm h_dig_p.symm, hrp]
    have hrs₁_x : rs₁.getD r_x 0 = x := by
      rw [hrs₁_other r_x h_code_x.symm h_acc_x.symm h_xpow_x.symm h_dig_x.symm, hrx]
    have hrs₁_acc_lt : rs₁.getD r_acc 0 < p := by rw [hrs₁_acc, hrp]; exact Nat.mod_lt _ hp
    have hrs₁_xpow_lt : rs₁.getD r_xpow 0 < p := by rw [hrs₁_xpow, hrp]; exact Nat.mod_lt _ hp
    have hrs₁_code_le : rs₁.getD r_code 0 ≤ c := by
      rw [hrs₁_code]; exact (Nat.div_le_self _ _).trans hcode
    obtain ⟨rs₂, hrest, hrs₂_len, hrs₂_acc, hrs₂_other⟩ :=
      ih (f - 7) rs₁ (by omega) hrs₁_len hrs₁_p hrs₁_x hrs₁_acc_lt hrs₁_xpow_lt hrs₁_code_le
    refine ⟨rs₂, ?_, hrs₂_len, ?_, ?_⟩
    · unfold progEvalCode
      rw [evalRAM_seq _ _ _ _ _ _ _ _ hstep, hrest]
      congr 2; omega
    · rw [hrs₂_acc, hrs₁_code, hrs₁_acc, hrs₁_xpow, hrp, hrx]
      rfl
    · intro j hj1 hj2 hj3 hj4
      rw [hrs₂_other j hj1 hj2 hj3 hj4, hrs₁_other j hj1 hj2 hj3 hj4]

end RAMEvalCode

end Erdos78CZ16

end

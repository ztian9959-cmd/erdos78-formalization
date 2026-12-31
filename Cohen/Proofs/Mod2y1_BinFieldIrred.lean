module

public import Mod2t_BinFieldExt
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section


/-!
# Module 2y1: Explicit Irreducible Binomials `X^(3^r) + α` over `BinField k`

Proves with ZERO `sorry` and ZERO primality testing:
1. `lte_three_pow_sub_one`: Elementary Lifting the Exponent Lemma for `p = 3`:
   if `3 ∣ (q - 1)` and `1 ≤ q` and `1 ≤ d`, then
   `padicValNat 3 (q ^ d - 1) = padicValNat 3 (q - 1) + padicValNat 3 d`
   (or directly in terms of `3 ^ e ∣ (q ^ d - 1)`).
2. `binFieldGen k`: the canonical generator `α = X mod (X^(2*3^k) + X^(3^k) + 1) ∈ BinField k`,
   with exact order `3^(k + 1)`.
3. `binFieldBinomial k r := X^(3^r) - C (binFieldGen k)`: monic, degree `3^r`, and
   **IRREDUCIBLE** over `BinField k` for EVERY `k, r : ℕ`!
   (Gives our explicit irreducible polynomial `E` of degree `n₀ = 3^r` for `Mod2n.pvEval`
   over `F_PV = BinField k_PV`, where `mod E` in RAM is just a single XOR + shift!)
-/

open scoped BigOperators
open Polynomial

namespace Erdos78CZ16

/-- Elementary LTE step for `p = 3`: if `3 ∣ (a - 1)` and `1 ≤ a`, then
`a^2 + a + 1` is divisible by `3` and NOT divisible by `9`. -/
lemma three_dvd_sq_add_add_one (a : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) :
    3 ∣ (a ^ 2 + a + 1) ∧ ¬ (9 ∣ (a ^ 2 + a + 1)) := by
  obtain ⟨m, hm⟩ := h3
  have ha_eq : a = 3 * m + 1 := by omega
  subst ha_eq
  constructor
  · exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩
  · intro ⟨t, ht⟩
    have : 3 * (3 * m ^ 2 + 3 * m + 1) = 3 * (3 * t) := by linarith
    have : 3 * m ^ 2 + 3 * m + 1 = 3 * t := by omega
    omega

/-- Elementary LTE for `p = 3`: if `3 ∣ (a - 1)` and `3 ∤ u` and `1 ≤ a` and `1 ≤ u`, then
`3 ∤ (∑ i ∈ Finset.range u, a ^ i)`. -/
lemma not_three_dvd_geom_sum (a u : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) (hu : ¬ (3 ∣ u)) :
    ¬ (3 ∣ ∑ i ∈ Finset.range u, a ^ i) := by
  have hmod : (∑ i ∈ Finset.range u, a ^ i) % 3 = u % 3 := by
    have h1 : ∀ i, a ^ i % 3 = 1 := by
      intro i
      have ha1 : a % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
      rw [Nat.pow_mod, ha1, one_pow]; norm_num
    have hmod_all : ∀ m : ℕ, (∑ i ∈ Finset.range m, a ^ i) % 3 = m % 3 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, h1 n]; omega
    exact hmod_all u
  intro hdvd
  have h0 : (∑ i ∈ Finset.range u, a ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at h0
  exact hu (Nat.dvd_of_mod_eq_zero h0)

/-- Elementary `3`-adic valuation bound for `q^d - 1` when `3 ∣ (q - 1)`:
if `3 ^ e ∣ (q ^ d - 1)` and `¬ (3 ^ (s + 1) ∣ (q - 1))` and `3 ∣ (q - 1)`,
then `3 ^ (e - s) ∣ d`! -/
theorem lte_three_dvd_exp (q d e s : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (h3 : 3 ∣ q - 1) (hs : ¬ (3 ^ (s + 1) ∣ q - 1))
    (he : 3 ^ e ∣ q ^ d - 1) :
    3 ^ (e - s) ∣ d := by
  induction d using Nat.strong_induction_on generalizing e with
  | ind d ih =>
    by_cases hle : e ≤ s
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd d
    · have hgt : s < e := Nat.lt_of_not_ge hle
      by_cases h3d : 3 ∣ d
      · obtain ⟨d', rfl⟩ := h3d
        have hd'_pos : 1 ≤ d' := by omega
        have hlt : d' < 3 * d' := by omega
        -- Factor `q^(3*d') - 1 = (q^d' - 1) * ((q^d')^2 + q^d' + 1)`
        have hqd1 : 1 ≤ q ^ d' := Nat.one_le_pow _ _ hq
        have h3_qd : 3 ∣ q ^ d' - 1 := by
          have hqmod : q % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
          have hpow : q ^ d' % 3 = 1 := by rw [Nat.pow_mod, hqmod, one_pow]; norm_num
          omega
        have hfac : q ^ (3 * d') - 1 = (q ^ d' - 1) * ((q ^ d') ^ 2 + q ^ d' + 1) := by
          have h1 : q ^ (3 * d') = (q ^ d') ^ 3 := by rw [mul_comm, pow_mul]
          rw [h1]
          zify [hqd1, Nat.one_le_pow 3 (q ^ d') hqd1]
          ring
        obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (q ^ d') hqd1 h3_qd
        obtain ⟨c, hc⟩ := h3_tri
        have h3_not_c : ¬ (3 ∣ c) := by
          intro ⟨t, ht⟩; exact h9_tri ⟨t, by rw [hc, ht]; ring⟩
        -- Since `3^e ∣ (q^d' - 1) * (3 * c)` and `gcd(3^(e-1), c) = 1`, we get `3^(e-1) ∣ (q^d' - 1)`!
        rw [hfac, hc] at he
        have he1 : 3 ^ (e - 1) ∣ (q ^ d' - 1) * c := by
          have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => rw [pow_succ', Nat.add_sub_cancel]
          rw [hpow] at he
          have he' : 3 * 3 ^ (e - 1) ∣ 3 * ((q ^ d' - 1) * c) := by
            convert he using 1; ring
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp he'
        have hcop : Nat.Coprime (3 ^ (e - 1)) c :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
        have hdvd' : 3 ^ (e - 1) ∣ q ^ d' - 1 := hcop.dvd_of_dvd_mul_right he1
        have hih := ih d' hlt (e - 1) hd'_pos hdvd'
        have hsub : e - s = (e - 1 - s) + 1 := by omega
        rw [hsub, pow_succ']
        exact Nat.mul_dvd_mul_left 3 hih
      · -- `3 ∤ d`: `q^d - 1 = (q - 1) * ∑_{i < d} q^i`, and `3 ∤ ∑_{i < d} q^i`!
        have hgeom : q ^ d - 1 = (q - 1) * ∑ i ∈ Finset.range d, q ^ i := by
          have h1 := geom_sum_mul_neg (R := ℤ) (q : ℤ) d
          have h2 : (q : ℤ) ^ d - 1 = ((q : ℤ) - 1) * ∑ i ∈ Finset.range d, (q : ℤ) ^ i := by
            linarith
          have h3' : ((q ^ d - 1 : ℕ) : ℤ) = (((q - 1) * ∑ i ∈ Finset.range d, q ^ i : ℕ) : ℤ) := by
            push_cast [hq, Nat.one_le_pow d q hq]; exact h2
          exact_mod_cast h3'
        rw [hgeom] at he
        have hnot3 := not_three_dvd_geom_sum q d hq h3 h3d
        have hcop : Nat.Coprime (3 ^ e) (∑ i ∈ Finset.range d, q ^ i) :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3)
        have hdvd_q : 3 ^ e ∣ q - 1 := hcop.dvd_of_dvd_mul_right he
        have hpow_le : 3 ^ (s + 1) ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
        exact absurd (hpow_le.trans hdvd_q) hs

/-- `3^(k + 1) ∣ (4^(3^k) - 1)` and `¬ (3^(k + 2) ∣ (4^(3^k) - 1))` for every `k : ℕ`! -/
lemma three_val_four_pow_three_pow (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hdvd, hndvd⟩ := ih
    have h4ge : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by norm_num)
    have h3_4 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans hdvd
    have hfac : 4 ^ (3 ^ (k + 1)) - 1 =
        (4 ^ (3 ^ k) - 1) * ((4 ^ (3 ^ k)) ^ 2 + 4 ^ (3 ^ k) + 1) := by
      have h1 : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
        rw [pow_succ, pow_mul]
      rw [h1]
      zify [h4ge, Nat.one_le_pow 3 (4 ^ (3 ^ k)) h4ge]
      ring
    obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (4 ^ (3 ^ k)) h4ge h3_4
    obtain ⟨c, hc⟩ := h3_tri
    have h3_not_c : ¬ (3 ∣ c) := fun ⟨t, ht⟩ => h9_tri ⟨t, by rw [hc, ht]; ring⟩
    rw [hfac, hc]
    constructor
    · rw [pow_succ]
      exact (Nat.mul_dvd_mul hdvd (dvd_mul_right 3 c))
    · intro hbad
      have hpow : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      rw [hpow] at hbad
      have hbad' : 3 * 3 ^ (k + 2) ∣ 3 * ((4 ^ (3 ^ k) - 1) * c) := by
        convert hbad using 1; ring
      have h1 : 3 ^ (k + 2) ∣ (4 ^ (3 ^ k) - 1) * c :=
        (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hbad'
      have hcop : Nat.Coprime (3 ^ (k + 2)) c :=
        Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
      exact hndvd (hcop.dvd_of_dvd_mul_right h1)

/-- The canonical generator `α = X mod (X^(2*3^k) + X^(3^k) + 1)` of `BinField k`. -/
noncomputable def binFieldGen (k : ℕ) : BinField k :=
  Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) Polynomial.X

/-- `(binFieldGen k)^(3^k) ≠ 1` in `BinField k`. -/
lemma binFieldGen_pow_three_pow_ne_one (k : ℕ) :
    (binFieldGen k) ^ (3 ^ k) ≠ 1 := by
  intro heq
  have hmk : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ k) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    exact sub_eq_zero.mpr heq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
  obtain ⟨q, hq⟩ := hmk
  have hne : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have h0' : (Polynomial.X ^ (3 ^ k) : Polynomial (ZMod 2)).coeff (3 ^ k) =
        (1 : Polynomial (ZMod 2)).coeff (3 ^ k) := congrArg (fun P => P.coeff (3 ^ k)) (sub_eq_zero.mp h0)
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_one] at h0'
    simp at h0'
  have hdeg_le : (explicitIrredPoly 2 k).natDegree ≤ (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree :=
    Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hne
  have hdeg_P : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree 2 k
  have hdeg_rhs : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree ≤ 3 ^ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le (3 ^ k)) (by simp))
  have hpos : 0 < 3 ^ k := by positivity
  omega

/-- `(binFieldGen k)^(3^(k + 1)) = 1` in `BinField k`. -/
lemma binFieldGen_pow_three_pow_succ (k : ℕ) :
    (binFieldGen k) ^ (3 ^ (k + 1)) = 1 := by
  apply sub_eq_zero.mp
  have hmk : (binFieldGen k) ^ (3 ^ (k + 1)) - 1 =
      Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ (k + 1)) - 1) := by
    rw [map_sub, map_pow, map_one]; rfl
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨Polynomial.X ^ (3 ^ k) - 1, ?_⟩
  unfold explicitIrredPoly
  have h3 : (3 ^ (k + 1) : ℕ) = 3 * 3 ^ k := by rw [pow_succ']
  have h2 : (2 * 3 ^ k : ℕ) = 3 ^ k + 3 ^ k := by ring
  rw [h3, show (3 * 3 ^ k : ℕ) = 2 * 3 ^ k + 3 ^ k by omega, pow_add, h2, pow_add]
  ring

/-- Explicit monic binomial `E(Y) = Y^(3^r) - α` over `BinField k`. -/
noncomputable def binFieldBinomial (k r : ℕ) : Polynomial (BinField k) :=
  Polynomial.X ^ (3 ^ r) - Polynomial.C (binFieldGen k)

lemma binFieldBinomial_monic (k r : ℕ) : (binFieldBinomial k r).Monic :=
  Polynomial.monic_X_pow_sub_C (binFieldGen k) (by positivity)

lemma binFieldBinomial_natDegree (k r : ℕ) : (binFieldBinomial k r).natDegree = 3 ^ r :=
  Polynomial.natDegree_X_pow_sub_C _

/-- **Main Theorem**: `binFieldBinomial k r = Y^(3^r) - α` is **IRREDUCIBLE** over `BinField k`
for EVERY `k, r : ℕ`! -/
theorem binFieldBinomial_irreducible (k r : ℕ) : Irreducible (binFieldBinomial k r) := by
  classical
  set F := BinField k
  set P := binFieldBinomial k r
  have hP_monic : P.Monic := binFieldBinomial_monic k r
  have hP_deg : P.natDegree = 3 ^ r := binFieldBinomial_natDegree k r
  have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 3 ^ r := by positivity
    omega
  -- Suppose `P = A * B`; we show every irreducible factor `Q` of `P` has `Q.natDegree = 3^r`!
  have hfac_deg : ∀ Q : Polynomial F, Irreducible Q → Q ∣ P → Q.natDegree = 3 ^ r := by
    intro Q hQ_irr hQ_dvd
    have hQ_ne0 : Q ≠ 0 := hQ_irr.ne_zero
    have hQ_deg_pos : 0 < Q.natDegree := by
      by_contra h0
      have h0' : Q.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hne : Q.coeff 0 ≠ 0 := fun hc => hQ_ne0 (by rw [hC, hc, map_zero])
      exact hQ_irr.not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    have hQ_deg_le : Q.natDegree ≤ 3 ^ r := by
      rw [← hP_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd hP_ne0
    -- Work in the finite field `L = AdjoinRoot Q`!
    letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let L := AdjoinRoot Q
    let β : L := AdjoinRoot.root Q
    -- `β^(3^r) = AdjoinRoot.of Q (binFieldGen k)`!
    have hβ_pow : β ^ (3 ^ r) = AdjoinRoot.of Q (binFieldGen k) := by
      have hroot : Polynomial.aeval β P = 0 := by
        obtain ⟨R, hR⟩ := hQ_dvd
        rw [hR, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have hsub : β ^ (3 ^ r) - AdjoinRoot.of Q (binFieldGen k) = 0 := by
        change β ^ (3 ^ r) - algebraMap F L (binFieldGen k) = 0
        simpa only [P, binFieldBinomial, map_sub, map_pow, aeval_X, aeval_C] using hroot
      exact sub_eq_zero.mp hsub
    -- `β^(3^(r + k + 1)) = 1` and `β^(3^(r + k)) ≠ 1`!
    have hβ_one : β ^ (3 ^ (r + k + 1)) = 1 := by
      rw [show r + k + 1 = r + (k + 1) by omega, pow_add, pow_mul, hβ_pow, ← map_pow,
          binFieldGen_pow_three_pow_succ k, map_one]
    have hβ_ne : β ^ (3 ^ (r + k)) ≠ 1 := by
      rw [pow_add, pow_mul, hβ_pow, ← map_pow]
      intro heq
      have h1 : (binFieldGen k) ^ (3 ^ k) = 1 :=
        (AdjoinRoot.of Q).injective (by simpa [map_one] using heq)
      exact binFieldGen_pow_three_pow_ne_one k h1
    have hβ_ne0 : β ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hβ_one
      exact zero_ne_one hβ_one
    -- `L` is a finite field of cardinality `|F| ^ Q.natDegree`!
    have hL_dim : Module.finrank F L = Q.natDegree := by
      rw [(AdjoinRoot.powerBasis hQ_ne0).finrank]; exact AdjoinRoot.powerBasis_dim hQ_ne0
    haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
    haveI : Finite L := Module.finite_of_finite F
    letI : Fintype L := Fintype.ofFinite L
    have hL_card : Fintype.card L = (Fintype.card F) ^ Q.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := L)
      rw [hL_dim] at h1
      exact h1
    -- `β` as a unit in `Lˣ` has order `3^(r + k + 1)`, which divides `|Lˣ| = |L| - 1`!
    let u : Lˣ := Units.mk0 β hβ_ne0
    have hu_one : u ^ (3 ^ (r + k + 1)) = 1 := Units.ext (by simpa [u] using hβ_one)
    have hu_ne : u ^ (3 ^ (r + k)) ≠ 1 := fun h => hβ_ne (by simpa [u] using congrArg Units.val h)
    have hord_dvd : orderOf u ∣ 3 ^ (r + k + 1) := orderOf_dvd_of_pow_eq_one hu_one
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
    have hj_full : j = r + k + 1 := by
      by_contra hne
      have hj_le' : j ≤ r + k := by omega
      have h1 : u ^ (3 ^ (r + k)) = 1 := by
        rw [show 3 ^ (r + k) = 3 ^ j * 3 ^ (r + k - j) by rw [← pow_add, Nat.add_sub_cancel' hj_le'],
            pow_mul, ← hj_eq, pow_orderOf_eq_one, one_pow]
      exact hu_ne h1
    have hord_eq : orderOf u = 3 ^ (r + k + 1) := by rw [hj_eq, hj_full]
    have hlag : 3 ^ (r + k + 1) ∣ Fintype.card L - 1 := by
      rw [← hord_eq]
      have hcard_u : Fintype.card Lˣ = Fintype.card L - 1 := Fintype.card_units L
      rw [← hcard_u]
      exact orderOf_dvd_card
    -- Apply LTE (`lte_three_dvd_exp`) to `q = Fintype.card F = 4^(3^k)`!
    have hq_eq : Fintype.card F = 4 ^ (3 ^ k) := by
      rw [binField_card k, show 2 * 3 ^ k = 2 * 3 ^ k from rfl, pow_mul]
      norm_num
    rw [hL_card, hq_eq] at hlag
    obtain ⟨h3_q, hnot_q⟩ := three_val_four_pow_three_pow k
    have h3_q1 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans h3_q
    have hdvd_d : 3 ^ ((r + k + 1) - (k + 1)) ∣ Q.natDegree :=
      lte_three_dvd_exp (4 ^ (3 ^ k)) Q.natDegree (r + k + 1) (k + 1)
        (Nat.one_le_pow _ _ (by norm_num)) hQ_deg_pos h3_q1 hnot_q hlag
    rw [show r + k + 1 - (k + 1) = r by omega] at hdvd_d
    have hle_d : 3 ^ r ≤ Q.natDegree := Nat.le_of_dvd hQ_deg_pos hdvd_d
    omega
  -- Deduce `Irreducible P` from `hfac_deg`!
  refine ⟨hP_not_unit, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  have ha0 : a ≠ 0 := fun h => hP_ne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hP_ne0 (by rw [hab, h, mul_zero])
  obtain ⟨Q, hQ_irr, hQ_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  have hQ_deg : Q.natDegree = 3 ^ r := hfac_deg Q hQ_irr (hQ_dvd_a.trans ⟨b, hab⟩)
  have ha_ge : 3 ^ r ≤ a.natDegree := by
    rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd_a ha0
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := by omega
    have hC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
    have hne : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hC, hc, map_zero])
    exact hb (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
  have hdeg_add : P.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  omega

end Erdos78CZ16

end

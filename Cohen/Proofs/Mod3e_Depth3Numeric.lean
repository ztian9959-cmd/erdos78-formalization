module

public import Mod2k_AdviceGen_And_CGL
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section


/-!
# Module 3e: Closed-Form Numeric Bounds for Depth-3 `rsPartClause` Resilience (`hlow` & `hhigh`)

Bridges the abstract `hlow` / `hhigh` hypotheses of `Mod3d_Depth3Resilient.depth3_nobf_hits_both`
and `Mod2i_ConcreteTnmExt.cz16_depth3_rectangle_disperser` to pure elementary numeric inequalities
in `(p, d, w, q, s₀, ε)` with ZERO `sorry`:
1. `one_sub_pow_le_exp_neg`: `(1 - x)^n ≤ exp(-n * x)` for `0 ≤ x ≤ 1`.
2. `bernoulli_one_sub_pow`: `1 - n * x ≤ (1 - x)^n` for `0 ≤ x ≤ 1`.
3. `exp_neg_two_mul_le_one_sub`: `exp(-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1/2` (4-line algebraic proof).
4. `sum_choose_le_pow`: `∑ j ∈ Icc 1 s, (n.choose j : ℝ) ≤ (n + 1 : ℝ) ^ s`.
5. `disjoint_tribes_clean_zero_le`: upper bound on clean-clause uniform zero-probability via `exp`.
6. `disjoint_tribes_shrunk_zero_ge`: lower bound on shrunk-clause uniform zero-probability when
   at most `q` clauses are touched and every clause retains `≥ w - d` good bits.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ElementaryRealBounds

lemma one_sub_pow_le_exp_neg {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpow : (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
    pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at hpow
  have heq : (n : ℝ) * (-x) = -(n : ℝ) * x := by ring
  rw [heq] at hpow
  exact hpow

lemma bernoulli_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 - ((k : ℝ) + 1) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      have : (1 - (k : ℝ) * x) * (1 - x) - (1 - ((k : ℝ) + 1) * x) = (k : ℝ) * x ^ 2 := by ring
      have hnn : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      linarith
    exact hquad.trans hmul

/-- 4-line algebraic proof that `exp(-2*x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by
    have : (1 - x) * (1 + 2 * x) - 1 = x * (1 - 2 * x) := by ring
    have hnn : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    linarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg]
  calc
    (Real.exp (2 * x))⁻¹ = 1 / Real.exp (2 * x) := (one_div _).symm
    _ ≤ ((1 - x) * Real.exp (2 * x)) / Real.exp (2 * x) :=
        div_le_div_of_nonneg_right h3 hpos.le
    _ = 1 - x := mul_div_cancel_right₀ _ hpos.ne'

lemma exp_neg_two_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    Real.exp (-2 * (n : ℝ) * x) ≤ (1 - x) ^ n := by
  have h1 := exp_neg_two_mul_le_one_sub hx0 hx
  have hpow : (Real.exp (-2 * x)) ^ n ≤ (1 - x) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  rw [← Real.exp_nat_mul] at hpow
  have heq : (n : ℝ) * (-2 * x) = -2 * (n : ℝ) * x := by ring
  rw [heq] at hpow
  exact hpow

lemma sum_choose_le_pow (n s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, (n.choose j : ℝ) ≤ (n + 1 : ℝ) ^ s := by
  have hle : ∀ j ∈ Finset.Icc 1 s, (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by
    intro j _
    calc
      (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
      _ ≤ (n : ℝ) ^ j := div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
  calc
    ∑ j ∈ Finset.Icc 1 s, (n.choose j : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 s, (n : ℝ) ^ j := Finset.sum_le_sum hle
    _ ≤ ∑ j ∈ Finset.range (s + 1), (n : ℝ) ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]
        omega
    _ ≤ ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * (n : ℝ) ^ j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjle : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc1 : (1 : ℝ) ≤ (s.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjle
        nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) j]
    _ = ((n : ℝ) + 1) ^ s := by
        rw [add_pow]
        refine Finset.sum_congr rfl (fun j _ => by ring)

end ElementaryRealBounds

section DisjointTribesNumeric

variable {M B : ℕ}

/-- Upper bound on the uniform zero-probability of `Good` pairwise disjoint clauses of width `w`:
`1 - ν(∃ b ∈ Good, clauseTrue C b) ≤ exp(-|Good| / 2^w)`. -/
theorem disjoint_tribes_clean_zero_le (C : Fin B → Finset (Fin M)) (Good : Finset (Fin B)) (w : ℕ)
    (hdisj : ∀ i ∈ Good, ∀ j ∈ Good, i ≠ j → Disjoint (C i) (C j))
    (hcard : ∀ i ∈ Good, (C i).card = w) :
    1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue C b z) ≤
      Real.exp (-(Good.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
  let ν := FinDist.univUniform (α := Fin M → Bool)
  have hcompl : ν.event (fun z => ∃ b ∈ Good, clauseTrue C b z) +
      ν.event (fun z => ∀ b ∈ Good, ¬ clauseTrue C b z) = 1 := by
    unfold FinDist.event
    rw [← ν.sum_eq_one, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : ∃ b ∈ Good, clauseTrue C b z
    · have hnot : ¬ ∀ b ∈ Good, ¬ clauseTrue C b z := by push Not; exact h
      simp [h, hnot]
    · simp [h]
  have hzero := disjoint_tribes_uniform_zero_prob C Good hdisj
  have hprod : ∏ i ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C i).card) =
      (1 - (1 : ℝ) / (2 : ℝ) ^ w) ^ Good.card := by
    have hpt : ∀ i ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C i).card) = 1 - (1 : ℝ) / (2 : ℝ) ^ w :=
      fun i hi => by rw [hcard i hi]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have h1le : (1 : ℝ) / (2 : ℝ) ^ w ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hexp := one_sub_pow_le_exp_neg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w) h1le Good.card
  change 1 - ν.event (fun z => ∃ b ∈ Good, clauseTrue C b z) ≤ _
  linarith [hcompl, hzero, hprod, hexp]

/-- Lower bound on the uniform zero-probability of shrunk pairwise disjoint clauses `C' b = C b ∩ G`:
if every `C b` has width `w ≥ 1`, at most `q` clauses are touched (`C b ⊈ G`), and every touched
clause retains at least `w - d` good bits (`1 ≤ w - d`), then
`exp(-2 * B / 2^w) * (1 - q / 2^(w - d)) ≤ 1 - ν(∃ b, clauseTrue C' b)`. -/
theorem disjoint_tribes_shrunk_zero_ge (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (w d q : ℕ)
    (hw1 : 1 ≤ w)
    (hdisj : ∀ i j : Fin B, i ≠ j → Disjoint (C i) (C j))
    (hcard : ∀ i : Fin B, (C i).card = w)
    (htouch_card : (Finset.univ.filter (fun b : Fin B => ¬ (C b ⊆ G))).card ≤ q)
    (hret : ∀ b : Fin B, w - d ≤ (C b ∩ G).card) :
    let C' : Fin B → Finset (Fin M) := fun b => C b ∩ G
    Real.exp (-2 * (B : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
      (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d))) ≤
    1 - (FinDist.univUniform (α := Fin M → Bool)).event
      (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B)), clauseTrue C' b z) := by
  intro C'
  let ν := FinDist.univUniform (α := Fin M → Bool)
  have hcompl : ν.event (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B)), clauseTrue C' b z) +
      ν.event (fun z => ∀ b ∈ (Finset.univ : Finset (Fin B)), ¬ clauseTrue C' b z) = 1 := by
    unfold FinDist.event
    rw [← ν.sum_eq_one, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : ∃ b : Fin B, clauseTrue C' b z
    · have hnot : ¬ ∀ b : Fin B, ¬ clauseTrue C' b z := by push Not; exact h
      simp [h, hnot]
    · have hall : ∀ b : Fin B, ¬ clauseTrue C' b z := by push Not at h; exact h
      simp [h, hall]
  have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin B)), ∀ j ∈ (Finset.univ : Finset (Fin B)),
      i ≠ j → Disjoint (C' i) (C' j) :=
    fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hzero := disjoint_tribes_uniform_zero_prob C' Finset.univ hdisj'
  -- Split product over `Good` (`C b ⊆ G`) and `Touched` (`¬ C b ⊆ G`)
  let Good := Finset.univ.filter (fun b : Fin B => C b ⊆ G)
  let Touched := Finset.univ.filter (fun b : Fin B => ¬ (C b ⊆ G))
  have hsplit : ∏ b : Fin B, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card) =
      (∏ b ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) *
      (∏ b ∈ Touched, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) := by
    rw [← Finset.prod_union]
    · congr 1; ext b; simp [Good, Touched, em]
    · rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have h1le_w : (1 : ℝ) / (2 : ℝ) ^ w ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw1
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hgood_ge : Real.exp (-2 * (B : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ≤
      ∏ b ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card) := by
    have hpt : ∀ b ∈ Good, 1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card = 1 - (1 : ℝ) / (2 : ℝ) ^ w := by
      intro b hb
      have hsub : C b ⊆ G := (Finset.mem_filter.mp hb).2
      have heq : C' b = C b := Finset.inter_eq_left.mpr hsub
      rw [heq, hcard b]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
    have hGB : Good.card ≤ B := by
      calc Good.card ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_univ _
      _ = B := by simp
    have hpow_ge : (1 - (1 : ℝ) / (2 : ℝ) ^ w) ^ B ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ w) ^ Good.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w by positivity]) hGB
    exact (exp_neg_two_mul_pow_le (by positivity) h1le_w B).trans hpow_ge
  have htouch_ge : 1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)) ≤
      ∏ b ∈ Touched, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card) := by
    have h1le_wd : (1 : ℝ) / (2 : ℝ) ^ (w - d) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hterm : ∀ b ∈ Touched,
        1 - (1 : ℝ) / (2 : ℝ) ^ (w - d) ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card := by
      intro b _
      have hpow : (2 : ℝ) ^ (w - d) ≤ (2 : ℝ) ^ (C' b).card :=
        pow_le_pow_right₀ (by norm_num) (hret b)
      have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (w - d)) hpow
      linarith
    have hprod_ge : (1 - (1 : ℝ) / (2 : ℝ) ^ (w - d)) ^ Touched.card ≤
        ∏ b ∈ Touched, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card) := by
      rw [← Finset.prod_const]
      gcongr with b hb
      · linarith
      · exact hret b
    have hbern := bernoulli_one_sub_pow (by positivity) h1le_wd Touched.card
    have hq_cast : (Touched.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast htouch_card
    have hlin : 1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)) ≤
        1 - (Touched.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)) := by
      nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (w - d) by positivity]
    exact (hlin.trans hbern).trans hprod_ge
  have hnn_good : 0 ≤ ∏ b ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card) :=
    Finset.prod_nonneg (fun b _ => by
      have : (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      linarith)
  have hmul : Real.exp (-2 * (B : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
      (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d))) ≤
      (∏ b ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) *
      (∏ b ∈ Touched, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) := by
    by_cases hneg : 1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)) ≤ 0
    · have hL : Real.exp (-2 * (B : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
          (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
      have hR : 0 ≤ (∏ b ∈ Good, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) *
          (∏ b ∈ Touched, (1 - (1 : ℝ) / (2 : ℝ) ^ (C' b).card)) :=
        mul_nonneg hnn_good (Finset.prod_nonneg (fun b _ => by
          have : (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          linarith))
      linarith
    · push Not at hneg
      exact mul_le_mul hgood_ge htouch_ge hneg.le hnn_good
  change _ ≤ 1 - ν.event (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B)), clauseTrue C' b z)
  linarith [hcompl, hzero, hsplit, hmul]

end DisjointTribesNumeric

end Erdos78CZ16

end

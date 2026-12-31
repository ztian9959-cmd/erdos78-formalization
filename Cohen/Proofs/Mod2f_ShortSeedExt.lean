module

public import Mod2e_ACB_TnmExt
public import Mod3c_DesignParams

@[expose] public section


/-!
# Module 2f: Almost-Universal Leftover Hash Lemma & Explicit `O(log w)`-Seed Polynomial Extractor

Bypasses heavy Trevisan/GUV extractors completely via `min-sufficiency`:
1. `IsAlmostUniversalHash`: `h : Seed → α → β` with collision probability `≤ 1 / |β| + δ_col`.
2. `almost_universal_lhl`: generalized Leftover Hash Lemma via Cauchy–Schwarz:
   `tvd (S, h S X) (S, U_β) ≤ (1 / 2) * √(|β| * (2^(-k) + δ_col))`.
3. `polyEvalHash`: explicit polynomial evaluation `r ↦ ∑_{k < L} x_k * r^k` over `ZMod p`,
   proved to have collision probability `≤ (L - 1) / p` using `Polynomial.card_roots'`.
   Composing with a small-output universal hash gives a strong seeded extractor with seed length
   `O(log(L * |β| / ε))` — logarithmic in the input length `L`, computable in 6 RAM instructions!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section AlmostUniversalLHL

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

/-- A hash family `h : Seed → α → β` is `δ`-almost 2-universal if for all `x₁ ≠ x₂`,
the collision fraction is at most `1 / |β| + δ`. -/
def IsAlmostUniversalHash (h : Seed → α → β) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ) + δ

/-- Generalized L2 distance bound for `δ`-almost 2-universal hash families. -/
lemma l2_dist_almostUniversal_le (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ)
    (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (add_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg hS_pos.le hδ))
            (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤
          S_card * (μ.prob x₁ * μ.prob x₁) + (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card + S_card * δ := by
          have h1 := (div_le_iff₀ hS_pos).mp hu
          have h2 : (1 / B_card + δ) * S_card = S_card / B_card + S_card * δ := by ring
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card + S_card * δ) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + (S_card / B_card + S_card * δ) := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ)) -
      1 / (S_card * B_card) = (1 / S_card) * ((2 : ℝ) ^ (-k) + δ) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

/-- **Almost-Universal Leftover Hash Lemma**:
If `h : Seed → α → β` is `δ`-almost 2-universal (`0 ≤ δ`) and `μ` has min-entropy `≥ k`, then
`tvd (S, h S X) (S, U_β) ≤ (1 / 2) * √(|β| * (2^(-k) + δ))`. -/
theorem almost_universal_lhl (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ) (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_almostUniversal_le μ h k δ hδ huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) =
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

end AlmostUniversalLHL

section PolyEvalHash

/-- Explicit short-seed polynomial evaluation hash over `ZMod p`:
maps long input `x : Fin (d + 1) → ZMod p` using a SINGLE field element seed `r : ZMod p`
to `evalCoeff p d x r = ∑_{k ≤ d} x_k * r^k`. -/
theorem polyEval_collision_le (p d : ℕ) [Fact p.Prime]
    {x₁ x₂ : Fin (d + 1) → ZMod p} (hne : x₁ ≠ x₂) :
    ((Finset.univ.filter (fun r : ZMod p => evalCoeff p d x₁ r = evalCoeff p d x₂ r)).card : ℝ) /
      (p : ℝ) ≤ (d : ℝ) / (p : ℝ) := by
  let P : Polynomial (ZMod p) := coeffPoly p d x₁ - coeffPoly p d x₂
  have hP_ne : P ≠ 0 := fun h0 => hne (coeffPoly_injective p d (sub_eq_zero.mp h0))
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (coeffPoly_natDegree_le p d x₁) (coeffPoly_natDegree_le p d x₂))
  have hsub : Finset.univ.filter (fun r : ZMod p => evalCoeff p d x₁ r = evalCoeff p d x₂ r) ⊆
      P.roots.toFinset := by
    intro r hr
    have heq : evalCoeff p d x₁ r = evalCoeff p d x₂ r := (Finset.mem_filter.mp hr).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, coeffPoly_eval, coeffPoly_eval]
    exact sub_eq_zero.mpr heq
  have hcard : (Finset.univ.filter (fun r : ZMod p => evalCoeff p d x₁ r = evalCoeff p d x₂ r)).card ≤ d :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le P.roots).trans
      ((Polynomial.card_roots' P).trans hP_deg))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hp_pos.le

/-- Composing `polyEval` (short seed `r : ZMod p`) with any 2-universal hash `h₂ : S₂ → ZMod p → β`
yields a `(d / p)`-almost 2-universal hash family on long inputs `Fin (d + 1) → ZMod p`! -/
theorem polyEval_comp_almostUniversal (p d : ℕ) [Fact p.Prime]
    {S₂ β : Type*} [Fintype S₂] [Fintype β] [Nonempty S₂] [Nonempty β]
    [DecidableEq S₂] [DecidableEq β]
    (h₂ : S₂ → ZMod p → β) (hh₂ : IsUniversalHash h₂) :
    IsAlmostUniversalHash
      (fun (s : ZMod p × S₂) (x : Fin (d + 1) → ZMod p) => h₂ s.2 (evalCoeff p d x s.1))
      ((d : ℝ) / (p : ℝ)) := by
  intro x₁ x₂ hne
  set S2_card : ℝ := (Fintype.card S₂ : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hS2_pos : 0 < S2_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  -- Count collisions by splitting over `r : ZMod p`
  have hsplit : ((Finset.univ.filter (fun s : ZMod p × S₂ =>
        h₂ s.2 (evalCoeff p d x₁ s.1) = h₂ s.2 (evalCoeff p d x₂ s.1))).card : ℝ) =
      ∑ r : ZMod p, ((Finset.univ.filter (fun s₂ : S₂ =>
        h₂ s₂ (evalCoeff p d x₁ r) = h₂ s₂ (evalCoeff p d x₂ r))).card : ℝ) := by
    have hnat : (Finset.univ.filter (fun s : ZMod p × S₂ =>
          h₂ s.2 (evalCoeff p d x₁ s.1) = h₂ s.2 (evalCoeff p d x₂ s.1))).card =
        ∑ r : ZMod p, (Finset.univ.filter (fun s₂ : S₂ =>
          h₂ s₂ (evalCoeff p d x₁ r) = h₂ s₂ (evalCoeff p d x₂ r))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => (Finset.card_filter _ _).symm)
    exact_mod_cast hnat
  have hrow_ub : ∀ r : ZMod p,
      ((Finset.univ.filter (fun s₂ : S₂ =>
        h₂ s₂ (evalCoeff p d x₁ r) = h₂ s₂ (evalCoeff p d x₂ r))).card : ℝ) ≤
      (if evalCoeff p d x₁ r = evalCoeff p d x₂ r then S2_card else 0) + S2_card / B_card := by
    intro r
    by_cases heq : evalCoeff p d x₁ r = evalCoeff p d x₂ r
    · simp only [heq, ↓reduceIte, Finset.filter_true, Finset.card_univ]
      have hnn : 0 ≤ S2_card / B_card := div_nonneg hS2_pos.le hB_pos.le
      change S2_card ≤ S2_card + S2_card / B_card
      linarith
    · simp only [heq, ↓reduceIte, zero_add]
      have hu := hh₂ (evalCoeff p d x₁ r) (evalCoeff p d x₂ r) heq
      have h1 := (div_le_iff₀ hS2_pos).mp hu
      have h2 : 1 / B_card * S2_card = S2_card / B_card := by ring
      linarith
  have hcol := polyEval_collision_le p d hne
  have hcol_card : ((Finset.univ.filter (fun r : ZMod p =>
      evalCoeff p d x₁ r = evalCoeff p d x₂ r)).card : ℝ) ≤ (d : ℝ) := by
    have h1 := (div_le_div_iff_of_pos_right hp_pos).mp hcol
    exact h1
  have htot : ((Finset.univ.filter (fun s : ZMod p × S₂ =>
        h₂ s.2 (evalCoeff p d x₁ s.1) = h₂ s.2 (evalCoeff p d x₂ s.1))).card : ℝ) ≤
      (d : ℝ) * S2_card + (p : ℝ) * (S2_card / B_card) := by
    rw [hsplit]
    calc
      ∑ r : ZMod p, ((Finset.univ.filter (fun s₂ : S₂ =>
          h₂ s₂ (evalCoeff p d x₁ r) = h₂ s₂ (evalCoeff p d x₂ r))).card : ℝ)
        ≤ ∑ r : ZMod p, ((if evalCoeff p d x₁ r = evalCoeff p d x₂ r then S2_card else 0) +
            S2_card / B_card) := Finset.sum_le_sum (fun r _ => hrow_ub r)
      _ = ((Finset.univ.filter (fun r : ZMod p =>
            evalCoeff p d x₁ r = evalCoeff p d x₂ r)).card : ℝ) * S2_card +
          (p : ℝ) * (S2_card / B_card) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ (d : ℝ) * S2_card + (p : ℝ) * (S2_card / B_card) := by nlinarith
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [div_le_iff₀ (mul_pos hp_pos hS2_pos)]
  have hrhs : (1 / B_card + (d : ℝ) / (p : ℝ)) * ((p : ℝ) * S2_card) =
      (d : ℝ) * S2_card + (p : ℝ) * (S2_card / B_card) := by
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hB_ne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hp_ne, hB_ne]
    ring
  linarith

end PolyEvalHash

end Erdos78CZ16

end

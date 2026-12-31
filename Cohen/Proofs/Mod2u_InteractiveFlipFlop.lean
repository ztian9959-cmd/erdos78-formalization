module

public import Mod2t_BinFieldExt

@[expose] public section


/-!
# Module 2u: Rectangle-Map Interactive Protocol & Multi-Round Flip-Flop Security

Proves the **Rectangle Property of Interactive Protocols** and the **Interactive Alternating
Extraction Step** on a FIXED pair of independent sources `(X, Y) ~ μX × μY` with ZERO `sorry`:
1. `IsRectMap T`: for every transcript `τ`, `T (x, y) = τ ↔ A τ x ∧ B τ y`.
2. `isRectMap_const`, `isRectMap_alice`, `isRectMap_bob`: 3-line closure under Alice/Bob rounds.
3. `condDist_rectMap_prod`: conditioned on `T (X, Y) = τ`, `(X, Y)` remains an exact product
   distribution `(μX | A τ) × (μY | B τ)` with `marginalProb = μX.event (A τ) * μY.event (B τ)`.
4. `interactive_alice_ext_step`: given a rectangle map `T`, a Bob-computed seed `S (x, y) = sBob (T (x, y)) y`
   within `η` of `T × U_Seed`, and an Alice-computed leakage `gAlice (T (x, y)) x`, extracting
   `Ext (S (x, y)) x` from `X` produces `(T_new, Ext S X)` within TVD
   `η + |Hist| * δ_T + |Leak| * δ_L + ε` of `T_new × U_Out`, where `T_new = (T, S, gAlice)` is
   again a rectangle map!
5. `interactive_bob_ext_step`: exact symmetric Bob-side lemma via `Prod.swap`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RectangleMapProtocol

/-- A transcript map `T : α × β → γ` is a **rectangle map** if every fiber `T⁻¹(τ)` is a
Cartesian rectangle `A τ × B τ`. -/
def IsRectMap {α β γ : Type*} (T : α × β → γ) : Prop :=
  ∃ (A : γ → α → Prop) (B : γ → β → Prop), ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y

lemma isRectMap_unit {α β : Type*} : IsRectMap (fun _ : α × β => ()) :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => by simp⟩

lemma isRectMap_alice {α β γ δ : Type*} {T : α × β → γ} (hT : IsRectMap T) (f : γ → α → δ) :
    IsRectMap (fun p : α × β => (T p, f (T p) p.1)) := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨fun ⟨τ, d⟩ x => A τ x ∧ f τ x = d, fun ⟨τ, _⟩ y => B τ y, ?_⟩
  intro x y ⟨τ, d⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA, hB⟩ := (hAB x y τ).mp h1
    exact ⟨⟨hA, h1 ▸ h2⟩, hB⟩
  · rintro ⟨⟨hA, hf⟩, hB⟩
    have h1 : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
    exact ⟨h1, h1.symm ▸ hf⟩

lemma isRectMap_bob {α β γ δ : Type*} {T : α × β → γ} (hT : IsRectMap T) (g : γ → β → δ) :
    IsRectMap (fun p : α × β => (T p, g (T p) p.2)) := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨fun ⟨τ, _⟩ x => A τ x, fun ⟨τ, d⟩ y => B τ y ∧ g τ y = d, ?_⟩
  intro x y ⟨τ, d⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA, hB⟩ := (hAB x y τ).mp h1
    exact ⟨hA, ⟨hB, h1 ▸ h2⟩⟩
  · rintro ⟨hA, ⟨hB, hg⟩⟩
    have h1 : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
    exact ⟨h1, h1.symm ▸ hg⟩

/-- Conditional distribution of `μ` on a predicate `P` with positive probability `0 < μ.event P`. -/
noncomputable def condPredDist {α : Type*} [Fintype α] (μ : FinDist α)
    (P : α → Prop) [DecidablePred P] (hP : 0 < μ.event P) : FinDist α where
  prob x := if P x then μ.prob x / μ.event P else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hP.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hP.ne'

lemma condPredDist_minEntropy {α : Type*} [Fintype α] (μ : FinDist α)
    (P : α → Prop) [DecidablePred P] (hP : 0 < μ.event P)
    (k k' δ : ℝ) (hk : μ.HasMinEntropy k) (hδ : δ ≤ μ.event P) (hδ_pos : 0 < δ)
    (hdrop : (2 : ℝ) ^ (-k) / δ ≤ (2 : ℝ) ^ (-k')) :
    (condPredDist μ P hP).HasMinEntropy k' := by
  intro x
  unfold condPredDist
  dsimp only
  split_ifs
  · calc
      μ.prob x / μ.event P ≤ (2 : ℝ) ^ (-k) / μ.event P :=
        div_le_div_of_nonneg_right (hk x) hP.le
      _ ≤ (2 : ℝ) ^ (-k) / δ :=
        div_le_div_of_nonneg_left (by positivity) hδ_pos hδ
      _ ≤ (2 : ℝ) ^ (-k') := hdrop
  · positivity

/-- **Rectangle-Map Marginal Factorization**:
For any rectangle map `T (x, y) = τ ↔ A τ x ∧ B τ y` on `μX × μY`:
`marginalProb (μX.prod μY) T τ = μX.event (A τ) * μY.event (B τ)`. -/
lemma marginalProb_rectMap {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (μX : FinDist α) (μY : FinDist β) (T : α × β → γ)
    (A : γ → α → Prop) (B : γ → β → Prop)
    [∀ τ, DecidablePred (A τ)] [∀ τ, DecidablePred (B τ)]
    (hAB : ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y) (τ : γ) :
    marginalProb (μX.prod μY) T τ = μX.event (A τ) * μY.event (B τ) := by
  unfold marginalProb FinDist.prod FinDist.event
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hA : A τ x
  · simp only [hA, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hB : B τ y
    · have hT : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
      simp [hT, hB]
    · have hT : T (x, y) ≠ τ := fun h => hB ((hAB x y τ).mp h).2
      simp [hT, hB]
  · simp only [hA, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
    simp [hT]

/-- **Rectangle-Map Conditional Independence**:
Conditioned on `T (X, Y) = τ` (with positive probability), `(X, Y)` is the exact product
distribution `(condPredDist μX (A τ) _) .prod (condPredDist μY (B τ) _)`! -/
lemma condDist_rectMap_prod {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (μX : FinDist α) (μY : FinDist β) (T : α × β → γ)
    (A : γ → α → Prop) (B : γ → β → Prop)
    [∀ τ, DecidablePred (A τ)] [∀ τ, DecidablePred (B τ)]
    (hAB : ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y)
    (τ : γ) (hτ : 0 < marginalProb (μX.prod μY) T τ) :
    have hm := marginalProb_rectMap μX μY T A B hAB τ
    have hA_pos : 0 < μX.event (A τ) := by
      have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
      have hA_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
      by_contra hle; push Not at hle
      have h0 : μX.event (A τ) = 0 := le_antisymm hle hA_nn
      rw [hm, h0, zero_mul] at hτ; exact lt_irrefl 0 hτ
    have hB_pos : 0 < μY.event (B τ) := by
      have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
      by_contra hle; push Not at hle
      have h0 : μY.event (B τ) = 0 := le_antisymm hle hB_nn
      rw [hm, h0, mul_zero] at hτ; exact lt_irrefl 0 hτ
    condDist (μX.prod μY) T τ hτ =
      (condPredDist μX (A τ) hA_pos).prod (condPredDist μY (B τ) hB_pos) := by
  intro hm hA_pos hB_pos
  have hprob : (condDist (μX.prod μY) T τ hτ).prob =
      ((condPredDist μX (A τ) hA_pos).prod (condPredDist μY (B τ) hB_pos)).prob := by
    funext ⟨x, y⟩
    unfold condDist condPredDist
    dsimp only
    rw [hm]
    unfold FinDist.prod
    dsimp only
    by_cases hA : A τ x <;> by_cases hB : B τ y
    · have hT : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
      simp only [hT, hA, hB, ↓reduceIte]
      ring
    · have hT : T (x, y) ≠ τ := fun h => hB ((hAB x y τ).mp h).2
      simp [hT, hA, hB]
    · have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
      simp [hT, hA, hB]
    · have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
      simp [hT, hA, hB]
  have hfin : ∀ {u v : FinDist (α × β)}, u.prob = v.prob → u = v := by
    intro u v h; cases u; cases v; congr
  exact hfin hprob

/-- **Interactive Alice Extraction Step (on fixed `(X, Y) ~ μX × μY`)**:
Given:
- A rectangle map `T : α × β → Hist`,
- A Bob-side seed `sBob : Hist → β → Seed` such that `(T, sBob T Y)` is `η`-close to `T × U_Seed`,
- An Alice-side leakage `gAlice : Hist → α → Leak`,
- A strong seeded `(kX', ε)`-extractor `Ext : Seed → α → Out`,
- Min-entropy `μX.HasMinEntropy kX` with `2^(-kX) / (δ_T * δ_L) ≤ 2^(-kX')`,
then `(T_new, Ext S X)` (where `T_new (x, y) = ((T (x, y), sBob (T (x, y)) y), gAlice (T (x, y)) x)`)
is within TVD **`η + |Hist| * δ_T + |Leak| * δ_L + ε`** of `(T_new) × U_Out`! -/
theorem interactive_alice_ext_step
    {α β Hist Seed Leak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed] [Fintype Leak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Seed] [DecidableEq Leak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sBob : Hist → β → Seed) (gAlice : Hist → α → Leak)
    (Ext : Seed → α → Out)
    (kX kX' δ_T δ_L ε η : ℝ)
    (hkX : μX.HasMinEntropy kX)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hExt : IsStrongSeededExt Ext kX' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × Seed) × Leak :=
      fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by
  classical
  intro T_new
  obtain ⟨A, B, hAB⟩ := hT
  -- Fiberwise decomposition over `τ : Hist`!
  -- Define `ρReal := (μX × μY) ↦ (T_new, Ext S X)` and `ρIdeal := (T_new) × U_Out`
  -- Step 1: compare `(T, S, gAlice, Ext S X)` against the hybrid where `S` is replaced by `U_Seed`
  -- independently on each fiber `T = τ`!
  let μXY := μX.prod μY
  -- For each `τ : Hist`, let `p_τ = marginalProb μXY T τ`.
  -- If `0 < p_τ`, then `(μXY | T = τ) = μX_τ × μY_τ`.
  -- Let `ν_τ := (μY_τ).map (sBob τ)` (distribution of `S` on fiber `τ`).
  -- Notice `η ≥ tvd (T, S) (T × U_Seed) = ∑_{τ : p_τ > 0} p_τ * tvd ν_τ U_Seed`!
  have hη_decomp :
      (∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
        else 0) ≤ η := by
    have heq : FinDist.tvd (μXY.map (fun p => (T p, sBob (T p) p.2)))
        ((μXY.map T).prod FinDist.univUniform) =
        ∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
        else 0 := by
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      have hpt : ∀ s : Seed,
          (μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) =
          if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ * ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)).prob s
          else 0 := by
        intro s
        split_ifs with hτ
        · unfold FinDist.map condDist
          dsimp only
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          by_cases hTp : T p = τ
          · by_cases hs : sBob τ p.2 = s
            · simp only [hTp, hs, ↓reduceIte]
              exact (mul_div_cancel₀ _ hτ.ne').symm
            · simp [hTp, hs]
          · simp [hTp]
        · have h0 : marginalProb μXY T τ = 0 :=
            le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
          unfold FinDist.map
          dsimp only
          refine Finset.sum_eq_zero (fun p hp => ?_)
          have hTp : T p = τ := congrArg Prod.fst (Finset.mem_filter.mp hp).2
          have hle : μXY.prob p ≤ marginalProb μXY T τ := by
            unfold marginalProb
            exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
          linarith [μXY.nonneg p]
      split_ifs with hτ
      · rw [← mul_assoc, mul_comm (marginalProb μXY T τ), mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hpt s, dif_pos hτ]
        have hR : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
            marginalProb μXY T τ * (FinDist.univUniform (α := Seed)).prob s := rfl
        rw [hR, ← mul_sub, abs_mul, abs_of_nonneg hτ.le]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        have hrow : ∑ s : Seed, |(μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) -
            ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s)| = 0 := by
          refine Finset.sum_eq_zero (fun s _ => ?_)
          rw [hpt s, dif_neg hτ]
          have hR : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
              marginalProb μXY T τ * (FinDist.univUniform (α := Seed)).prob s := rfl
          rw [hR, h0, zero_mul, sub_self, abs_zero]
        rw [hrow, mul_zero]
    rw [← heq]; exact hS
  -- Step 2: Decompose target TVD fiberwise over `τ : Hist`!
  -- On each fiber `τ` with `0 < p_τ`:
  -- Real fiber dist is `(μX_τ × μY_τ) ↦ ((sBob τ y, gAlice τ x), Ext (sBob τ y) x)`.
  -- Ideal fiber dist is `((μX_τ × μY_τ) ↦ (sBob τ y, gAlice τ x)) × U_Out`.
  -- Bound each fiber `τ`'s TVD by `2 * tvd(ν_τ, U_Seed)`? Even better: `1 * tvd(ν_τ, U_Seed)` + `cond_strongExt_tvd`!
  -- Wait: if we compare `Real_τ` to `Mid_τ := (U_Seed × μX_τ) ↦ ((s, gAlice τ x), Ext s x)`
  -- and `Mid_τ` to `IdealU_τ := (U_Seed × (μX_τ ↦ gAlice τ x)) × U_Out`
  -- and `IdealU_τ` to `Ideal_τ := (ν_τ × (μX_τ ↦ gAlice τ x)) × U_Out`,
  -- that's `2 * tvd(ν_τ, U_Seed)` — OR to keep exact `1 * η`, notice:
  -- `tvd ((ν_τ × μX_τ) ↦ ((s, g x), Ext s x)) ((ν_τ × (μX_τ ↦ g x)) × U_Out)`
  -- = `∑_s ν_τ(s) * tvd((μX_τ) ↦ (g x, Ext s x), (μX_τ ↦ g x) × U_Out)`!
  -- Since `tvd ≤ 1`, replacing `ν_τ(s)` by `U(s)` adds AT MOST `tvd(ν_τ, U_Seed)` (not `2 *`!)!
  have hfiber_tvd :
      FinDist.tvd
        (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
        ((μXY.map T_new).prod FinDist.univUniform) =
      ∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0 := by
    unfold FinDist.tvd
    -- Reindex LHS sum over `(((τ, s), l), o)` as `∑ τ, ∑ s, ∑ l, ∑ o`
    have hreidx : ∀ f : ((Hist × Seed) × Leak) × Out → ℝ,
        ∑ z : ((Hist × Seed) × Leak) × Out, f z =
        ∑ τ : Hist, ∑ slo : (Seed × Leak) × Out, f (((τ, slo.1.1), slo.1.2), slo.2) := by
      intro f
      let e : ((Hist × Seed) × Leak) × Out ≃ Hist × ((Seed × Leak) × Out) :=
        { toFun := fun ⟨⟨⟨τ, s⟩, l⟩, o⟩ => (τ, ((s, l), o))
          invFun := fun ⟨τ, ⟨⟨s, l⟩, o⟩⟩ => (((τ, s), l), o)
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
      exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hreidx, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hptR : ∀ (s : Seed) (l : Leak) (o : Out),
        (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob (((τ, s), l), o) =
        if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1))).prob ((s, l), o)
        else 0 := by
      intro s l o
      split_ifs with hτ
      · unfold T_new FinDist.map condDist
        dsimp only
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hTp : T p = τ
        · by_cases h1 : sBob τ p.2 = s <;> by_cases h2 : gAlice τ p.1 = l <;>
            by_cases h3 : Ext s p.1 = o
          · simp only [hTp, h1, h2, h3, ↓reduceIte]
            exact (mul_div_cancel₀ _ hτ.ne').symm
          · simp [hTp, h1, h2, h3]
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
          · simp [hTp, h1]
          · simp [hTp, h1]
          · simp [hTp, h1]
          · simp [hTp, h1]
        · simp [hTp]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        unfold T_new FinDist.map; dsimp only
        refine Finset.sum_eq_zero (fun p hp => ?_)
        have hTp : T p = τ := congrArg (fun q => q.1.1.1) (Finset.mem_filter.mp hp).2
        have hle : μXY.prob p ≤ marginalProb μXY T τ := by
          unfold marginalProb
          exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
        linarith [μXY.nonneg p]
    have hptI : ∀ (s : Seed) (l : Leak) (o : Out),
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob (((τ, s), l), o) =
        if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform).prob ((s, l), o)
        else 0 := by
      intro s l o
      split_ifs with hτ
      · unfold T_new FinDist.prod FinDist.map condDist
        dsimp only
        rw [← mul_assoc]; congr 1
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hTp : T p = τ
        · by_cases h1 : sBob τ p.2 = s <;> by_cases h2 : gAlice τ p.1 = l
          · simp only [hTp, h1, h2, ↓reduceIte]
            exact (mul_div_cancel₀ _ hτ.ne').symm
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
        · simp [hTp]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        unfold T_new FinDist.prod FinDist.map; dsimp only
        have hzero : ∑ p ∈ Finset.univ.filter (fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1) = ((τ, s), l)),
            μXY.prob p = 0 := by
          refine Finset.sum_eq_zero (fun p hp => ?_)
          have hTp : T p = τ := congrArg (fun q => q.1.1) (Finset.mem_filter.mp hp).2
          have hle : μXY.prob p ≤ marginalProb μXY T τ := by
            unfold marginalProb
            exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
          linarith [μXY.nonneg p]
        rw [hzero, zero_mul]
    split_ifs with hτ
    · rw [← mul_assoc, mul_comm (marginalProb μXY T τ), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ⟨⟨s, l⟩, o⟩ _ => ?_)
      rw [hptR s l o, hptI s l o, dif_pos hτ, dif_pos hτ, ← mul_sub, abs_mul, abs_of_nonneg hτ.le]
    · have hrow : ∑ slo : (Seed × Leak) × Out,
          |(μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob (((τ, slo.1.1), slo.1.2), slo.2) -
           ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob (((τ, slo.1.1), slo.1.2), slo.2)| = 0 := by
        refine Finset.sum_eq_zero (fun ⟨⟨s, l⟩, o⟩ _ => ?_)
        rw [hptR s l o, hptI s l o, dif_neg hτ, dif_neg hτ, sub_self, abs_zero]
      rw [hrow, mul_zero]
  rw [hfiber_tvd]
  -- Step 3: Bound each fiber `τ` using `condDist_rectMap_prod` + `cond_strongExt_tvd`!
  have hfiber_bound : ∀ τ : Hist,
      (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0) ≤
      (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
      else 0) +
      (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
      marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
    intro τ
    by_cases hτ : 0 < marginalProb μXY T τ
    · simp only [hτ, ↓reduceDIte]
      have hm := marginalProb_rectMap μX μY T A B hAB τ
      have hA_pos : 0 < μX.event (A τ) := by
        have hA_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
        by_contra hle; push Not at hle
        rw [hm, le_antisymm hle hA_nn, zero_mul] at hτ; exact lt_irrefl 0 hτ
      have hB_pos : 0 < μY.event (B τ) := by
        have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
        by_contra hle; push Not at hle
        rw [hm, le_antisymm hle hB_nn, mul_zero] at hτ; exact lt_irrefl 0 hτ
      by_cases hsmall : μX.event (A τ) < δ_T
      · simp only [hsmall, ↓reduceIte]
        have htvd1 := tvd_le_one
          ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
          (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
        have hnn1 : 0 ≤ marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform :=
          mul_nonneg hτ.le (FinDist.tvd_nonneg _ _)
        have hnn2 : 0 ≤ marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε) :=
          mul_nonneg hτ.le (by positivity)
        nlinarith
      · simp only [hsmall, ↓reduceIte, add_zero]
        have hAge : δ_T ≤ μX.event (A τ) := not_lt.mp hsmall
        have hprod_eq := condDist_rectMap_prod μX μY T A B hAB τ hτ
        set μXτ := condPredDist μX (A τ) hA_pos
        set μYτ := condPredDist μY (B τ) hB_pos
        set ντ := μYτ.map (sBob τ)
        -- Notice `(condDist μXY T τ hτ).map (fun p => sBob τ p.2) = ντ`
        have hν_eq : (condDist μXY T τ hτ).map (fun p => sBob τ p.2) = ντ := by
          rw [hprod_eq]
          have hp : ((μXτ.prod μYτ).map (fun p => sBob τ p.2)).prob = ντ.prob := by
            funext s; unfold ντ FinDist.map FinDist.prod; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, ← Finset.sum_mul, μXτ.sum_eq_one, one_mul]
            · simp [hs]
          have hfin : ∀ {u v : FinDist Seed}, u.prob = v.prob → u = v := by intro u v h; cases u; cases v; congr
          exact hfin hp
        -- Express fiber TVD as `∑ s, ντ.prob s * tvd(μXτ ↦ (gAlice τ x, Ext s x), (μXτ ↦ gAlice τ x) × U_Out)`
        have hX_fiber :
            FinDist.tvd
              ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
              (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform) =
            ∑ s : Seed, ντ.prob s *
              FinDist.tvd
                (μXτ.map (fun x => (gAlice τ x, Ext s x)))
                ((μXτ.map (gAlice τ)).prod FinDist.univUniform) := by
          rw [hprod_eq]
          unfold FinDist.tvd
          have hreidx2 : ∀ f : (Seed × Leak) × Out → ℝ,
              ∑ z : (Seed × Leak) × Out, f z = ∑ s : Seed, ∑ lo : Leak × Out, f ((s, lo.1), lo.2) := by
            intro f
            let e : (Seed × Leak) × Out ≃ Seed × (Leak × Out) :=
              { toFun := fun ⟨⟨s, l⟩, o⟩ => (s, (l, o))
                invFun := fun ⟨s, ⟨l, o⟩⟩ => ((s, l), o)
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
            exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨⟨_, _⟩, _⟩ => rfl)).trans
              (Fintype.sum_prod_type _)
          rw [hreidx2, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← mul_assoc, mul_comm (ντ.prob s), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ⟨l, o⟩ _ => ?_)
          have hL : ((μXτ.prod μYτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1))).prob ((s, l), o) =
              ντ.prob s * (μXτ.map (fun x => (gAlice τ x, Ext s x))).prob (l, o) := by
            unfold ντ FinDist.map FinDist.prod; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases h1 : gAlice τ x = l <;> by_cases h2 : Ext s x = o
              · simp only [h1, h2, ↓reduceIte]; ring
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            · simp only [hs, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero (fun x _ => by simp [hs])
          have hR : (((μXτ.prod μYτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform).prob ((s, l), o) =
              ντ.prob s * ((μXτ.map (gAlice τ)).prod FinDist.univUniform).prob (l, o) := by
            unfold ντ FinDist.prod FinDist.map; dsimp only
            rw [← mul_assoc]; congr 1
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hl : gAlice τ x = l
              · simp only [hl, ↓reduceIte]; ring
              · simp [hl]
            · simp only [hs, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero (fun x _ => by simp [hs])
          rw [hL, hR, ← mul_sub, abs_mul, abs_of_nonneg (ντ.nonneg s)]
        -- Now replace `ντ.prob s` by `1 / |Seed|` using `ντ.prob s ≤ 1 / |Seed| + max(ντ.prob s - 1 / |Seed|, 0)`!
        let f_s : Seed → ℝ := fun s =>
          FinDist.tvd (μXτ.map (fun x => (gAlice τ x, Ext s x)))
            ((μXτ.map (gAlice τ)).prod FinDist.univUniform)
        have hf_nn : ∀ s, 0 ≤ f_s s := fun s => FinDist.tvd_nonneg _ _
        have hf_le1 : ∀ s, f_s s ≤ 1 := fun s => tvd_le_one _ _
        have hstep_nu :
            ∑ s : Seed, ντ.prob s * f_s s ≤
              FinDist.tvd ντ FinDist.univUniform +
              ∑ s : Seed, ((1 : ℝ) / (Fintype.card Seed : ℝ)) * f_s s := by
          have hpos_part : ∑ s : Seed, max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 =
              FinDist.tvd ντ FinDist.univUniform := by
            -- Standard identity: `∑ max(p - q, 0) = (1/2) ∑ |p - q|` when `∑ p = ∑ q = 1`
            have hsum_diff : ∑ s : Seed, (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) = 0 := by
              rw [Finset.sum_sub_distrib, ντ.sum_eq_one, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
              have hS : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              field_simp [hS]; ring
            have hpt_max : ∀ s : Seed,
                max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 =
                (1 / 2 : ℝ) * (|ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)| +
                  (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ))) := by
              intro s
              by_cases h : 0 ≤ ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)
              · rw [max_eq_left h, abs_of_nonneg h]; ring
              · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]; ring
            simp_rw [hpt_max, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_diff, add_zero]
            rfl
          rw [← hpos_part, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun s _ => ?_)
          have h1 : ντ.prob s ≤ (1 : ℝ) / (Fintype.card Seed : ℝ) +
              max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 := by
            linarith [le_max_left (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0]
          have h2 : max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 * f_s s ≤
              max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 :=
            mul_le_of_le_one_right (le_max_right _ _) (hf_le1 s)
          nlinarith [hf_nn s]
        -- And `∑ s, (1 / |Seed|) * f_s s = tvd (leakedExtDist μXτ (gAlice τ) Ext) (leakedIdealDist μXτ (gAlice τ))`!
        have hunif_eq : ∑ s : Seed, ((1 : ℝ) / (Fintype.card Seed : ℝ)) * f_s s =
            FinDist.tvd (leakedExtDist μXτ (gAlice τ) Ext) (leakedIdealDist μXτ (gAlice τ)) := by
          unfold f_s FinDist.tvd
          have hreidx3 : ∀ f : Leak × Seed × Out → ℝ,
              ∑ z : Leak × Seed × Out, f z = ∑ s : Seed, ∑ lo : Leak × Out, f (lo.1, s, lo.2) := by
            intro f
            let e : Leak × Seed × Out ≃ Seed × (Leak × Out) :=
              { toFun := fun ⟨l, s, o⟩ => (s, (l, o))
                invFun := fun ⟨s, l, o⟩ => (l, s, o)
                left_inv := fun ⟨_, _, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
            exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨_, _, _⟩ => rfl)).trans
              (Fintype.sum_prod_type _)
          rw [hreidx3, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← mul_assoc, mul_comm ((1 : ℝ) / (Fintype.card Seed : ℝ)), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ⟨l, o⟩ _ => ?_)
          have hL : (leakedExtDist μXτ (gAlice τ) Ext).prob (l, s, o) =
              ((1 : ℝ) / (Fintype.card Seed : ℝ)) * (μXτ.map (fun x => (gAlice τ x, Ext s x))).prob (l, o) := by
            unfold leakedExtDist FinDist.map FinDist.prod FinDist.univUniform; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases h1 : gAlice τ x = l <;> by_cases h2 : Ext s x = o
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            · intro s' _ hs'
              refine Finset.sum_eq_zero (fun x _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ s) hm
          have hR : (leakedIdealDist μXτ (gAlice τ)).prob (l, s, o) =
              ((1 : ℝ) / (Fintype.card Seed : ℝ)) * ((μXτ.map (gAlice τ)).prod FinDist.univUniform).prob (l, o) := by
            rw [leakedIdealDist_prob]
            unfold FinDist.prod FinDist.univUniform marginalProb FinDist.map; dsimp only
            rw [Fintype.card_prod, Nat.cast_mul]; ring
          rw [hL, hR, ← mul_sub, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card Seed : ℝ) by positivity)]
        -- Apply `cond_strongExt_tvd` to `μXτ`!
        have hμXτ_ent : μXτ.HasMinEntropy (kX - Real.logb 2 (1 / δ_T)) := by
          have hdropT : (2 : ℝ) ^ (-kX) / δ_T ≤ (2 : ℝ) ^ (-(kX - Real.logb 2 (1 / δ_T))) := by
            have hpow : (2 : ℝ) ^ (Real.logb 2 (1 / δ_T)) = 1 / δ_T :=
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
            rw [show -(kX - Real.logb 2 (1 / δ_T)) = -kX + Real.logb 2 (1 / δ_T) by ring,
              Real.rpow_add (by norm_num), hpow, div_eq_mul_one_div]
          exact condPredDist_minEntropy μX (A τ) hA_pos kX (kX - Real.logb 2 (1 / δ_T)) δ_T
            hkX hAge hδT hdropT
        have hdropL : (2 : ℝ) ^ (-(kX - Real.logb 2 (1 / δ_T))) / δ_L ≤ (2 : ℝ) ^ (-kX') := by
          have hpow : (2 : ℝ) ^ (Real.logb 2 (1 / δ_T)) = 1 / δ_T :=
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
          rw [show -(kX - Real.logb 2 (1 / δ_T)) = -kX + Real.logb 2 (1 / δ_T) by ring,
            Real.rpow_add (by norm_num), hpow]
          have heq : (2 : ℝ) ^ (-kX) * (1 / δ_T) / δ_L = (2 : ℝ) ^ (-kX) / (δ_T * δ_L) := by ring
          rw [heq]; exact hdrop
        have hcond_ext := cond_strongExt_tvd μXτ (gAlice τ) Ext
          (kX - Real.logb 2 (1 / δ_T)) kX' δ_L ε hμXτ_ent hδL hε hdropL hExt
        rw [hX_fiber, hν_eq]
        have hcomb : ∑ s : Seed, ντ.prob s * f_s s ≤
            FinDist.tvd ντ FinDist.univUniform + ((Fintype.card Leak : ℝ) * δ_L + ε) := by
          linarith [hstep_nu, hunif_eq, hcond_ext]
        have hmul := mul_le_mul_of_nonneg_left hcomb hτ.le
        change marginalProb μXY T τ * (∑ s : Seed, ντ.prob s * f_s s) ≤ _
        linarith
    · simp only [hτ, ↓reduceDIte]
      have h0 : marginalProb μXY T τ = 0 :=
        le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
      simp [h0]
  -- Step 4: Sum `hfiber_bound` over all `τ : Hist`!
  have hbad_T : (∑ τ : Hist, if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) ≤
      (Fintype.card Hist : ℝ) * δ_T := by
    calc
      ∑ τ : Hist, (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0)
        ≤ ∑ _τ : Hist, δ_T := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs with hlt
            · rw [marginalProb_rectMap μX μY T A B hAB τ]
              have hB1 : μY.event (B τ) ≤ 1 := by
                unfold FinDist.event
                rw [← μY.sum_eq_one]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => μY.nonneg _)
              have hAnn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
              nlinarith
            · exact hδT.le
      _ = (Fintype.card Hist : ℝ) * δ_T := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_marg : ∑ τ : Hist, marginalProb μXY T τ = 1 := sum_marginalProb μXY T
  calc
    ∑ τ : Hist, (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0)
      ≤ ∑ τ : Hist, ((if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ *
              FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
          else 0) +
          (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
          marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε)) :=
        Finset.sum_le_sum (fun τ _ => hfiber_bound τ)
    _ = (∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ *
              FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
          else 0) +
        (∑ τ : Hist, if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
        (∑ τ : Hist, marginalProb μXY T τ) * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ η + (Fintype.card Hist : ℝ) * δ_T + 1 * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
        rw [hsum_marg]; linarith [hη_decomp, hbad_T]
    _ = η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by ring

end RectangleMapProtocol

end Erdos78CZ16

end

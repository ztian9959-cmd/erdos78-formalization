module

public import Mod3e_Depth3Numeric

@[expose] public section


/-!
# Module 2l: GUV Block-Source Conversion & Strong Seeded Extractor Composition

Proves the clean, log-free probability core of GUV §5 (turning a lossless condenser into a
short-seed, long-output strong seeded extractor) with ZERO `sorry`:
1. `marginal_minEntropy_of_prod`: if `μ` on `W₁ × W₂` satisfies `∀ w, μ.prob w ≤ M_inv`, then
   the first marginal `μ.map Prod.fst` satisfies `∀ w₁, (μ.map Prod.fst).prob w₁ ≤ |W₂| * M_inv`.
2. `cond_prob_le_of_prod`: if `∀ w, μ.prob w ≤ M_inv` and `marginalProb μ Prod.fst w₁ ≥ θ > 0`,
   then `∀ w₂, (condDist μ Prod.fst w₁).prob w₂ ≤ M_inv / θ` (log-free chain rule for splits).
3. `tvd_joint_cond_le`: if `μ` on `A × B` has a good set `Good ⊆ A` with `μ.event (·.1 ∉ Good) ≤ δ`,
   and for every `a ∈ Good` with `0 < marginalProb μ Prod.fst a`,
   `tvd ((condDist μ Prod.fst a).map (f a)) ν ≤ ε`, then
   `tvd (μ.map (fun p => (p.1, f p.1 p.2))) ((μ.map Prod.fst).prod ν) ≤ δ + ε`.
4. `block_source_strongExt_comp`: **2-Block Strong Seeded Extractor Composition** —
   given a 2-block source `μ` on `W₁ × W₂`, a strong `(k₂, ε₂)`-extractor `Ext₂ : S₀ → W₂ → S₁`,
   and a strong `(k₁, ε₁)`-extractor `Ext₁ : S₁ → W₁ → Z`, the composed map
   `s₀, (w₁, w₂) ↦ (s₀, Ext₂ s₀ w₂, Ext₁ (Ext₂ s₀ w₂) w₁)` is within TVD `δ + ε₂ + ε₁`
   of `univUniform` on `S₀ × S₁ × Z`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ProductSplitChainRule

variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]

/-- Marginal min-entropy bound (log-free): if `∀ w, μ.prob w ≤ M_inv`, then
`∀ w₁, (μ.map Prod.fst).prob w₁ ≤ |W₂| * M_inv`. -/
lemma marginal_minEntropy_of_prod (μ : FinDist (W₁ × W₂)) (M_inv : ℝ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) (w₁ : W₁) :
    (μ.map Prod.fst).prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv := by
  unfold FinDist.map
  dsimp only
  have hfilt : Finset.univ.filter (fun w : W₁ × W₂ => w.1 = w₁) =
      Finset.univ.image (fun w₂ : W₂ => (w₁, w₂)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨b, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  calc
    ∑ w₂ : W₂, μ.prob (w₁, w₂) ≤ ∑ _w₂ : W₂, M_inv := Finset.sum_le_sum (fun w₂ _ => hμ (w₁, w₂))
    _ = (Fintype.card W₂ : ℝ) * M_inv := by simp

/-- Conditional min-entropy bound on `W₂` given `W₁ = w₁` (log-free):
if `∀ w, μ.prob w ≤ M_inv` and `0 < θ ≤ marginalProb μ Prod.fst w₁`, then every point in
`condDist μ Prod.fst w₁` (pushed to `W₂`) has probability at most `M_inv / θ`. -/
lemma cond_prob_le_of_prod (μ : FinDist (W₁ × W₂)) (M_inv θ : ℝ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) (hθ_pos : 0 < θ)
    (w₁ : W₁) (hw₁ : θ ≤ marginalProb μ Prod.fst w₁) :
    ∀ w₂ : W₂, ((condDist μ Prod.fst w₁ (lt_of_lt_of_le hθ_pos hw₁)).map Prod.snd).prob w₂ ≤
      M_inv / θ := by
  intro w₂
  have hpos : 0 < marginalProb μ Prod.fst w₁ := lt_of_lt_of_le hθ_pos hw₁
  unfold FinDist.map condDist
  dsimp only
  rw [Finset.sum_filter]
  have hsingle : (∑ x : W₁ × W₂, if x.2 = w₂ then
      (if x.1 = w₁ then μ.prob x / marginalProb μ Prod.fst w₁ else 0) else 0) =
      μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁ := by
    rw [Finset.sum_eq_single (w₁, w₂)]
    · simp
    · intro ⟨a, b⟩ _ hne
      by_cases hb : b = w₂
      · subst hb
        have ha : a ≠ w₁ := fun h => hne (by rw [h])
        simp [ha]
      · simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsingle]
  have hM_nn : 0 ≤ M_inv := le_trans (μ.nonneg (w₁, w₂)) (hμ (w₁, w₂))
  calc
    μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁
      ≤ M_inv / marginalProb μ Prod.fst w₁ := div_le_div_of_nonneg_right (hμ (w₁, w₂)) hpos.le
    _ ≤ M_inv / θ := div_le_div_of_nonneg_left hM_nn hθ_pos hw₁

omit [DecidableEq W₂] in
/-- Small-marginal event bound: the total probability of `w₁` with `marginalProb μ Prod.fst w₁ < θ`
is strictly less than `|W₁| * θ` (in fact `≤ |W₁| * θ`). -/
lemma small_marginal_event_le (μ : FinDist (W₁ × W₂)) (θ : ℝ) (hθ : 0 ≤ θ) :
    μ.event (fun w => marginalProb μ Prod.fst w.1 < θ) ≤ (Fintype.card W₁ : ℝ) * θ := by
  unfold FinDist.event
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc
    ∑ w₁ : W₁, ∑ w₂ : W₂, (if marginalProb μ Prod.fst w₁ < θ then μ.prob (w₁, w₂) else 0)
      = ∑ w₁ : W₁, if marginalProb μ Prod.fst w₁ < θ then marginalProb μ Prod.fst w₁ else 0 := by
          refine Finset.sum_congr rfl (fun w₁ _ => ?_)
          by_cases h : marginalProb μ Prod.fst w₁ < θ
          · simp only [h, ↓reduceIte]
            unfold marginalProb
            rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
            · simp
            · intro a _ ha; simp [ha]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [h]
    _ ≤ ∑ _w₁ : W₁, θ := by
          refine Finset.sum_le_sum (fun w₁ _ => ?_)
          by_cases h : marginalProb μ Prod.fst w₁ < θ
          · simp [h, h.le]
          · simp [h, hθ]
    _ = (Fintype.card W₁ : ℝ) * θ := by simp

end ProductSplitChainRule

section JointConditionalTVD

/-- **Joint-from-Conditional TVD Lemma**:
Given `μ` on `A × B`, a map `f : A → B → C`, a target `ν` on `C`, and a good predicate `Good : A → Prop`:
if `μ.event (fun p => ¬ Good p.1) ≤ δ`, and for every `a` with `Good a` and `0 < marginalProb μ Prod.fst a`,
`tvd ((condDist μ Prod.fst a _).map (fun p => f a p.2)) ν ≤ ε`, then
`tvd (μ.map (fun p => (p.1, f p.1 p.2))) ((μ.map Prod.fst).prod ν) ≤ δ + ε`. -/
theorem tvd_joint_cond_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : FinDist (A × B)) (f : A → B → C) (ν : FinDist C)
    (Good : A → Prop) [DecidablePred Good] (δ ε : ℝ)
    (hε : 0 ≤ ε)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hgood : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν ≤ ε) :
    FinDist.tvd (μ.map (fun p => (p.1, f p.1 p.2))) ((μ.map Prod.fst).prod ν) ≤ δ + ε := by
  let ρ := μ.map (fun p => (p.1, f p.1 p.2))
  let π := (μ.map Prod.fst).prod ν
  have hmarg_eq : ∀ a : A, (μ.map Prod.fst).prob a = marginalProb μ Prod.fst a := fun _ => rfl
  -- Expand TVD as `∑ a : A, (1/2) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)|`
  have htvd_split : FinDist.tvd ρ π =
      ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Finset.mul_sum]
  rw [htvd_split]
  -- Bound each fiber `a : A`
  have hfiber : ∀ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| ≤
      marginalProb μ Prod.fst a * (if Good a then ε else 1) := by
    intro a
    by_cases ha : 0 < marginalProb μ Prod.fst a
    · -- Factor out `marginalProb μ Prod.fst a`
      have hρ_eq : ∀ c : C, ρ.prob (a, c) =
          marginalProb μ Prod.fst a * ((condDist μ Prod.fst a ha).map (fun p => f a p.2)).prob c := by
        intro c
        unfold ρ FinDist.map condDist
        dsimp only
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ⟨a', b'⟩ _ => ?_)
        by_cases h1 : a' = a
        · subst h1
          by_cases h2 : f a' b' = c
          · simp [h2, mul_div_cancel₀ _ ha.ne']
          · simp [h2]
        · have hne : (a', f a' b') ≠ (a, c) := fun h => h1 (congrArg Prod.fst h)
          simp [h1, hne]
      have hπ_eq : ∀ c : C, π.prob (a, c) = marginalProb μ Prod.fst a * ν.prob c := by
        intro c; unfold π FinDist.prod; rfl
      have hterm : (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| =
          marginalProb μ Prod.fst a *
            FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν := by
        unfold FinDist.tvd
        simp_rw [hρ_eq, hπ_eq, ← mul_sub, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
        ring
      rw [hterm]
      apply mul_le_mul_of_nonneg_left _ ha.le
      by_cases hG : Good a
      · simp only [hG, ↓reduceIte]
        exact hgood a hG ha
      · simp only [hG, ↓reduceIte]
        exact tvd_le_one _ _
    · -- `marginalProb μ Prod.fst a = 0`, so both `ρ.prob (a, c)` and `π.prob (a, c)` are 0
      have hm0 : marginalProb μ Prod.fst a = 0 := by
        have hnn : 0 ≤ marginalProb μ Prod.fst a :=
          Finset.sum_nonneg (fun x _ => μ.nonneg x)
        linarith
      have hρ0 : ∀ c : C, ρ.prob (a, c) = 0 := by
        intro c
        unfold ρ FinDist.map
        dsimp only
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxa : x.1 = a := congrArg Prod.fst (Finset.mem_filter.mp hx).2
        have hle : μ.prob x ≤ marginalProb μ Prod.fst a := by
          unfold marginalProb
          exact Finset.single_le_sum (fun y _ => μ.nonneg y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxa⟩)
        linarith [μ.nonneg x]
      have hπ0 : ∀ c : C, π.prob (a, c) = 0 := by
        intro c; unfold π FinDist.prod; dsimp only; rw [hmarg_eq, hm0, zero_mul]
      simp [hρ0, hπ0, hm0]
  -- Sum over `a : A`
  have hsum_good : ∑ a : A, marginalProb μ Prod.fst a = 1 := by
    have := (μ.map Prod.fst).sum_eq_one
    exact this
  have hsum_bad : ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) =
      μ.event (fun p => ¬ Good p.1) := by
    unfold FinDist.event
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hG : Good a
    · simp [hG]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      unfold marginalProb
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)|
      ≤ ∑ a : A, marginalProb μ Prod.fst a * (if Good a then ε else 1) :=
        Finset.sum_le_sum (fun a _ => hfiber a)
    _ ≤ ∑ a : A, (marginalProb μ Prod.fst a * ε +
          (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a)) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hnn : 0 ≤ marginalProb μ Prod.fst a := Finset.sum_nonneg (fun x _ => μ.nonneg x)
        by_cases hG : Good a
        · simp [hG]
        · simp only [hG, ↓reduceIte, mul_one]
          nlinarith
    _ = (∑ a : A, marginalProb μ Prod.fst a) * ε +
        ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = 1 * ε + μ.event (fun p => ¬ Good p.1) := by rw [hsum_good, hsum_bad]
    _ ≤ δ + ε := by linarith

end JointConditionalTVD

section BlockSourceComposition

lemma finDist_map_comp {X Y Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z']
    [DecidableEq Y] [DecidableEq Z'] (ρ : FinDist X) (g₁ : X → Y) (g₂ : Y → Z') :
    (ρ.map g₁).map g₂ = ρ.map (g₂ ∘ g₁) := by
  have hp : ((ρ.map g₁).map g₂).prob = (ρ.map (g₂ ∘ g₁)).prob := by
    funext z'
    unfold FinDist.map
    dsimp only
    simp_rw [Finset.sum_filter]
    have hite : ∀ y : Y, (if g₂ y = z' then ∑ x : X, if g₁ x = y then ρ.prob x else 0 else 0) =
        ∑ x : X, if g₁ x = y ∧ g₂ y = z' then ρ.prob x else 0 := by
      intro y; by_cases hy : g₂ y = z' <;> simp [hy]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (g₁ x)]
    · simp [Function.comp]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {a b : FinDist Z'}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hp

/-- **2-Block Strong Seeded Extractor Composition (GUV §5 Core)**:
Given a 2-block distribution `μ` on `W₁ × W₂`, a short seed `S₀`, an intermediate seed `S₁`,
and output `Z`:
- `Ext₂ : S₀ → W₂ → S₁` is `ε₂`-strong on `W₂ | (W₁ = w₁)` for all `w₁` in a `(1 - δ)`-good set `Good`;
- `Ext₁ : S₁ → W₁ → Z` is `ε₁`-strong on the marginal `W₁` (`μ.map Prod.fst`).
Then the composed extractor `(s₀, (w₁, w₂)) ↦ (s₀, Ext₂ s₀ w₂, Ext₁ (Ext₂ s₀ w₂) w₁)`
is within TVD **`δ + ε₂ + ε₁`** of `univUniform` on `S₀ × S₁ × Z`! -/
theorem block_source_strongExt_comp
    {W₁ W₂ S₀ S₁ Z : Type*}
    [Fintype W₁] [Fintype W₂] [Fintype S₀] [Fintype S₁] [Fintype Z]
    [Nonempty S₀] [Nonempty S₁] [Nonempty Z]
    [DecidableEq W₁] [DecidableEq W₂] [DecidableEq S₀] [DecidableEq S₁] [DecidableEq Z]
    (μ : FinDist (W₁ × W₂))
    (Ext₂ : S₀ → W₂ → S₁) (Ext₁ : S₁ → W₁ → Z)
    (Good : W₁ → Prop) [DecidablePred Good] (δ ε₁ ε₂ : ℝ)
    (hε₂ : 0 ≤ ε₂)
    (hbad : μ.event (fun w => ¬ Good w.1) ≤ δ)
    (hExt₂ : ∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ Prod.fst w₁),
      FinDist.tvd (strongExtDist ((condDist μ Prod.fst w₁ hw₁).map Prod.snd) Ext₂)
        FinDist.univUniform ≤ ε₂)
    (hExt₁ : FinDist.tvd (strongExtDist (μ.map Prod.fst) Ext₁) FinDist.univUniform ≤ ε₁) :
    let compExt : S₀ → W₁ × W₂ → S₁ × Z :=
      fun s₀ w => let s₁ := Ext₂ s₀ w.2; (s₁, Ext₁ s₁ w.1)
    FinDist.tvd (strongExtDist μ compExt) FinDist.univUniform ≤ δ + ε₂ + ε₁ := by
  intro compExt
  -- Step 1: apply `tvd_joint_cond_le` to `μ_sw := (U_{S₀} × μ)` reorganized as `W₁ × (S₀ × W₂)`
  let eSW : S₀ × (W₁ × W₂) ≃ W₁ × (S₀ × W₂) :=
    { toFun := fun ⟨s₀, w₁, w₂⟩ => (w₁, s₀, w₂)
      invFun := fun ⟨w₁, s₀, w₂⟩ => (s₀, w₁, w₂)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let μ' : FinDist (W₁ × (S₀ × W₂)) := ((FinDist.univUniform (α := S₀)).prod μ).map eSW
  -- Marginal of `μ'` on `W₁` equals `μ.map Prod.fst`
  have hμ'_marg : ∀ w₁ : W₁, marginalProb μ' Prod.fst w₁ = marginalProb μ Prod.fst w₁ := by
    intro w₁
    unfold marginalProb μ' FinDist.map FinDist.prod FinDist.univUniform
    dsimp only [eSW, Equiv.coe_fn_mk]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS : ∑ x ∈ Finset.univ.filter (fun x : W₁ × W₂ => x.1 = w₁), μ.prob x =
        ∑ w₂ : W₂, μ.prob (w₁, w₂) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
      · simp
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hRHS, Finset.sum_eq_single w₁]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have hpt : ∀ (s₀ : S₀) (w₂ : W₂),
          (∑ x ∈ Finset.univ.filter (fun x : S₀ × W₁ × W₂ => (x.2.1, x.1, x.2.2) = (w₁, s₀, w₂)),
            (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob x.2) =
          (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob (w₁, w₂) := by
        intro s₀ w₂
        rw [Finset.sum_filter, Finset.sum_eq_single (s₀, w₁, w₂)]
        · simp
        · intro ⟨s', a', b'⟩ _ hne
          have : (a', s', b') ≠ (w₁, s₀, w₂) := by
            intro h; apply hne
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            dsimp only at h1 h2 h3; rw [h1, h2, h3]
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS0]
    · intro a _ ha
      refine Finset.sum_eq_zero (fun _ _ => by simp [ha])
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμ'_bad : μ'.event (fun p => ¬ Good p.1) ≤ δ := by
    have heq : μ'.event (fun p => ¬ Good p.1) = μ.event (fun w => ¬ Good w.1) := by
      unfold FinDist.event
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun w₁ _ => ?_)
      by_cases hG : Good w₁
      · simp [hG]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hL : ∑ p : S₀ × W₂, μ'.prob (w₁, p) = marginalProb μ' Prod.fst w₁ := by
          unfold marginalProb
          symm
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
          · simp
          · intro a _ ha; simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hR : ∑ w₂ : W₂, μ.prob (w₁, w₂) = marginalProb μ Prod.fst w₁ := by
          unfold marginalProb
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
          · simp
          · intro a _ ha; simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, hμ'_marg w₁]
    rw [heq]; exact hbad
  -- Conditional distribution of `μ'` given `w₁` mapped by `(s₀, w₂) ↦ (s₀, Ext₂ s₀ w₂)` equals `strongExtDist`
  have hμ'_good : ∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ' Prod.fst w₁),
      FinDist.tvd ((condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)))
        FinDist.univUniform ≤ ε₂ := by
    intro w₁ hG hw₁
    have hw₁' : 0 < marginalProb μ Prod.fst w₁ := by rwa [← hμ'_marg w₁]
    have hdist_eq : (condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)) =
        strongExtDist ((condDist μ Prod.fst w₁ hw₁').map Prod.snd) Ext₂ := by
      have hprob : ((condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))).prob =
          (strongExtDist ((condDist μ Prod.fst w₁ hw₁').map Prod.snd) Ext₂).prob := by
        funext ⟨s₀, s₁⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform condDist
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Finset.sum_eq_single s₀]
            · simp only [hμ'_marg w₁]
              refine Finset.sum_congr rfl (fun w₂ _ => ?_)
              by_cases hExt : Ext₂ s₀ w₂ = s₁
              · simp only [hExt, ↓reduceIte]
                have hμ'_pt : μ'.prob (w₁, s₀, w₂) =
                    (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob (w₁, w₂) := by
                  unfold μ' FinDist.map FinDist.prod FinDist.univUniform
                  dsimp only [eSW, Equiv.coe_fn_mk]
                  rw [Finset.sum_filter, Finset.sum_eq_single (s₀, w₁, w₂)]
                  · simp
                  · intro ⟨s', a', b'⟩ _ hne
                    have : (a', s', b') ≠ (w₁, s₀, w₂) := by
                      intro h; apply hne
                      have h1 := congrArg Prod.fst h
                      have h2 := congrArg (fun p => p.2.1) h
                      have h3 := congrArg (fun p => p.2.2) h
                      dsimp only at h1 h2 h3; rw [h1, h2, h3]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hR_pt : (∑ x ∈ Finset.univ.filter (fun x : W₁ × W₂ => x.2 = w₂),
                    if x.1 = w₁ then μ.prob x / marginalProb μ Prod.fst w₁ else 0) =
                    μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁ := by
                  rw [Finset.sum_filter, Finset.sum_eq_single (w₁, w₂)]
                  · simp
                  · intro ⟨a', b'⟩ _ hne
                    by_cases hb : b' = w₂
                    · subst hb; have ha : a' ≠ w₁ := fun h => hne (by rw [h]); simp [ha]
                    · simp [hb]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hμ'_pt, hR_pt]
                simp only [and_self, ↓reduceIte]
                ring
              · simp [hExt]
            · intro s' _ hs'
              refine Finset.sum_eq_zero (fun w₂ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s' _ hs'
            refine Finset.sum_eq_zero (fun w₂ _ => by simp [hs'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha
          refine Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hfin : ∀ {a b : FinDist (S₀ × S₁)}, a.prob = b.prob → a = b := by
        intro a b hab; cases a; cases b; congr
      exact hfin hprob
    rw [hdist_eq]
    exact hExt₂ w₁ hG hw₁'
  -- Apply `tvd_joint_cond_le` to get `step1`: `(W₁, (S₀, Ext₂ S₀ W₂)) ≈_{δ + ε₂} W₁ × U_{S₀ × S₁}`
  have hstep1 := tvd_joint_cond_le μ' (fun _ p => (p.1, Ext₂ p.1 p.2))
    (FinDist.univUniform (α := S₀ × S₁)) Good δ ε₂ hε₂ hμ'_bad hμ'_good
  -- Push both sides through `post : W₁ × (S₀ × S₁) → S₀ × (S₁ × Z)` via DPI
  let post : W₁ × (S₀ × S₁) → S₀ × (S₁ × Z) := fun ⟨w₁, s₀, s₁⟩ => (s₀, s₁, Ext₁ s₁ w₁)
  have hLHS_eq : (μ'.map (fun p => (p.1, p.2.1, Ext₂ p.2.1 p.2.2))).map post =
      strongExtDist μ compExt := by
    unfold μ' strongExtDist compExt
    rw [finDist_map_comp, finDist_map_comp]
    rfl
  have h1 : FinDist.tvd (strongExtDist μ compExt) (((μ'.map Prod.fst).prod FinDist.univUniform).map post) ≤ δ + ε₂ := by
    rw [← hLHS_eq]
    exact FinDist.tvd_map_le _ _ post |>.trans hstep1
  -- Step 2: `((μ'.map Prod.fst).prod U_{S₀ × S₁}).map post` equals `(U_{S₀}).prod (strongExtDist (μ.map Prod.fst) Ext₁)`!
  have hmid_eq : ((μ'.map Prod.fst).prod (FinDist.univUniform (α := S₀ × S₁))).map post =
      (FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁) := by
    have hmarg_dist : μ'.map Prod.fst = μ.map Prod.fst := by
      have hp : (μ'.map Prod.fst).prob = (μ.map Prod.fst).prob := funext hμ'_marg
      have hfin : ∀ {a b : FinDist W₁}, a.prob = b.prob → a = b := by
        intro a b hab; cases a; cases b; congr
      exact hfin hp
    rw [hmarg_dist]
    have hprob : (((μ.map Prod.fst).prod (FinDist.univUniform (α := S₀ × S₁))).map post).prob =
        ((FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁)).prob := by
      funext ⟨s₀, s₁, z⟩
      unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
      dsimp only [post]
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum, Finset.sum_eq_single s₁]
      · simp only [Prod.mk.injEq, true_and]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single s₀]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single s₁]
          · simp only [true_and, Fintype.card_prod, Nat.cast_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w₁ _ => ?_)
            by_cases hz : Ext₁ s₁ w₁ = z
            · simp only [hz, ↓reduceIte]
              have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have hS1 : (Fintype.card S₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              field_simp [hS0, hS1]
            · simp [hz]
          · intro s1' _ hs1'
            refine Finset.sum_eq_zero (fun w₁ _ => by simp [hs1'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro s0' _ hs0'
          refine Finset.sum_eq_zero (fun w₁ _ => Finset.sum_eq_zero (fun s1' _ => by simp [hs0']))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s1' _ hs1'
        rw [Finset.sum_eq_zero (fun w₁ _ => by simp [hs1']), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {a b : FinDist (S₀ × S₁ × Z)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have huniv_prod : (FinDist.univUniform (α := S₀)).prod (FinDist.univUniform (α := S₁ × Z)) =
      FinDist.univUniform := by
    have hp : ((FinDist.univUniform (α := S₀)).prod (FinDist.univUniform (α := S₁ × Z))).prob =
        (FinDist.univUniform (α := S₀ × S₁ × Z)).prob := by
      funext ⟨s₀, s₁, z⟩
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      have hcard : (Fintype.card (S₀ × S₁ × Z) : ℝ) =
          (Fintype.card S₀ : ℝ) * (Fintype.card (S₁ × Z) : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul]
      rw [hcard]
      have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hS1Z : (Fintype.card (S₁ × Z) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS0, hS1Z]
    have hfin : ∀ {a b : FinDist (S₀ × S₁ × Z)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hp
  have h2 : FinDist.tvd (((μ'.map Prod.fst).prod FinDist.univUniform).map post) FinDist.univUniform ≤ ε₁ := by
    rw [hmid_eq, ← huniv_prod]
    calc
      FinDist.tvd ((FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁))
          ((FinDist.univUniform (α := S₀)).prod FinDist.univUniform)
        ≤ FinDist.tvd (FinDist.univUniform (α := S₀)) FinDist.univUniform +
          FinDist.tvd (strongExtDist (μ.map Prod.fst) Ext₁) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ 0 + ε₁ := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := S₀)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [hExt₁, h0]
      _ = ε₁ := zero_add _
  exact (FinDist.tvd_triangle _ _ _).trans (add_le_add h1 h2)

end BlockSourceComposition

end Erdos78CZ16

end

module

public import Mod2w2_TrevisanNW

@[expose] public section


/-!
# Module 2x1: Interactive Extraction Steps for CGL16 Flip-Flop

Proves the three interactive rectangle-protocol extraction primitives needed for the
complete `a`-round `t`-non-malleable security proof of CGL16 Flip-Flop (`Mod2x2_CGL_Security.lean`):
1. `tvd_append_alice_to_bob_uniform`: mirror of `Mod2v.tvd_append_bob_to_alice_uniform` (0 TVD cost).
2. `interactive_alice_ext_step_corr_bob`: Alice extraction with correlated Bob side-leak `lBob`,
   using the `min/max` inequality so `η` has coefficient **1** (zero blowup across `a` rounds!)
   and only `(|AliceLeak| * δ_L + ε)` is multiplied by `|BobLeak|`.
3. `interactive_q_ext_step`: Bob `ExtQ(rAlice, qBob)` extraction from a state `qBob` that is
   `ηQ`-close to uniform given `T₀`, conditioned on Bob-side refinement `(lBob1, lBob2)`,
   using the `Bad_q(τ)` probability bound `≤ 2 * ηQ`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-- Appending any Alice-side message `gAlice (T p) p.1` to a rectangle map `T` preserves
Bob-side uniformity with ZERO extra TVD cost (mirror of `Mod2v.tvd_append_bob_to_alice_uniform`). -/
theorem tvd_append_alice_to_bob_uniform
    {α β Hist Out Extra : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Out] [Fintype Extra]
    [Nonempty Out]
    [DecidableEq α] [DecidableEq β] [DecidableEq Hist] [DecidableEq Out] [DecidableEq Extra]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (qBob : Hist → β → Out) (gAlice : Hist → α → Extra) (η : ℝ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    FinDist.tvd
      ((μX.prod μY).map (fun p => ((T p, gAlice (T p) p.1), qBob (T p) p.2)))
      (((μX.prod μY).map (fun p => (T p, gAlice (T p) p.1))).prod FinDist.univUniform) ≤ η := by
  let T' : β × α → Hist := fun p => T p.swap
  have hT' : IsRectMap T' := isRectMap_swap hT
  have hQ' : FinDist.tvd ((μY.prod μX).map (fun p => (T' p, qBob (T' p) p.1)))
      (((μY.prod μX).map T').prod FinDist.univUniform) ≤ η := by
    rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp]
    exact hQ
  have hres := tvd_append_bob_to_alice_uniform μY μX T' hT' qBob gAlice η hQ'
  dsimp only at hres
  rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp] at hres
  exact hres

/-- For any two distributions `μ, ν`, `tvd μ ν = ∑ a, max 0 (μ.prob a - ν.prob a)`. -/
lemma tvd_eq_sum_max_zero_sub {α : Type*} [Fintype α] (μ ν : FinDist α) :
    FinDist.tvd μ ν = ∑ a : α, max 0 (μ.prob a - ν.prob a) := by
  have hsum0 : ∑ a : α, (μ.prob a - ν.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  have hpt : ∀ a : α, 2 * max 0 (μ.prob a - ν.prob a) = |μ.prob a - ν.prob a| + (μ.prob a - ν.prob a) := by
    intro a
    by_cases h : 0 ≤ μ.prob a - ν.prob a
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · push Not at h; rw [max_eq_left h.le, abs_of_neg h]; ring
  have h2 : 2 * ∑ a : α, max 0 (μ.prob a - ν.prob a) = ∑ a : α, |μ.prob a - ν.prob a| := by
    rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, hsum0, add_zero]
  unfold FinDist.tvd
  linarith

/-- Core `min/max` additive-`η` inequality:
For non-negative `a : ι → ℝ` with `∑ l, a l = A`, `u ≥ 0`, and `f : ι → ℝ` in `[0, 1]`:
`∑ l, a l * f l ≤ u * (∑ l, f l) + max 0 (A - u)`. -/
lemma sum_mul_le_uniform_add_max_pos {ι : Type*} [Fintype ι]
    (a f : ι → ℝ) (u : ℝ)
    (ha : ∀ l, 0 ≤ a l) (hu : 0 ≤ u) (hf0 : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l ≤ 1) :
    ∑ l : ι, a l * f l ≤ u * (∑ l : ι, f l) + max 0 ((∑ l : ι, a l) - u) := by
  classical
  have hsplit : ∀ l : ι, a l * f l ≤ u * f l + max 0 (a l - u) := by
    intro l
    by_cases h : a l ≤ u
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero]
      exact mul_le_mul_of_nonneg_right h (hf0 l)
    · push Not at h
      rw [max_eq_right (sub_nonneg.mpr h.le)]
      have h1 : (a l - u) * f l ≤ (a l - u) * 1 :=
        mul_le_mul_of_nonneg_left (hf1 l) (sub_nonneg.mpr h.le)
      linarith
  have hsum1 : ∑ l : ι, a l * f l ≤ u * (∑ l : ι, f l) + ∑ l : ι, max 0 (a l - u) := by
    calc ∑ l : ι, a l * f l
        ≤ ∑ l : ι, (u * f l + max 0 (a l - u)) := Finset.sum_le_sum (fun l _ => hsplit l)
      _ = u * (∑ l : ι, f l) + ∑ l : ι, max 0 (a l - u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_sum : ∑ l : ι, max 0 (a l - u) ≤ max 0 ((∑ l : ι, a l) - u) := by
    let I := Finset.univ.filter (fun l : ι => u < a l)
    have hI : ∑ l : ι, max 0 (a l - u) = ∑ l ∈ I, (a l - u) := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl (fun l hl => ?_)
        have hlt : u < a l := (Finset.mem_filter.mp hl).2
        exact max_eq_right (sub_nonneg.mpr hlt.le)
      · intro l _ hl
        have hle : a l ≤ u := by
          by_contra hlt; push Not at hlt
          exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
        exact max_eq_left (sub_nonpos.mpr hle)
    rw [hI]
    by_cases hne : I.Nonempty
    · have hcard : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hne.card_pos
      have hsub : ∑ l ∈ I, a l ≤ ∑ l : ι, a l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun l _ _ => ha l)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hu_le : u ≤ (I.card : ℝ) * u := by nlinarith
      exact (by linarith : ∑ l ∈ I, a l - (I.card : ℝ) * u ≤ (∑ l : ι, a l) - u).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact le_max_left _ _
  linarith

/-- **Interactive Alice Extraction with Correlated Bob Side-Leak `lBob`**:
When `sBob` is `η`-close to uniform given `T`, and Bob ALSO leaks `lBob` (arbitrarily correlated
with `sBob`), and Alice leaks `gAlice (T p) (lBob (T p) p.2) p.1`:
`η` has coefficient **1** (zero blowup across `a` rounds!), and only `(|AliceLeak| * δ_L + ε)`
is multiplied by `|BobLeak|`! -/
theorem interactive_alice_ext_step_corr_bob
    {α β Hist Seed BobLeak AliceLeak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed]
    [Fintype BobLeak] [Fintype AliceLeak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Seed] [DecidableEq BobLeak]
    [DecidableEq AliceLeak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sBob : Hist → β → Seed) (lBob : Hist → β → BobLeak)
    (gAlice : Hist → BobLeak → α → AliceLeak)
    (Ext : Seed → α → Out)
    (kX kX' δ_T δ_L ε η : ℝ)
    (hkX : μX.HasMinEntropy kX)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hExt : IsStrongSeededExt Ext kX' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × (Seed × BobLeak)) × AliceLeak :=
      fun p => ((T p, (sBob (T p) p.2, lBob (T p) p.2)), gAlice (T p) (lBob (T p) p.2) p.1)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T +
      (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
  classical
  intro T_new
  let μXY := μX.prod μY
  let pT : Hist → ℝ := fun τ => (μXY.map T).prob τ
  -- Extract rectangle predicates `A : Hist → α → Prop` and `B : Hist → β → Prop` from `hT`!
  obtain ⟨A, B, hAB⟩ := hT
  have hOut_pos : (0 : ℝ) < (Fintype.card Out : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSeed_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Factorization of probabilities for any `τ, s, l, v, o`!
  have hA_event : ∀ τ, (μX.event (A τ)) * (μY.event (B τ)) = pT τ := by
    intro τ
    exact (marginalProb_rectMap μX μY T A B hAB τ).symm
  -- Rewrite LHS TVD as sum over `τ, s, l` of inner TVD over `(v, o)`
  have hLHS_eq : FinDist.tvd (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))) =
      ∑ τ : Hist, ∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
          ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
            |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
              μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hP : ∀ v o, (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob
          ((((τ, (s, l)), v), o)) =
        μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) *
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := by
      intro v o
      unfold FinDist.map FinDist.event μXY FinDist.prod T_new
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hiff : ((((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
            gAlice (T (x, y)) (lBob (T (x, y)) y) x), Ext (sBob (T (x, y)) y) x) =
            (((τ, (s, l)), v), o)) ↔
          ((A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)) := by
        constructor
        · intro h
          have h1 : T (x, y) = τ := by simpa using congrArg (fun z => z.1.1.1) h
          have h2 : sBob (T (x, y)) y = s := by simpa using congrArg (fun z => z.1.1.2.1) h
          have h3 : lBob (T (x, y)) y = l := by simpa using congrArg (fun z => z.1.1.2.2) h
          have h4 : gAlice (T (x, y)) (lBob (T (x, y)) y) x = v := by
            simpa using congrArg (fun z => z.1.2) h
          have h5 : Ext (sBob (T (x, y)) y) x = o := by simpa using congrArg Prod.snd h
          rw [h1] at h2 h3 h4 h5
          rw [h3] at h4; rw [h2] at h5
          exact ⟨⟨((hAB x y τ).mp h1).1, h4, h5⟩, ⟨((hAB x y τ).mp h1).2, h2, h3⟩⟩
        · rintro ⟨⟨hAx, hv, ho⟩, ⟨hBy, hs, hl⟩⟩
          have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
          simp [hTxy, hs, hl, hv, ho]
      by_cases hc : (A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
      · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
      · rw [if_neg (mt hiff.mp hc)]
        by_cases hc1 : A τ x ∧ gAlice τ l x = v ∧ Ext s x = o
        · have hc2 : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun h2 => hc ⟨hc1, h2⟩
          simp [hc1, hc2]
        · simp [hc1]
    have hQ : ∀ v o, ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob
          ((((τ, (s, l)), v), o)) =
        (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)) *
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := by
      intro v o
      unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T_new
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          Fintype.sum_prod_type]
      have hsum_eq : (∑ x : α, ∑ y : β,
          if ((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
              gAlice (T (x, y)) (lBob (T (x, y)) y) x) = ((τ, (s, l)), v)
          then μX.prob x * μY.prob y else 0) =
          (∑ x : α, if A τ x ∧ gAlice τ l x = v then μX.prob x else 0) *
            (∑ y : β, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
              gAlice (T (x, y)) (lBob (T (x, y)) y) x) = ((τ, (s, l)), v)) ↔
            ((A τ x ∧ gAlice τ l x = v) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)) := by
          constructor
          · intro h
            have h1 : T (x, y) = τ := by simpa using congrArg (fun z => z.1.1) h
            have h2 : sBob (T (x, y)) y = s := by simpa using congrArg (fun z => z.1.2.1) h
            have h3 : lBob (T (x, y)) y = l := by simpa using congrArg (fun z => z.1.2.2) h
            have h4 : gAlice (T (x, y)) (lBob (T (x, y)) y) x = v := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4; rw [h3] at h4
            exact ⟨⟨((hAB x y τ).mp h1).1, h4⟩, ⟨((hAB x y τ).mp h1).2, h2, h3⟩⟩
          · rintro ⟨⟨hAx, hv⟩, ⟨hBy, hs, hl⟩⟩
            have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            simp [hTxy, hs, hl, hv]
        by_cases hc : (A τ x ∧ gAlice τ l x = v) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ x ∧ gAlice τ l x = v
          · have hc2 : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      dsimp only [FinDist.prod]
      rw [hsum_eq]; ring
    simp_rw [hP, hQ, ← sub_mul, abs_mul]
    have hYnn : 0 ≤ μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) :=
      Finset.sum_nonneg (fun y _ => μY.nonneg y)
    rw [abs_of_nonneg hYnn]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hLHS_eq]
  -- Bound each `τ : Hist`!
  -- Also express `tvd((T, sBob), (T, U_Seed))` as `∑ τ, ∑ s, max 0 (pT τ * (qS τ s - 1/|Seed|))`!
  have hS_pos : ∑ τ : Hist, ∑ s : Seed,
      max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
        pT τ / (Fintype.card Seed : ℝ)) ≤ η := by
    have heq : FinDist.tvd ((μXY.map (fun p => (T p, sBob (T p) p.2))))
        ((μXY.map T).prod (FinDist.univUniform (α := Seed))) =
        ∑ τ : Hist, ∑ s : Seed,
          max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
            pT τ / (Fintype.card Seed : ℝ)) := by
      rw [tvd_eq_sum_max_zero_sub, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun s _ => ?_))
      have h1 : (μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) =
          μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) := by
        unfold FinDist.map FinDist.event μXY FinDist.prod; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : ((T (x, y), sBob (T (x, y)) y) = (τ, s)) ↔ (A τ x ∧ (B τ y ∧ sBob τ y = s)) := by
          constructor
          · intro h
            have h1 : T (x, y) = τ := congrArg Prod.fst h
            have h2 : sBob (T (x, y)) y = s := congrArg Prod.snd h
            rw [h1] at h2
            exact ⟨((hAB x y τ).mp h1).1, ((hAB x y τ).mp h1).2, h2⟩
          · rintro ⟨hAx, hBy, hs⟩
            have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            simp [hTxy, hs]
        by_cases hc : A τ x ∧ (B τ y ∧ sBob τ y = s)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ x
          · have hc2 : ¬(B τ y ∧ sBob τ y = s) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      have h2 : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
          pT τ / (Fintype.card Seed : ℝ) := by
        unfold FinDist.prod FinDist.univUniform pT; ring
      rw [h1, h2]
    rw [← heq]; exact hS
  -- Now bound each `τ` term!
  have htau_bound : ∀ τ : Hist,
      (∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
          ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
            |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
              μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
      (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ))) +
        (if pT τ < δ_T then δ_T else 0) +
        pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
    intro τ
    -- First bound each inner `∑ v, ∑ o` by `2 * μX.event (A τ)`!
    have hinner_le : ∀ (s : Seed) (l : BobLeak),
        (1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
        μX.event (A τ) := by
      intro s l
      have htri : ∀ v o,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
          μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ) := by
        intro v o
        have h1 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) :=
          Finset.sum_nonneg (fun x _ => μX.nonneg x)
        have h2 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ) :=
          div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hOut_pos.le
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      have hsum_o : ∀ v, ∑ o : Out, μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) =
          μX.event (fun x => A τ x ∧ gAlice τ l x = v) := by
        intro v; unfold FinDist.event
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : A τ x ∧ gAlice τ l x = v
        · rw [Finset.sum_eq_single (Ext s x)]
          · simp [hx]
          · intro o _ ho; simp [Ne.symm ho]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [if_neg hx]; refine Finset.sum_eq_zero (fun o _ => by
            have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
            simp [hn])
      have hsum_v : ∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v) = μX.event (A τ) := by
        unfold FinDist.event
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : A τ x
        · rw [Finset.sum_eq_single (gAlice τ l x)]
          · simp [hx]
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hx]
      have hsum_bound : ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
          2 * μX.event (A τ) := by
        calc ∑ v, ∑ o, |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|
            ≤ ∑ v, ∑ o, (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)) :=
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun o _ => htri v o))
          _ = ∑ v, (μX.event (fun x => A τ x ∧ gAlice τ l x = v) +
                μX.event (fun x => A τ x ∧ gAlice τ l x = v)) := by
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [Finset.sum_add_distrib, hsum_o v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              congr 1; field_simp [hOut_pos.ne']
          _ = 2 * μX.event (A τ) := by
              rw [Finset.sum_add_distrib, hsum_v]; ring
      linarith
    have hYsum_sl : ∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) = μY.event (B τ) := by
      unfold FinDist.event
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      calc ∑ l : BobLeak, ∑ s : Seed, ∑ y : β, (if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0)
          = ∑ y : β, ∑ l : BobLeak, ∑ s : Seed, (if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) := by
            have h1 : ∀ l : BobLeak, (∑ s : Seed, ∑ y : β, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) =
                ∑ y : β, ∑ s : Seed, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0 := fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
        _ = ∑ y : β, if B τ y then μY.prob y else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hy : B τ y
            · rw [Finset.sum_eq_single (lBob τ y)]
              · rw [Finset.sum_eq_single (sBob τ y)]
                · simp [hy]
                · intro s _ hs; simp [Ne.symm hs]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro l _ hl; refine Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hl])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp [hy]
    by_cases hsmall : pT τ < δ_T
    · -- Small `τ`: total contribution `≤ μY.event (B τ) * μX.event (A τ) = pT τ < δ_T`!
      rw [if_pos hsmall]
      have h1 : (∑ s : Seed, ∑ l : BobLeak,
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
            ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
              |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
          pT τ := by
        calc _ ≤ ∑ s : Seed, ∑ l : BobLeak,
                μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) * μX.event (A τ) :=
              Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun l _ =>
                mul_le_mul_of_nonneg_left (hinner_le s l)
                  (Finset.sum_nonneg (fun y _ => μY.nonneg y))))
          _ = μY.event (B τ) * μX.event (A τ) := by
              simp_rw [← Finset.sum_mul]; rw [hYsum_sl]
          _ = pT τ := by rw [mul_comm, hA_event τ]
      have h2 : 0 ≤ ∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => le_max_left _ _)
      have h3 : 0 ≤ pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) :=
        mul_nonneg ((μXY.map T).nonneg τ) (by positivity)
      linarith
    · -- Good `τ`: `pT τ ≥ δ_T`! So `μX.event (A τ) ≥ pT τ ≥ δ_T > 0` and `μY.event (B τ) > 0`!
      rw [if_neg hsmall, add_zero]
      push Not at hsmall
      have hpT_pos : 0 < pT τ := lt_of_lt_of_le hδT hsmall
      have hX_pos : 0 < μX.event (A τ) := by
        have hY_le : μY.event (B τ) ≤ 1 := by
          calc μY.event (B τ) ≤ ∑ y : β, μY.prob y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => μY.nonneg y)
            _ = 1 := μY.sum_eq_one
        have hX_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
        nlinarith [hA_event τ]
      have hX_ge : δ_T ≤ μX.event (A τ) := by
        have hY_le : μY.event (B τ) ≤ 1 := by
          calc μY.event (B τ) ≤ ∑ y : β, μY.prob y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => μY.nonneg y)
            _ = 1 := μY.sum_eq_one
        have hX_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
        nlinarith [hA_event τ]
      -- Define normalized `f s l ∈ [0, 1]` and `a s l = μX(A τ) * μY(B τ ∧ sBob = s ∧ lBob = l)`!
      let f : Seed → BobLeak → ℝ := fun s l =>
        ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) / μX.event (A τ)
      have hf0 : ∀ s l, 0 ≤ f s l := fun s l =>
        div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)))) hX_pos.le
      have hf1 : ∀ s l, f s l ≤ 1 := fun s l =>
        (div_le_one hX_pos).mpr (hinner_le s l)
      -- Apply `sum_mul_le_uniform_add_max_pos` for each `s : Seed` with `u = pT τ / |Seed|`!
      have hmin_max : ∀ s : Seed,
          (∑ l : BobLeak,
            μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
              ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
          (pT τ / (Fintype.card Seed : ℝ)) * (∑ l : BobLeak, f s l) +
            max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ)) := by
        intro s
        let a : BobLeak → ℝ := fun l =>
          μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
        have ha_nn : ∀ l, 0 ≤ a l := fun l =>
          mul_nonneg hX_pos.le (Finset.sum_nonneg (fun y _ => μY.nonneg y))
        have hLHS_s : (∑ l : BobLeak,
            μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
              ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) =
            ∑ l : BobLeak, a l * f s l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          dsimp only [a, f]
          rw [mul_comm (μX.event (A τ)), mul_assoc, mul_div_cancel₀ _ hX_pos.ne']
        have hsum_a : ∑ l : BobLeak, a l =
            μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) := by
          dsimp only [a]; rw [← Finset.mul_sum]; congr 1
          unfold FinDist.event
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : B τ y ∧ sBob τ y = s
          · rw [Finset.sum_eq_single (lBob τ y)]
            · simp [hy]
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l _ => by
              have hn : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
              simp [hn])
        rw [hLHS_s, ← hsum_a]
        exact sum_mul_le_uniform_add_max_pos a (f s) (pT τ / (Fintype.card Seed : ℝ))
          ha_nn (div_nonneg hpT_pos.le hSeed_pos.le) (hf0 s) (hf1 s)
      -- For each fixed `l : BobLeak`, bound `(1 / |Seed|) * ∑ s, f s l ≤ |AliceLeak| * δ_L + ε`!
      have hl_bound : ∀ l : BobLeak,
          (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l ≤
            (Fintype.card AliceLeak : ℝ) * δ_L + ε := by
        intro l
        -- Expand `f s l` as sum over `v : AliceLeak`!
        have hswap : (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l =
            ∑ v : AliceLeak,
              (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) := by
          dsimp only [f]
          simp_rw [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun o _ => ?_))
          ring
        rw [hswap]
        have hv_bound : ∀ v : AliceLeak,
            (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) ≤
            (if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
              (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ)) * ε := by
          intro v
          set p_v := μX.event (fun x => A τ x ∧ gAlice τ l x = v)
          by_cases hvs : p_v / μX.event (A τ) < δ_L
          · rw [if_pos hvs]
            have hEach : ∀ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ p_v := by
              intro s
              have hso : ∑ o : Out, μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) = p_v := by
                dsimp only [p_v]; unfold FinDist.event
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                by_cases hx : A τ x ∧ gAlice τ l x = v
                · rw [Finset.sum_eq_single (Ext s x)]
                  · simp [hx]
                  · intro o _ ho; simp [Ne.symm ho]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · rw [if_neg hx]; refine Finset.sum_eq_zero (fun o _ => by
                    have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
                    simp [hn])
              have hsum2 : ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ 2 * p_v := by
                calc _ ≤ ∑ o : Out, (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
                          p_v / (Fintype.card Out : ℝ)) :=
                      Finset.sum_le_sum (fun o _ => by
                        have h1 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) :=
                          Finset.sum_nonneg (fun x _ => μX.nonneg x)
                        have h2 : 0 ≤ p_v / (Fintype.card Out : ℝ) :=
                          div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hOut_pos.le
                        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]))
                  _ = 2 * p_v := by
                      rw [Finset.sum_add_distrib, hso, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                      field_simp [hOut_pos.ne']; ring
              linarith
            have havg : (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ p_v := by
              calc _ ≤ (1 / (Fintype.card Seed : ℝ)) * ∑ _s : Seed, p_v :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hEach s)) (by positivity)
                _ = p_v := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hSeed_pos.ne']
            have hterm1 : (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)|) ≤ p_v / μX.event (A τ) := by
              have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / μX.event (A τ))
              linarith [show (1 / μX.event (A τ)) * p_v = p_v / μX.event (A τ) by ring]
            have hterm2 : 0 ≤ (p_v / μX.event (A τ)) * ε :=
              mul_nonneg (div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hX_pos.le) hε
            linarith
          · -- Good `v`: `p_v ≥ δ_L * μX(A τ) ≥ δ_T * δ_L > 0`! Apply `hExt` to `condPredDist`!
            rw [if_neg hvs, zero_add]
            push Not at hvs
            have hpv_ge : δ_T * δ_L ≤ p_v := by
              have h1 : δ_L * μX.event (A τ) ≤ p_v := (le_div_iff₀ hX_pos).mp hvs
              nlinarith
            have hpv_pos : 0 < p_v := lt_of_lt_of_le (mul_pos hδT hδL) hpv_ge
            let μXv := condPredDist μX (fun x => A τ x ∧ gAlice τ l x = v) hpv_pos
            have hμXv_ent : μXv.HasMinEntropy kX' := by
              intro x
              unfold μXv condPredDist; dsimp only
              by_cases hx : A τ x ∧ gAlice τ l x = v
              · rw [if_pos hx]
                calc μX.prob x / p_v ≤ (2 : ℝ) ^ (-kX) / p_v := div_le_div_of_nonneg_right (hkX x) hpv_pos.le
                  _ ≤ (2 : ℝ) ^ (-kX) / (δ_T * δ_L) :=
                      div_le_div_of_nonneg_left (by positivity) (mul_pos hδT hδL) hpv_ge
                  _ ≤ (2 : ℝ) ^ (-kX') := hdrop
              · rw [if_neg hx]; positivity
            have hExt_v := hExt μXv hμXv_ent
            have htvd_eq : FinDist.tvd (strongExtDist μXv Ext) FinDist.univUniform =
                (1 / p_v) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)|) := by
              unfold FinDist.tvd strongExtDist
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              have hprob_so : ∀ s o,
                  ((FinDist.univUniform (α := Seed)).prod μXv |>.map (fun p => (p.1, Ext p.1 p.2))).prob (s, o) =
                  (1 / (Fintype.card Seed : ℝ)) *
                    (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) / p_v) := by
                intro s o
                unfold FinDist.map FinDist.prod FinDist.univUniform μXv condPredDist FinDist.event
                dsimp only
                rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
                · rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  by_cases h1 : A τ x ∧ gAlice τ l x = v
                  · by_cases h2 : Ext s x = o
                    · simp [h1, h2, p_v, FinDist.event, Finset.sum_filter]
                    · simp [h1, h2]
                  · have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨ha, hb, _⟩ => h1 ⟨ha, hb⟩
                    simp [h1, hn]
                · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
                · intro hm; exact absurd (Finset.mem_univ s) hm
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              have hcard_so : (Fintype.card (Seed × Out) : ℝ) =
                  (Fintype.card Seed : ℝ) * (Fintype.card Out : ℝ) := by
                rw [Fintype.card_prod, Nat.cast_mul]
              have hinner : ∑ o : Out,
                  |((FinDist.univUniform (α := Seed)).prod μXv |>.map (fun p => (p.1, Ext p.1 p.2))).prob (s, o) -
                    (FinDist.univUniform (α := Seed × Out)).prob (s, o)| =
                  (1 / p_v) * (1 / (Fintype.card Seed : ℝ)) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)| := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun o _ => ?_)
                rw [hprob_so s o]; unfold FinDist.univUniform; dsimp only; rw [hcard_so]
                have hfac : (1 / (Fintype.card Seed : ℝ)) *
                      (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) / p_v) -
                      1 / ((Fintype.card Seed : ℝ) * (Fintype.card Out : ℝ)) =
                    (1 / p_v) * (1 / (Fintype.card Seed : ℝ)) *
                      (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                        p_v / (Fintype.card Out : ℝ)) := by
                  field_simp [hpv_pos.ne', hSeed_pos.ne', hOut_pos.ne']
                rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
              rw [hinner]; ring
            rw [htvd_eq] at hExt_v
            have hmul := mul_le_mul_of_nonneg_left hExt_v (div_nonneg hpv_pos.le hX_pos.le)
            have hlhs : (p_v / μX.event (A τ)) * ((1 / p_v) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)|)) =
                (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)|) := by
              rw [← mul_assoc]; congr 1; field_simp [hpv_pos.ne', hX_pos.ne']
            linarith
        have hsum_v : ∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v) = μX.event (A τ) := by
          unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : A τ x
          · rw [Finset.sum_eq_single (gAlice τ l x)]
            · simp [hx]
            · intro v _ hv; simp [Ne.symm hv]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hx]
        calc ∑ v : AliceLeak, _
            ≤ ∑ v : AliceLeak,
                ((if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
                  (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ)) * ε) :=
              Finset.sum_le_sum (fun v _ => hv_bound v)
          _ = (∑ v : AliceLeak, if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
                (∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v)) / μX.event (A τ) * ε := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
          _ ≤ (∑ _v : AliceLeak, δ_L) + ε := by
              rw [hsum_v, div_self hX_pos.ne', one_mul]
              gcongr with v
              split_ifs <;> linarith
          _ = (Fintype.card AliceLeak : ℝ) * δ_L + ε := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      -- Combine `hmin_max` and `hl_bound`!
      calc ∑ s : Seed, ∑ l : BobLeak, _
          ≤ ∑ s : Seed, ((pT τ / (Fintype.card Seed : ℝ)) * (∑ l : BobLeak, f s l) +
              max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
                pT τ / (Fintype.card Seed : ℝ))) :=
            Finset.sum_le_sum (fun s _ => hmin_max s)
        _ = (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ))) +
              pT τ * (∑ l : BobLeak, (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l) := by
            rw [Finset.sum_add_distrib, add_comm]
            congr 1
            rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_); ring
        _ ≤ (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ))) +
              pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
            have hsum_l : ∑ l : BobLeak, (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l ≤
                (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
              calc _ ≤ ∑ _l : BobLeak, ((Fintype.card AliceLeak : ℝ) * δ_L + ε) :=
                    Finset.sum_le_sum (fun l _ => hl_bound l)
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            gcongr
  -- Sum `htau_bound` over `τ : Hist`!
  calc ∑ τ : Hist, _
      ≤ ∑ τ : Hist, ((∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
            pT τ / (Fintype.card Seed : ℝ))) +
          (if pT τ < δ_T then δ_T else 0) +
          pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε))) :=
        Finset.sum_le_sum (fun τ _ => htau_bound τ)
    _ = (∑ τ : Hist, ∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ))) +
        (∑ τ : Hist, if pT τ < δ_T then δ_T else 0) +
        (∑ τ : Hist, pT τ) * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ η + (Fintype.card Hist : ℝ) * δ_T +
          (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
        have hsum_pT : ∑ τ : Hist, pT τ = 1 := (μXY.map T).sum_eq_one
        have hsmall_le : ∑ τ : Hist, (if pT τ < δ_T then δ_T else 0) ≤ (Fintype.card Hist : ℝ) * δ_T := by
          calc _ ≤ ∑ _τ : Hist, δ_T := Finset.sum_le_sum (fun τ _ => by split_ifs <;> linarith)
            _ = (Fintype.card Hist : ℝ) * δ_T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum_pT, one_mul]
        linarith

end Erdos78CZ16

end

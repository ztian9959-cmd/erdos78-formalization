module

public import Mod2x1_CGL_Steps

@[expose] public section


/-!
# Module 2x2: Interactive State-Extraction Step (`ExtQ(rAlice, qBob)`)

Proves `interactive_q_ext_step`: when `qBob` is `ηQ`-close to uniform given `T₀`,
`T₁` refines `T₀` by `(lBob1, gAlice1)`, `rAlice` is `ηR`-close to uniform given `T₁`,
and Bob leaks `lBob2`, then `ExtQ(rAlice, qBob)` is within TVD
`ηR + 2 * ηQ + |BobLeak1| * |BobLeak2| * δ_L + εQ` of uniform given `(T₁, rAlice, lBob2)`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-- **Interactive Bob State-Extraction Step (`ExtQ(rAlice, qBob)`)**:
Using the `Bad_q(τ₀)` split (`Pr[qBob ∈ Bad_q] ≤ 2 * ηQ`), extracts a fresh uniform seed
from `qBob` using `rAlice` while tolerating Bob-side leaks `lBob1` and `lBob2`. -/
theorem interactive_q_ext_step
    {α β Hist₀ QState BobLeak1 AliceLeak1 SeedR BobLeak2 Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist₀] [Fintype QState]
    [Fintype BobLeak1] [Fintype AliceLeak1] [Fintype SeedR] [Fintype BobLeak2] [Fintype Out]
    [Nonempty QState] [Nonempty SeedR] [Nonempty Out]
    [DecidableEq Hist₀] [DecidableEq QState] [DecidableEq BobLeak1]
    [DecidableEq AliceLeak1] [DecidableEq SeedR] [DecidableEq BobLeak2] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T₀ : α × β → Hist₀) (hT₀ : IsRectMap T₀)
    (qBob : Hist₀ → β → QState)
    (lBob1 : Hist₀ → β → BobLeak1)
    (gAlice1 : Hist₀ → BobLeak1 → α → AliceLeak1)
    (rAlice : ((Hist₀ × BobLeak1) × AliceLeak1) → α → SeedR)
    (lBob2 : ((Hist₀ × BobLeak1) × AliceLeak1) → β → BobLeak2)
    (ExtQ : SeedR → QState → Out)
    (kQ' δ_L εQ ηQ ηR : ℝ)
    (hδL : 0 < δ_L) (hεQ : 0 ≤ εQ)
    (hdropQ : (2 : ℝ) / ((Fintype.card QState : ℝ) * δ_L) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T₀ p, qBob (T₀ p) p.2)))
            (((μX.prod μY).map T₀).prod FinDist.univUniform) ≤ ηQ)
    (hR : let T₁ : α × β → (Hist₀ × BobLeak1) × AliceLeak1 :=
            fun p => ((T₀ p, lBob1 (T₀ p) p.2), gAlice1 (T₀ p) (lBob1 (T₀ p) p.2) p.1)
          FinDist.tvd ((μX.prod μY).map (fun p => (T₁ p, rAlice (T₁ p) p.1)))
            (((μX.prod μY).map T₁).prod FinDist.univUniform) ≤ ηR) :
    let T₁ : α × β → (Hist₀ × BobLeak1) × AliceLeak1 :=
      fun p => ((T₀ p, lBob1 (T₀ p) p.2), gAlice1 (T₀ p) (lBob1 (T₀ p) p.2) p.1)
    let T_new : α × β → (((Hist₀ × BobLeak1) × AliceLeak1) × SeedR) × BobLeak2 :=
      fun p => ((T₁ p, rAlice (T₁ p) p.1), lBob2 (T₁ p) p.2)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2))))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    ηR + 2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
  classical
  intro T₁ T_new
  let μXY := μX.prod μY
  obtain ⟨A, B, hAB⟩ := hT₀
  have hQ_pos : (0 : ℝ) < (Fintype.card QState : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < (Fintype.card SeedR : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hO_pos : (0 : ℝ) < (Fintype.card Out : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Express `tvd((T₁, rAlice), (T₁, U_R)) ≤ ηR` in factored form!
  have hR_sum : (1 / 2 : ℝ) * ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
        |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)| ≤ ηR := by
    have heq : FinDist.tvd (μXY.map (fun p => (T₁ p, rAlice (T₁ p) p.1)))
        ((μXY.map T₁).prod (FinDist.univUniform (α := SeedR))) =
        (1 / 2 : ℝ) * ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)| := by
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun l1 _ =>
        Finset.sum_congr rfl (fun g1 _ => Finset.sum_congr rfl (fun r _ => ?_))))
      have hP : (μXY.map (fun p => (T₁ p, rAlice (T₁ p) p.1))).prob (((τ₀, l1), g1), r) =
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
        unfold FinDist.map FinDist.event μXY FinDist.prod T₁; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x) =
              (((τ₀, l1), g1), r) ↔
            ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
              (B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
          constructor
          · intro h
            have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1) h
            have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.2) h
            have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
              simpa using congrArg (fun z => z.1.2) h
            have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4; rw [h2] at h3 h4; rw [h3] at h4
            exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2⟩⟩
          · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1⟩⟩
            have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
            simp [hT, hl1, hg1, hr]
        by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
          · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      have hQ1 : ((μXY.map T₁).prod (FinDist.univUniform (α := SeedR))).prob (((τ₀, l1), g1), r) =
          (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)) *
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
        unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T₁; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
        have hs : (∑ x : α, ∑ y : β,
            if ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) = ((τ₀, l1), g1)
            then μX.prob x * μY.prob y else 0) =
            (∑ x : α, if A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 then μX.prob x else 0) *
              (∑ y : β, if B τ₀ y ∧ lBob1 τ₀ y = l1 then μY.prob y else 0) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) = ((τ₀, l1), g1) ↔
              ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) ∧ (B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
            constructor
            · intro h
              have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1) h
              have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.2) h
              have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
                simpa using congrArg Prod.snd h
              rw [h1] at h2 h3; rw [h2] at h3
              exact ⟨⟨((hAB x y τ₀).mp h1).1, h3⟩, ⟨((hAB x y τ₀).mp h1).2, h2⟩⟩
            · rintro ⟨⟨hAx, hg1⟩, ⟨hBy, hl1⟩⟩
              have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
              simp [hT, hl1, hg1]
          by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) ∧ (B τ₀ y ∧ lBob1 τ₀ y = l1)
          · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
          · rw [if_neg (mt hiff.mp hc)]
            by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1
            · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1) := fun h2 => hc ⟨hc1, h2⟩
              simp [hc1, hc2]
            · simp [hc1]
        dsimp only [FinDist.prod]; rw [hs]; ring
      have hYnn : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) :=
        Finset.sum_nonneg (fun y _ => μY.nonneg y)
      rw [hP, hQ1, ← sub_mul, abs_mul, abs_of_nonneg hYnn, mul_comm]
    rw [← heq]; exact hR
  -- Step 2: Define `BadQ τ₀` and bound `∑ τ₀, μX(A τ₀) * μY(B τ₀ ∧ qBob ∈ BadQ τ₀) ≤ 2 * ηQ`!
  let BadQ (τ₀ : Hist₀) (q : QState) : Prop :=
    2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) < μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q)
  have hBadQ_bound : ∑ τ₀ : Hist₀,
      μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) ≤ 2 * ηQ := by
    have hQ_pos_sum : ∑ τ₀ : Hist₀, ∑ q : QState,
        max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
          (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) ≤ ηQ := by
      have heq : FinDist.tvd (μXY.map (fun p => (T₀ p, qBob (T₀ p) p.2)))
          ((μXY.map T₀).prod (FinDist.univUniform (α := QState))) =
          ∑ τ₀ : Hist₀, ∑ q : QState,
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by
        rw [tvd_eq_sum_max_zero_sub, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun q _ => ?_))
        have h1 : (μXY.map (fun p => (T₀ p, qBob (T₀ p) p.2))).prob (τ₀, q) =
            μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) := by
          unfold FinDist.map FinDist.event μXY FinDist.prod; dsimp only
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : ((T₀ (x, y), qBob (T₀ (x, y)) y) = (τ₀, q)) ↔ (A τ₀ x ∧ (B τ₀ y ∧ qBob τ₀ y = q)) := by
            constructor
            · intro h
              have h1 : T₀ (x, y) = τ₀ := congrArg Prod.fst h
              have h2 : qBob (T₀ (x, y)) y = q := congrArg Prod.snd h
              rw [h1] at h2; exact ⟨((hAB x y τ₀).mp h1).1, ((hAB x y τ₀).mp h1).2, h2⟩
            · rintro ⟨hAx, hBy, hq⟩; simp [(hAB x y τ₀).mpr ⟨hAx, hBy⟩, hq]
          by_cases hc : A τ₀ x ∧ (B τ₀ y ∧ qBob τ₀ y = q)
          · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
          · rw [if_neg (mt hiff.mp hc)]
            by_cases hc1 : A τ₀ x
            · have hc2 : ¬(B τ₀ y ∧ qBob τ₀ y = q) := fun h2 => hc ⟨hc1, h2⟩
              simp [hc1, hc2]
            · simp [hc1]
        have h2 : ((μXY.map T₀).prod (FinDist.univUniform (α := QState))).prob (τ₀, q) =
            (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ) := by
          unfold FinDist.prod FinDist.univUniform; dsimp only
          have hmarg : (μXY.map T₀).prob τ₀ = μX.event (A τ₀) * μY.event (B τ₀) :=
            marginalProb_rectMap μX μY T₀ A B hAB τ₀
          rw [hmarg]; ring
        rw [h1, h2]
      rw [← heq]; exact hQ
    have hpt : ∀ τ₀ : Hist₀,
        μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) ≤
        2 * ∑ q : QState, max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
          (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by
      intro τ₀
      have hdecomp : μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) =
          ∑ q : QState, if BadQ τ₀ q then μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) else 0 := by
        unfold FinDist.event
        have hmove : ∀ q : QState,
            (if BadQ τ₀ q then ∑ y ∈ Finset.univ.filter (fun y => B τ₀ y ∧ qBob τ₀ y = q), μY.prob y else 0) =
            ∑ y : β, if BadQ τ₀ q ∧ B τ₀ y ∧ qBob τ₀ y = q then μY.prob y else 0 := by
          intro q; rw [Finset.sum_filter]
          by_cases hbq : BadQ τ₀ q
          · simp [hbq]
          · simp [hbq]
        simp_rw [hmove]; rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : B τ₀ y
        · rw [Finset.sum_eq_single (qBob τ₀ y)]
          · by_cases hb : BadQ τ₀ (qBob τ₀ y) <;> simp [hy, hb]
          · intro q _ hq; simp [Ne.symm hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hy]
      rw [hdecomp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun q _ => ?_)
      have hXnn : 0 ≤ μX.event (A τ₀) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
      by_cases hbq : BadQ τ₀ q
      · rw [if_pos hbq]
        have hlt : 2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) <
            μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) := hbq
        have h1 : μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) ≤
            2 * (μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              μY.event (B τ₀) / (Fintype.card QState : ℝ)) := by
          linarith [show 2 * (μY.event (B τ₀) / (Fintype.card QState : ℝ)) =
            2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) by ring]
        have h2 := mul_le_mul_of_nonneg_left h1 hXnn
        have h3 : μX.event (A τ₀) * (2 * (μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
            μY.event (B τ₀) / (Fintype.card QState : ℝ))) =
            2 * (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by ring
        have h4 : μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
            (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ) ≤
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := le_max_right _ _
        linarith
      · rw [if_neg hbq, mul_zero]
        exact mul_nonneg (by norm_num) (le_max_left _ _)
    calc ∑ τ₀ : Hist₀, _
        ≤ ∑ τ₀ : Hist₀, 2 * ∑ q : QState,
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) :=
          Finset.sum_le_sum (fun τ₀ _ => hpt τ₀)
      _ = 2 * ∑ τ₀ : Hist₀, ∑ q : QState, _ := by rw [← Finset.mul_sum]
      _ ≤ 2 * ηQ := by linarith
  -- Step 3: Factor the target TVD over `(τ₀, l1, g1, r, l2, o)`!
  have hLHS_eq : FinDist.tvd
        (μXY.map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2))))
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))) =
      ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ₀ _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l1 _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun g1 _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    have hP : ∀ l2 o, (μXY.map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2)))).prob
          (((((τ₀, l1), g1), r), l2), o) =
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) := by
      intro l2 o
      unfold FinDist.map FinDist.event μXY FinDist.prod T_new T₁; dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
      have hiff : ((((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
              lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y),
              ExtQ (rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x)
                (qBob (T₀ (x, y)) y)) = (((((τ₀, l1), g1), r), l2), o)) ↔
          ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o)) := by
        constructor
        · intro h
          have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1.1.1) h
          have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.1.1.2) h
          have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
            simpa using congrArg (fun z => z.1.1.1.2) h
          have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
            simpa using congrArg (fun z => z.1.1.2) h
          have h5 : lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y = l2 := by
            simpa using congrArg (fun z => z.1.2) h
          have h6 : ExtQ (rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x) (qBob (T₀ (x, y)) y) = o := by
            simpa using congrArg Prod.snd h
          rw [h1] at h2 h3 h4 h5 h6; rw [h2] at h3 h4 h5 h6; rw [h3] at h4 h5 h6; rw [h4] at h6
          exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2, h5, h6⟩⟩
        · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1, hl2, ho⟩⟩
          have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
          simp [hT, hl1, hg1, hr, hl2, ho]
      by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
          (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o)
      · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
      · rw [if_neg (mt hiff.mp hc)]
        by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
        · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
            fun h2 => hc ⟨hc1, h2⟩
          simp [hc1, hc2]
        · simp [hc1]
    have hQ1 : ∀ l2 o, ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob
          (((((τ₀, l1), g1), r), l2), o) =
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)) := by
      intro l2 o
      unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T_new T₁; dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      have hs : (∑ x : α, ∑ y : β,
          if ((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
              lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y) =
              ((((τ₀, l1), g1), r), l2)
          then μX.prob x * μY.prob y else 0) =
          (∑ x : α, if A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r then μX.prob x else 0) *
            (∑ y : β, if B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 then μY.prob y else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
                rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
                lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y) =
                ((((τ₀, l1), g1), r), l2)) ↔
            ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
              (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) := by
          constructor
          · intro h
            have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1.1) h
            have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.1.2) h
            have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
              simpa using congrArg (fun z => z.1.1.2) h
            have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
              simpa using congrArg (fun z => z.1.2) h
            have h5 : lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y = l2 := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4 h5; rw [h2] at h3 h4 h5; rw [h3] at h4 h5
            exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2, h5⟩⟩
          · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1, hl2⟩⟩
            have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
            simp [hT, hl1, hg1, hr, hl2]
        by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
          · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      dsimp only [FinDist.prod]; rw [hs]; ring
    have hXnn : 0 ≤ μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) :=
      Finset.sum_nonneg (fun x _ => μX.nonneg x)
    simp_rw [hP, hQ1, ← mul_sub, abs_mul, abs_of_nonneg hXnn, ← Finset.mul_sum]
    ring
  rw [hLHS_eq]
  -- Step 4: Replace `μX(A τ₀ ∧ g1 ∧ r)` by `μX(A τ₀ ∧ g1) / |SeedR|` (costs `≤ ηR`!)
  -- First note each inner `(1/2) * ∑ l2, ∑ o |...| ≤ μY(B τ₀ ∧ l1)`!
  have hY_inner_le : ∀ τ₀ l1 g1 r,
      (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
    intro τ₀ l1 g1 r
    have hsum_o : ∀ l2, ∑ o : Out,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
      intro l2; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2
      · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
        · simp [hy]
        · intro o _ ho; simp [Ne.symm ho]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun o _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
            fun ⟨h1, h2, h3, _⟩ => hy ⟨h1, h2, h3⟩
          simp [hn])
    have hsum_l2 : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) :=
            fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
          simp [hn])
    have h2 : ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
        2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      calc _ ≤ ∑ l2 : BobLeak2, ∑ o : Out,
              (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) +
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)) :=
            Finset.sum_le_sum (fun l2 _ => Finset.sum_le_sum (fun o _ => by
              have h1 : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
                Finset.sum_nonneg (fun y _ => μY.nonneg y)
              have h2 : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ) :=
                div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])))
        _ = ∑ l2 : BobLeak2, (2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) := by
            refine Finset.sum_congr rfl (fun l2 _ => ?_)
            rw [Finset.sum_add_distrib, hsum_o l2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hO_pos.ne']; ring
        _ = 2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
            rw [← Finset.mul_sum, hsum_l2]
    linarith
  -- Step 4a: Split `μX(A τ₀ ∧ g1 ∧ r)` into `μX(A τ₀ ∧ g1) / |SeedR|` + `(μX(...) - μX(...)/|SeedR|)`
  -- Wait: `a * c ≤ b * c + |a - b| * c` is too loose by factor 2!
  -- Actually `|a - b|` summed over `r` is `2 * TVD`, so `a - b ≤ max 0 (a - b)` gives factor `1`!
  -- Because `∑_r (a_r - b_r) = 0`, `∑_r max 0 (a_r - b_r) = (1/2) * ∑_r |a_r - b_r|`!
  have hreplace_R :
      (∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
      ηR + ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
    have hpt : ∀ τ₀ l1 g1,
        (∑ r : SeedR,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
        ((1 / 2 : ℝ) * ∑ r : SeedR,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
      intro τ₀ l1 g1
      set pXg := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1)
      set pYl := μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)
      have hsum_r : ∑ r : SeedR,
          (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
            pXg / (Fintype.card SeedR : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsr : ∑ r : SeedR,
            μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) = pXg := by
          dsimp only [pXg]; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1
          · rw [Finset.sum_eq_single (rAlice ((τ₀, l1), g1) x)]
            · simp [hx]
            · intro r _ hr; simp [Ne.symm hr]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hx]; refine Finset.sum_eq_zero (fun r _ => by
              have hn : ¬(A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) :=
                fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
              simp [hn])
        rw [hsr]; field_simp [hR_pos.ne']; ring
      have hmax_eq : ∑ r : SeedR,
          max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
            pXg / (Fintype.card SeedR : ℝ)) =
          (1 / 2 : ℝ) * ∑ r : SeedR,
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)| := by
        have h2 : 2 * ∑ r : SeedR,
            max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)) =
            ∑ r : SeedR, |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)| := by
          rw [Finset.mul_sum]
          have hpt2 : ∀ r : SeedR,
              2 * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) =
              |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)| +
              (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) := by
            intro r
            set d := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)
            by_cases hd : 0 ≤ d
            · rw [max_eq_right hd, abs_of_nonneg hd]; ring
            · push Not at hd; rw [max_eq_left hd.le, abs_of_neg hd]; ring
          simp_rw [hpt2]
          rw [Finset.sum_add_distrib, hsum_r, add_zero]
        linarith
      have hterm : ∀ r : SeedR,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) ≤
          pYl * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)) +
          (pXg / (Fintype.card SeedR : ℝ)) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
        intro r
        set a := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r)
        set b := pXg / (Fintype.card SeedR : ℝ)
        set c := (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
        have hc0 : 0 ≤ c := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        have hc1 : c ≤ pYl := hY_inner_le τ₀ l1 g1 r
        have h1 : a - b ≤ max 0 (a - b) := le_max_right _ _
        have h2 : (a - b) * c ≤ max 0 (a - b) * pYl := by
          calc (a - b) * c ≤ max 0 (a - b) * c := mul_le_mul_of_nonneg_right h1 hc0
            _ ≤ max 0 (a - b) * pYl := mul_le_mul_of_nonneg_left hc1 (le_max_left _ _)
        linarith
      let I (r : SeedR) : ℝ := (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
      calc ∑ r : SeedR, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) * I r
          ≤ ∑ r : SeedR, (pYl * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) +
              (pXg / (Fintype.card SeedR : ℝ)) * I r) := Finset.sum_le_sum (fun r _ => hterm r)
        _ = pYl * (∑ r : SeedR, max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ))) +
            pXg * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, I r) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ = ((1 / 2 : ℝ) * ∑ r : SeedR,
              pYl * |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)|) +
            pXg * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, I r) := by
            rw [hmax_eq]; congr 1
            rw [← mul_assoc, mul_comm pYl (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    let J (τ₀ : Hist₀) (l1 : BobLeak1) (g1 : AliceLeak1) : ℝ :=
      (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
    calc ∑ τ₀, ∑ l1, ∑ g1, ∑ r,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)
        ≤ ∑ τ₀, ∑ l1, ∑ g1, (((1 / 2 : ℝ) * ∑ r,
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
                |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                  μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
            μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1) :=
          Finset.sum_le_sum (fun τ₀ _ => Finset.sum_le_sum (fun l1 _ => Finset.sum_le_sum (fun g1 _ => hpt τ₀ l1 g1)))
      _ = ((1 / 2 : ℝ) * ∑ τ₀, ∑ l1, ∑ g1, ∑ r,
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
                |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                  μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
          ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ηR + ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1 := by
          linarith
  -- Step 5: Bound the uniform-`r` term for every fixed `(τ₀, l1, g1)` by splitting `BadQ τ₀` vs `¬BadQ τ₀`!
  have hunif_bound : ∀ τ₀ l1 g1,
      (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
        (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
        εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
    intro τ₀ l1 g1
    -- Swap `∑ r` and `∑ l2`!
    have hswap : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| =
        ∑ l2 : BobLeak2, (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    -- Bound each `l2 : BobLeak2`!
    have hl2_bound : ∀ l2 : BobLeak2,
        (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) +
          δ_L * μY.event (B τ₀) +
          εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
      intro l2
      let P_good (y : β) : Prop :=
        B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ¬BadQ τ₀ (qBob τ₀ y)
      let P_bad (y : β) : Prop :=
        B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)
      have hsplit_all : μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
          μY.event P_good + μY.event P_bad := by
        have h1 : ∀ (P : β → Prop) [DecidablePred P], μY.event P = ∑ y : β, if P y then μY.prob y else 0 :=
          fun P _ => Finset.sum_filter _ _
        rw [h1 (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2),
            h1 P_good, h1 P_bad, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2
        · by_cases hb : BadQ τ₀ (qBob τ₀ y)
          · have hp : ¬P_good y := fun h => h.2.2.2 hb
            have hq : P_bad y := ⟨hy.1, hy.2.1, hy.2.2, hb⟩
            simp [hy, hp, hq]
          · have hp : P_good y := ⟨hy.1, hy.2.1, hy.2.2, hb⟩
            have hq : ¬P_bad y := fun h => hb h.2.2.2
            simp [hy, hp, hq]
        · have hn1 : ¬P_good y := fun h => hy ⟨h.1, h.2.1, h.2.2.1⟩
          have hn2 : ¬P_bad y := fun h => hy ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hy, hn1, hn2]
      have hsplit_o : ∀ r o,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) =
          μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
            μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) := by
        intro r o; unfold FinDist.event P_good P_bad; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases h1 : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o
        · by_cases h2 : BadQ τ₀ (qBob τ₀ y) <;> simp [h1, h2]
        · have hn1 : ¬((B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ¬BadQ τ₀ (qBob τ₀ y)) ∧
              ExtQ r (qBob τ₀ y) = o) := fun ⟨⟨ha, hb, hc, _⟩, hd⟩ => h1 ⟨ha, hb, hc, hd⟩
          have hn2 : ¬((B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) ∧
              ExtQ r (qBob τ₀ y) = o) := fun ⟨⟨ha, hb, hc, _⟩, hd⟩ => h1 ⟨ha, hb, hc, hd⟩
          simp [h1, hn1, hn2]
      -- Triangle inequality splits into `P_good` part + `μY.event P_bad`!
      have htri_r : ∀ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
          μY.event P_bad +
            (1 / 2 : ℝ) * ∑ o : Out,
              |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event P_good / (Fintype.card Out : ℝ)| := by
        intro r
        have hbad_o : ∑ o : Out, μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) = μY.event P_bad := by
          unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : P_bad y
          · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
            · simp [hy]
            · intro o _ ho; simp [Ne.symm ho]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hy]
        have hpt_o : ∀ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
            |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ)| +
              μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) +
              μY.event P_bad / (Fintype.card Out : ℝ) := by
          intro o
          rw [hsplit_o r o, hsplit_all, add_div]
          have h1 : 0 ≤ μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) :=
            Finset.sum_nonneg (fun y _ => μY.nonneg y)
          have h2 : 0 ≤ μY.event P_bad / (Fintype.card Out : ℝ) :=
            div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
          have hrew : (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
                μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o)) -
              (μY.event P_good / (Fintype.card Out : ℝ) + μY.event P_bad / (Fintype.card Out : ℝ)) =
              (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ)) +
              (μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ)) := by ring
          rw [hrew]
          have h3 := abs_add_le
            (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ))
            (μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ))
          have h4 : |μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ)| ≤
              μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) + μY.event P_bad / (Fintype.card Out : ℝ) :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
          linarith
        have hsum_tri := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hpt_o o)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbad_o,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_tri
        have hcancel : (Fintype.card Out : ℝ) * (μY.event P_bad / (Fintype.card Out : ℝ)) = μY.event P_bad := by
          field_simp [hO_pos.ne']
        rw [hcancel] at hsum_tri
        linarith
      -- Now bound the `P_good` average over `r` by `δ_L * μY(B τ₀) + εQ * μY.event P_good`!
      have hgood_avg : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event P_good / (Fintype.card Out : ℝ)| ≤
          δ_L * μY.event (B τ₀) + εQ * μY.event P_good := by
        by_cases hsmall : μY.event P_good < δ_L * μY.event (B τ₀)
        · have hEach : ∀ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ μY.event P_good := by
            intro r
            have hso : ∑ o : Out, μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) = μY.event P_good := by
              unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hy : P_good y
              · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
                · simp [hy]
                · intro o _ ho; simp [Ne.symm ho]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp [hy]
            have h2 : ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ 2 * μY.event P_good := by
              calc _ ≤ ∑ o : Out, (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
                        μY.event P_good / (Fintype.card Out : ℝ)) :=
                    Finset.sum_le_sum (fun o _ => by
                      have h1 : 0 ≤ μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) :=
                        Finset.sum_nonneg (fun y _ => μY.nonneg y)
                      have h2 : 0 ≤ μY.event P_good / (Fintype.card Out : ℝ) :=
                        div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
                      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]))
                _ = 2 * μY.event P_good := by
                    rw [Finset.sum_add_distrib, hso, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    field_simp [hO_pos.ne']; ring
            linarith
          have havg : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ μY.event P_good := by
            calc _ ≤ (1 / (Fintype.card SeedR : ℝ)) * ∑ _r : SeedR, μY.event P_good :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hEach r)) (by positivity)
              _ = μY.event P_good := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hR_pos.ne']
          have hnn : 0 ≤ εQ * μY.event P_good :=
            mul_nonneg hεQ (Finset.sum_nonneg (fun y _ => μY.nonneg y))
          linarith
        · push Not at hsmall
          by_cases hB0 : μY.event (B τ₀) = 0
          · -- Then `μY.event P_good = 0` too!
            have hPg0 : μY.event P_good = 0 := by
              have hle : μY.event P_good ≤ μY.event (B τ₀) := by
                unfold FinDist.event P_good
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
                  (fun y _ _ => μY.nonneg y)
              have hnn : 0 ≤ μY.event P_good := Finset.sum_nonneg (fun y _ => μY.nonneg y)
              linarith
            have hEach0 : ∀ r o, μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) = 0 := by
              intro r o
              have hle : μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) ≤ μY.event P_good := by
                unfold FinDist.event
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
                  (fun y _ _ => μY.nonneg y)
              have hnn : 0 ≤ μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) :=
                Finset.sum_nonneg (fun y _ => μY.nonneg y)
              linarith
            simp [hEach0, hPg0, hB0]
          · have hBpos : 0 < μY.event (B τ₀) :=
              lt_of_le_of_ne (Finset.sum_nonneg (fun y _ => μY.nonneg y)) (Ne.symm hB0)
            have hPg_pos : 0 < μY.event P_good := lt_of_lt_of_le (mul_pos hδL hBpos) hsmall
            -- Push forward `condPredDist μY P_good hPg_pos` via `qBob τ₀`!
            let μQ : FinDist QState := (condPredDist μY P_good hPg_pos).map (qBob τ₀)
            have hμQ_ent : μQ.HasMinEntropy kQ' := by
              intro q
              by_cases hbq : BadQ τ₀ q
              · -- `q ∈ BadQ τ₀`: `μQ.prob q = 0`!
                have h0 : μQ.prob q = 0 := by
                  unfold μQ FinDist.map condPredDist
                  refine Finset.sum_eq_zero (fun y hy => ?_)
                  have hqeq : qBob τ₀ y = q := (Finset.mem_filter.mp hy).2
                  have hnp : ¬P_good y := fun hp => hp.2.2.2 (hqeq.symm ▸ hbq)
                  simp [hnp]
                rw [h0]; positivity
              · -- `q ∉ BadQ τ₀`: `μQ.prob q ≤ (2 * μY(B τ₀) / |QState|) / μY(P_good) ≤ 2 / (|QState| * δ_L) ≤ 2^(-kQ')`!
                have hnot : μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) ≤
                    2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) := by
                  simpa only [BadQ, not_lt] using hbq
                have hprob_le : μQ.prob q ≤ μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) / μY.event P_good := by
                  unfold μQ FinDist.map condPredDist FinDist.event
                  rw [Finset.sum_div]
                  simp_rw [Finset.sum_filter]
                  refine Finset.sum_le_sum (fun y _ => ?_)
                  by_cases hqeq : qBob τ₀ y = q
                  · by_cases hpg : P_good y
                    · simp only [hqeq, hpg, hpg.1, and_self, ↓reduceIte, le_refl]
                    · simp only [hqeq, hpg, ↓reduceIte, and_true]
                      split_ifs
                      · exact div_nonneg (μY.nonneg y) (Finset.sum_nonneg (fun a _ => by split_ifs; exact μY.nonneg a; exact le_refl 0))
                      · exact le_refl 0
                  · simp [hqeq]
                calc μQ.prob q
                    ≤ μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) / μY.event P_good := hprob_le
                  _ ≤ (2 * μY.event (B τ₀) / (Fintype.card QState : ℝ)) / (δ_L * μY.event (B τ₀)) := by
                      exact div_le_div₀ (by positivity) hnot (mul_pos hδL hBpos) hsmall
                  _ = 2 / ((Fintype.card QState : ℝ) * δ_L) := by
                      field_simp [hBpos.ne', hQ_pos.ne', hδL.ne']
                  _ ≤ (2 : ℝ) ^ (-kQ') := hdropQ
            have hExt_res := hExtQ μQ hμQ_ent
            -- Relate `FinDist.tvd (strongExtDist μQ ExtQ) univUniform` to our sum!
            have htvd_eq : FinDist.tvd (strongExtDist μQ ExtQ) FinDist.univUniform =
                (1 / μY.event P_good) * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)|) := by
              unfold FinDist.tvd strongExtDist
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              have hprob_ro : ∀ r o,
                  (((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) =
                  (1 / (Fintype.card SeedR : ℝ)) *
                    (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) := by
                intro r o
                have hL1 : (((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) =
                    ∑ q : QState, if ExtQ r q = o then (1 / (Fintype.card SeedR : ℝ)) * μQ.prob q else 0 := by
                  unfold FinDist.map FinDist.prod FinDist.univUniform; dsimp only
                  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single r]
                  · refine Finset.sum_congr rfl (fun q _ => by simp)
                  · intro r' _ hr'; refine Finset.sum_eq_zero (fun _ _ => by simp [hr'])
                  · intro hm; exact absurd (Finset.mem_univ r) hm
                have hQ_prob : ∀ q : QState, μQ.prob q =
                    ∑ y : β, if qBob τ₀ y = q ∧ P_good y then μY.prob y / μY.event P_good else 0 := by
                  intro q; unfold μQ FinDist.map condPredDist; dsimp only
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  by_cases hq : qBob τ₀ y = q <;> by_cases hp : P_good y <;> simp [hq, hp]
                rw [hL1]
                simp_rw [hQ_prob, Finset.mul_sum]
                have hmove : ∀ q : QState,
                    (if ExtQ r q = o then
                      ∑ y : β, 1 / (Fintype.card SeedR : ℝ) *
                        (if qBob τ₀ y = q ∧ P_good y then μY.prob y / μY.event P_good else 0)
                    else 0) =
                    ∑ y : β, if ExtQ r q = o ∧ qBob τ₀ y = q ∧ P_good y then
                      1 / (Fintype.card SeedR : ℝ) * (μY.prob y / μY.event P_good) else 0 := by
                  intro q
                  by_cases ho : ExtQ r q = o
                  · rw [if_pos ho]; refine Finset.sum_congr rfl (fun y _ => ?_)
                    by_cases hqp : qBob τ₀ y = q ∧ P_good y <;> simp [ho, hqp]
                  · rw [if_neg ho]; symm; refine Finset.sum_eq_zero (fun y _ => by simp [ho])
                simp_rw [hmove]
                rw [Finset.sum_comm]
                have hR1 : (1 / (Fintype.card SeedR : ℝ)) *
                    (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) =
                    ∑ y : β, if P_good y ∧ ExtQ r (qBob τ₀ y) = o then
                      1 / (Fintype.card SeedR : ℝ) * (μY.prob y / μY.event P_good) else 0 := by
                  unfold FinDist.event
                  rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  split_ifs <;> ring
                rw [hR1]
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [Finset.sum_eq_single (qBob τ₀ y)]
                · by_cases hp : P_good y <;> by_cases ho : ExtQ r (qBob τ₀ y) = o <;> simp [hp, ho]
                · intro q _ hq; simp [Ne.symm hq]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              refine Finset.sum_congr rfl (fun r _ => ?_)
              have hcard_ro : (Fintype.card (SeedR × Out) : ℝ) =
                  (Fintype.card SeedR : ℝ) * (Fintype.card Out : ℝ) := by
                rw [Fintype.card_prod, Nat.cast_mul]
              have hinner : ∑ o : Out,
                  |(((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) -
                    (FinDist.univUniform (α := SeedR × Out)).prob (r, o)| =
                  (1 / μY.event P_good) * (1 / (Fintype.card SeedR : ℝ)) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)| := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun o _ => ?_)
                rw [hprob_ro r o]; unfold FinDist.univUniform; dsimp only; rw [hcard_ro]
                have hfac : (1 / (Fintype.card SeedR : ℝ)) *
                      (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) -
                      1 / ((Fintype.card SeedR : ℝ) * (Fintype.card Out : ℝ)) =
                    (1 / μY.event P_good) * (1 / (Fintype.card SeedR : ℝ)) *
                      (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                        μY.event P_good / (Fintype.card Out : ℝ)) := by
                  field_simp [hPg_pos.ne', hR_pos.ne', hO_pos.ne']
                rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
              rw [hinner]; ring
            rw [htvd_eq] at hExt_res
            have hmul := mul_le_mul_of_nonneg_left hExt_res hPg_pos.le
            have hlhs : μY.event P_good * ((1 / μY.event P_good) *
                ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)|)) =
                (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)| := by
              rw [← mul_assoc, mul_one_div_cancel hPg_pos.ne', one_mul]
            have hnn : 0 ≤ δ_L * μY.event (B τ₀) := mul_nonneg hδL.le hBpos.le
            linarith
      -- Combine `htri_r` and `hgood_avg`!
      have hPg_le : μY.event P_good ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
        have hPbad_nn : 0 ≤ μY.event P_bad := Finset.sum_nonneg (fun y _ => μY.nonneg y)
        rw [hsplit_all]; linarith
      calc (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, _
          ≤ (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (μY.event P_bad + (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => htri_r r)) (by positivity)
        _ = μY.event P_bad + (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
            congr 1; field_simp [hR_pos.ne']
        _ ≤ μY.event P_bad + (δ_L * μY.event (B τ₀) + εQ * μY.event P_good) := by linarith
        _ ≤ μY.event P_bad + δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
            have := mul_le_mul_of_nonneg_left hPg_le hεQ; linarith
    -- Sum `hl2_bound` over `l2 : BobLeak2`!
    have hsum_bad : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) :=
            fun ⟨h1, h2, _, h4⟩ => hy ⟨h1, h2, h4⟩
          simp [hn])
    have hsum_l2 : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) :=
            fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
          simp [hn])
    calc ∑ l2 : BobLeak2, _
        ≤ ∑ l2 : BobLeak2,
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) +
              δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) :=
          Finset.sum_le_sum (fun l2 _ => hl2_bound l2)
      _ = μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
            (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
            εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_bad,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_l2]; ring
  -- Step 6: Sum `hunif_bound` over `(τ₀, l1, g1)` weighted by `μX(A τ₀ ∧ g1)`!
  have hsum_final :
      (∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
      2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
    have hsum_g1 : ∀ τ₀ l1, ∑ g1 : AliceLeak1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) =
        μX.event (A τ₀) := by
      intro τ₀ l1; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : A τ₀ x
      · rw [Finset.sum_eq_single (gAlice1 τ₀ l1 x)]
        · simp [hx]
        · intro g1 _ hg1; simp [Ne.symm hg1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hx]
    have hsum_l1_bad : ∀ τ₀, ∑ l1 : BobLeak1, μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) =
        μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) := by
      intro τ₀; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)
      · rw [Finset.sum_eq_single (lBob1 τ₀ y)]
        · simp [hy]
        · intro l1 _ hl1; simp [Ne.symm hl1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l1 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) :=
            fun ⟨h1, _, h3⟩ => hy ⟨h1, h3⟩
          simp [hn])
    have hsum_l1 : ∀ τ₀, ∑ l1 : BobLeak1, μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) = μY.event (B τ₀) := by
      intro τ₀; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y
      · rw [Finset.sum_eq_single (lBob1 τ₀ y)]
        · simp [hy]
        · intro l1 _ hl1; simp [Ne.symm hl1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hy]
    have hsum_pT0 : ∑ τ₀ : Hist₀, μX.event (A τ₀) * μY.event (B τ₀) = 1 := by
      have h1 : ∀ τ₀, μX.event (A τ₀) * μY.event (B τ₀) = (μXY.map T₀).prob τ₀ :=
        fun τ₀ => (marginalProb_rectMap μX μY T₀ A B hAB τ₀).symm
      simp_rw [h1]; exact (μXY.map T₀).sum_eq_one
    calc ∑ τ₀, ∑ l1, ∑ g1, _
        ≤ ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
              (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) :=
          Finset.sum_le_sum (fun τ₀ _ => Finset.sum_le_sum (fun l1 _ => Finset.sum_le_sum (fun g1 _ =>
            mul_le_mul_of_nonneg_left (hunif_bound τ₀ l1 g1)
              (Finset.sum_nonneg (fun x _ => μX.nonneg x)))))
      _ = ∑ τ₀, ∑ l1, μX.event (A τ₀) *
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
              (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
          refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun l1 _ => ?_))
          rw [← Finset.sum_mul, hsum_g1 τ₀ l1]
      _ = (∑ τ₀, μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y))) +
            (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L *
              (∑ τ₀, μX.event (A τ₀) * μY.event (B τ₀)) +
            εQ * (∑ τ₀, μX.event (A τ₀) * μY.event (B τ₀)) := by
          have hinner : ∀ τ₀,
              ∑ l1 : BobLeak1, μX.event (A τ₀) *
                (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
                  (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
                  εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) =
              μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) +
                (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L *
                  (μX.event (A τ₀) * μY.event (B τ₀)) +
                εQ * (μX.event (A τ₀) * μY.event (B τ₀)) := by
            intro τ₀
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                hsum_l1_bad τ₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum, hsum_l1 τ₀]
            ring
          simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
          rw [hsum_pT0, mul_one, mul_one]; linarith
  linarith

end Erdos78CZ16

end

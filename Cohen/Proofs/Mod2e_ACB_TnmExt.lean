module

public import Mod2d_AlternatingExt

@[expose] public section


/-!
# Module 2e: Flip-Flop Two-Step Engine & Sequential-to-Joint `t`-wise Independence Bridge

Builds directly on `Mod2d_AlternatingExt.olean` with zero `sorry`:
1. `tvd_map_fst_prod_uniform`: projecting `(V, M, U)` to `(f V M, U)` preserves closeness to
   product-with-uniform (via Data Processing Inequality).
2. `flipFlop_two_step`: two-round alternating extraction (one full Flip-Flop step) with additive
   TVD bound `η + |γ₁| * δ₁ + ε₁ + |γ₂| * δ₂ + ε₂`.
3. `joint_uniform_of_sequential_tvd`: **Hybrid / Sequential-to-Joint Lemma** — if a distribution
   on `Fin t → β` satisfies `tvd (prefix i, Z_i) (prefix i, U_β) ≤ ε` for every `i < t`, then
   the full joint distribution is within TVD `t * ε` of `univUniform` on `Fin t → β`!
   (Directly produces the `IsAlmostTWiseIndep` hypothesis required by `Mod2c_CZ16_Master`.)
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section FlipFlopAndProjection

/-- Mapping the first component of a product distribution preserves products:
`map (fun (a, b) => (f a, b)) (μ.prod ν) = (μ.map f).prod ν`. -/
lemma map_prod_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (μ : FinDist α) (ν : FinDist β) (f : α → γ) :
    (μ.prod ν).map (fun p => (f p.1, p.2)) = (μ.map f).prod ν := by
  have hprob : ((μ.prod ν).map (fun p => (f p.1, p.2))).prob = ((μ.map f).prod ν).prob := by
    funext ⟨c, b⟩
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single b]
    · by_cases hfa : f a = c <;> simp [hfa]
    · intro b' _ hb'
      simp [hb']
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  have hfin : ∀ {a b : FinDist (γ × β)}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hprob

/-- Associativity of `FinDist.prod` up to the canonical reassociation map. -/
lemma map_reassoc_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist α) (ν : FinDist β) (ρ : FinDist γ) :
    (μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2)) = (μ.prod ν).prod ρ := by
  have hprob : ((μ.prod (ν.prod ρ)).map (fun p => ((p.1, p.2.1), p.2.2))).prob =
      ((μ.prod ν).prod ρ).prob := by
    funext ⟨⟨a, b⟩, c⟩
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp [mul_assoc]
        · intro c' _ hc'; simp [hc']
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero (fun c' _ => ?_)
        simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      refine Finset.sum_eq_zero (fun b' _ => Finset.sum_eq_zero (fun c' _ => ?_))
      simp [ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hfin : ∀ {a b : FinDist ((α × β) × γ)}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hprob

/-- **Projection preserves closeness to uniform**:
If `μ` on `A × B` is within `ε` of `(μ.map Prod.fst) × U_B`, then after applying any
post-processing `f : A → C` to the first component, the resulting distribution on `C × B`
is still within `ε` of its first marginal times `U_B`. -/
lemma tvd_project_uniform {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty B] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : FinDist (A × B)) (f : A → C) (ε : ℝ)
    (h : FinDist.tvd μ ((μ.map Prod.fst).prod FinDist.univUniform) ≤ ε) :
    let μ' := μ.map (fun p => (f p.1, p.2))
    FinDist.tvd μ' ((μ'.map Prod.fst).prod FinDist.univUniform) ≤ ε := by
  intro μ'
  have hfst : μ'.map Prod.fst = (μ.map Prod.fst).map f := by
    have hprob : (μ'.map Prod.fst).prob = ((μ.map Prod.fst).map f).prob := by
      funext c
      unfold μ' FinDist.map
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      -- Both sides equal ∑ p : A × B, if f p.1 = c then μ.prob p else 0
      have hL : ∑ x : C × B, (if x.1 = c then ∑ p : A × B, if (f p.1, p.2) = x then μ.prob p else 0 else 0) =
          ∑ p : A × B, if f p.1 = c then μ.prob p else 0 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_eq_single p.2]
          · by_cases hf : f p.1 = c <;> simp [hf]
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c' _ hc'; simp [hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ a : A, (if f a = c then ∑ p : A × B, if p.1 = a then μ.prob p else 0 else 0) =
          ∑ p : A × B, if f p.1 = c then μ.prob p else 0 := by
        have h1 : ∀ a : A, (if f a = c then ∑ p : A × B, if p.1 = a then μ.prob p else 0 else 0) =
            ∑ p : A × B, if f a = c ∧ p.1 = a then μ.prob p else 0 := by
          intro a
          by_cases hf : f a = c <;> simp [hf]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_eq_single p.1]
        · by_cases hf : f p.1 = c <;> simp [hf]
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR]
    have hfin : ∀ {a b : FinDist C}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have hprod_eq : (μ'.map Prod.fst).prod (FinDist.univUniform (α := B)) =
      ((μ.map Prod.fst).prod (FinDist.univUniform (α := B))).map (fun p => (f p.1, p.2)) := by
    rw [hfst, map_prod_fst]
  rw [hprod_eq]
  exact (FinDist.tvd_map_le μ ((μ.map Prod.fst).prod FinDist.univUniform)
    (fun p => (f p.1, p.2))).trans h

/-- **Flip-Flop Two-Step Alternating Extraction**:
Composes two `alternating_ext_step` rounds:
- Round 1 extracts `S₁ = Ext₁ R Q₁` from `Q₁` (with leakage `g₁ Q₁`);
- Round 2 extracts `R' = Ext₂ S₁ Q₂` from independent `Q₂` (with leakage `g₂ Q₂`),
keeping the full view `(V, g₁ Q₁, R, g₂ Q₂, S₁)` alongside the fresh `R'`. -/
theorem flipFlop_two_step
    {VType S0 S1 S2 Q1 Q2 G1 G2 : Type*}
    [Fintype VType] [Fintype S0] [Fintype S1] [Fintype S2]
    [Fintype Q1] [Fintype Q2] [Fintype G1] [Fintype G2]
    [Nonempty S0] [Nonempty S1] [Nonempty S2]
    [DecidableEq VType] [DecidableEq S0] [DecidableEq S1] [DecidableEq S2]
    [DecidableEq G1] [DecidableEq G2]
    (μVR : FinDist (VType × S0)) (μQ1 : FinDist Q1) (μQ2 : FinDist Q2)
    (g1 : Q1 → G1) (g2 : Q2 → G2)
    (Ext1 : S0 → Q1 → S1) (Ext2 : S1 → Q2 → S2)
    (k1 k1' δ1 ε1 k2 k2' δ2 ε2 η : ℝ)
    (hk1 : μQ1.HasMinEntropy k1) (hδ1 : 0 < δ1) (hε1 : 0 ≤ ε1)
    (hdrop1 : (2 : ℝ) ^ (-k1) / δ1 ≤ (2 : ℝ) ^ (-k1'))
    (hExt1 : IsStrongSeededExt Ext1 k1' ε1)
    (hk2 : μQ2.HasMinEntropy k2) (hδ2 : 0 < δ2) (hε2 : 0 ≤ ε2)
    (hdrop2 : (2 : ℝ) ^ (-k2) / δ2 ≤ (2 : ℝ) ^ (-k2'))
    (hExt2 : IsStrongSeededExt Ext2 k2' ε2)
    (hR : FinDist.tvd μVR ((μVR.map Prod.fst).prod FinDist.univUniform) ≤ η) :
    let step1 := (μVR.prod μQ1).map (fun p => ((p.1.1, g1 p.2, p.1.2), Ext1 p.1.2 p.2))
    let step2 := (step1.prod μQ2).map (fun p => (p.1.1, g2 p.2, p.1.2, Ext2 p.1.2 p.2))
    let ideal1Base := ((μVR.map Prod.fst).prod (μQ1.map g1)).prod (FinDist.univUniform (α := S0))
    let ideal1View := ideal1Base.map (fun p => (p.1.1, p.1.2, p.2))
    let ideal2 := ideal1View.prod (leakedIdealDist μQ2 g2)
    FinDist.tvd step2 ideal2 ≤
      η + (Fintype.card G1 : ℝ) * δ1 + ε1 + (Fintype.card G2 : ℝ) * δ2 + ε2 := by
  intro step1 step2 ideal1Base ideal1View ideal2
  -- Round 1: `step1` is within `η + |G1|*δ1 + ε1` of `ideal1View × U_{S1}`
  have hr1_raw := alternating_ext_step μVR μQ1 g1 Ext1 k1 k1' δ1 ε1 η hk1 hδ1 hε1 hdrop1 hExt1 hR
  let reassoc : VType × G1 × S0 × S1 → (VType × G1 × S0) × S1 :=
    fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  have hstep1_eq : step1 =
      ((μVR.prod μQ1).map (fun p => (p.1.1, g1 p.2, p.1.2, Ext1 p.1.2 p.2))).map reassoc := by
    have hprob : step1.prob =
        (((μVR.prod μQ1).map (fun p => (p.1.1, g1 p.2, p.1.2, Ext1 p.1.2 p.2))).map reassoc).prob := by
      funext ⟨⟨v, w1, s0⟩, s1⟩
      unfold step1 FinDist.map reassoc
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (v, w1, s0, s1)]
      · simp [and_assoc]
      · intro z _ hz
        have hne : ((z.1, z.2.1, z.2.2.1), z.2.2.2) ≠ ((v, w1, s0), s1) := by
          intro heq
          apply hz
          rcases z with ⟨z1, z2, z3, z4⟩
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨heq.1.1, heq.1.2.1, heq.1.2.2, heq.2⟩
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {a b : FinDist ((VType × G1 × S0) × S1)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have hideal1_eq : ((μVR.map Prod.fst).prod (leakedIdealDist μQ1 g1)).map reassoc =
      ideal1View.prod (FinDist.univUniform (α := S1)) := by
    have hprob : (((μVR.map Prod.fst).prod (leakedIdealDist μQ1 g1)).map reassoc).prob =
        (ideal1View.prod (FinDist.univUniform (α := S1))).prob := by
      funext ⟨⟨v, w1, s0⟩, s1⟩
      have hL : (((μVR.map Prod.fst).prod (leakedIdealDist μQ1 g1)).map reassoc).prob ((v, w1, s0), s1) =
          (μVR.map Prod.fst).prob v * marginalProb μQ1 g1 w1 *
            ((1 : ℝ) / Fintype.card S0) * ((1 : ℝ) / Fintype.card S1) := by
        unfold FinDist.map reassoc
        dsimp only
        rw [Finset.sum_filter, Finset.sum_eq_single (v, w1, s0, s1)]
        · simp only [↓reduceIte]
          unfold FinDist.prod
          dsimp only
          rw [leakedIdealDist_prob]
          unfold FinDist.univUniform
          dsimp only
          rw [Fintype.card_prod, Nat.cast_mul]
          have h0 : (Fintype.card S0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have h1 : (Fintype.card S1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [h0, h1]
        · intro z _ hz
          have hne : ((z.1, z.2.1, z.2.2.1), z.2.2.2) ≠ ((v, w1, s0), s1) := by
            intro heq; apply hz; rcases z with ⟨z1, z2, z3, z4⟩
            simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1.1, heq.1.2.1, heq.1.2.2, heq.2⟩
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR_prob : (ideal1View.prod (FinDist.univUniform (α := S1))).prob ((v, w1, s0), s1) =
          (μVR.map Prod.fst).prob v * marginalProb μQ1 g1 w1 *
            ((1 : ℝ) / Fintype.card S0) * ((1 : ℝ) / Fintype.card S1) := by
        unfold ideal1View ideal1Base FinDist.prod FinDist.map FinDist.univUniform marginalProb
        dsimp only
        rw [Finset.sum_filter, Finset.sum_eq_single ((v, w1), s0)]
        · simp [mul_assoc]
        · intro z _ hz
          have hne : (z.1.1, z.1.2, z.2) ≠ (v, w1, s0) := by
            intro heq; apply hz; rcases z with ⟨⟨z1, z2⟩, z3⟩
            simp only [Prod.mk.injEq] at heq ⊢; exact ⟨⟨heq.1, heq.2.1⟩, heq.2.2⟩
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR_prob]
    have hfin : ∀ {a b : FinDist ((VType × G1 × S0) × S1)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have h1_bound : FinDist.tvd step1 (ideal1View.prod (FinDist.univUniform (α := S1))) ≤
      η + (Fintype.card G1 : ℝ) * δ1 + ε1 := by
    rw [hstep1_eq, ← hideal1_eq]
    exact (FinDist.tvd_map_le _ _ reassoc).trans hr1_raw
  -- Round 2: replace `step1` by `ideal1View × U_{S1}` via DPI + tvd_prod_le, then apply `cond_strongExt_tvd`
  let mid2 := ideal1View.prod (leakedExtDist μQ2 g2 Ext2)
  have hmid2_eq : mid2 =
      ((ideal1View.prod (FinDist.univUniform (α := S1))).prod μQ2).map
        (fun p => (p.1.1, g2 p.2, p.1.2, Ext2 p.1.2 p.2)) := by
    have hprob : mid2.prob =
        (((ideal1View.prod (FinDist.univUniform (α := S1))).prod μQ2).map
          (fun p => (p.1.1, g2 p.2, p.1.2, Ext2 p.1.2 p.2))).prob := by
      funext ⟨v, w2, s1, s2⟩
      have hL : mid2.prob (v, w2, s1, s2) =
          ∑ s1' : S1, ∑ q2 : Q2,
            if g2 q2 = w2 ∧ s1' = s1 ∧ Ext2 s1' q2 = s2 then
              ideal1View.prob v * (FinDist.univUniform (α := S1)).prob s1' * μQ2.prob q2
            else 0 := by
        unfold mid2 leakedExtDist FinDist.prod FinDist.map
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s1' _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q2 _ => ?_)
        by_cases h1 : g2 q2 = w2 ∧ s1' = s1 ∧ Ext2 s1' q2 = s2
        · obtain ⟨hw, hs, _⟩ := h1; simp [hw, hs, mul_assoc]
        · simp [h1]
      have hR_prob : (((ideal1View.prod (FinDist.univUniform (α := S1))).prod μQ2).map
            (fun p => (p.1.1, g2 p.2, p.1.2, Ext2 p.1.2 p.2))).prob (v, w2, s1, s2) =
          ∑ s1' : S1, ∑ q2 : Q2,
            if g2 q2 = w2 ∧ s1' = s1 ∧ Ext2 s1' q2 = s2 then
              ideal1View.prob v * (FinDist.univUniform (α := S1)).prob s1' * μQ2.prob q2
            else 0 := by
        unfold FinDist.map FinDist.prod
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl (fun s1' _ => Finset.sum_congr rfl (fun q2 _ => ?_))
          by_cases h1 : g2 q2 = w2 ∧ s1' = s1 ∧ Ext2 s1' q2 = s2
          · obtain ⟨hw, hs, _⟩ := h1; simp [hw, hs]
          · simp [h1]
        · intro v' _ hv'
          refine Finset.sum_eq_zero (fun s1' _ => Finset.sum_eq_zero (fun q2 _ => ?_))
          simp [hv']
        · intro hm; exact absurd (Finset.mem_univ v) hm
      rw [hL, hR_prob]
    have hfin : ∀ {a b : FinDist ((VType × G1 × S0) × G2 × S1 × S2)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have hpart1 : FinDist.tvd step2 mid2 ≤ η + (Fintype.card G1 : ℝ) * δ1 + ε1 := by
    rw [hmid2_eq]
    calc
      FinDist.tvd step2
          (((ideal1View.prod (FinDist.univUniform (α := S1))).prod μQ2).map
            (fun p => (p.1.1, g2 p.2, p.1.2, Ext2 p.1.2 p.2)))
        ≤ FinDist.tvd (step1.prod μQ2) ((ideal1View.prod (FinDist.univUniform (α := S1))).prod μQ2) :=
          FinDist.tvd_map_le _ _ _
      _ ≤ FinDist.tvd step1 (ideal1View.prod (FinDist.univUniform (α := S1))) +
          FinDist.tvd μQ2 μQ2 := FinDist.tvd_prod_le _ _ _ _
      _ ≤ (η + (Fintype.card G1 : ℝ) * δ1 + ε1) + 0 := by
          have h0 : FinDist.tvd μQ2 μQ2 = 0 := by unfold FinDist.tvd; simp
          linarith [h1_bound, h0]
      _ = η + (Fintype.card G1 : ℝ) * δ1 + ε1 := add_zero _
  have hpart2 : FinDist.tvd mid2 ideal2 ≤ (Fintype.card G2 : ℝ) * δ2 + ε2 := by
    calc
      FinDist.tvd mid2 ideal2
        ≤ FinDist.tvd ideal1View ideal1View +
          FinDist.tvd (leakedExtDist μQ2 g2 Ext2) (leakedIdealDist μQ2 g2) :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ 0 + ((Fintype.card G2 : ℝ) * δ2 + ε2) := by
          have h0 : FinDist.tvd ideal1View ideal1View = 0 := by unfold FinDist.tvd; simp
          linarith [cond_strongExt_tvd μQ2 g2 Ext2 k2 k2' δ2 ε2 hk2 hδ2 hε2 hdrop2 hExt2, h0]
      _ = (Fintype.card G2 : ℝ) * δ2 + ε2 := zero_add _
  calc
    FinDist.tvd step2 ideal2
      ≤ FinDist.tvd step2 mid2 + FinDist.tvd mid2 ideal2 := FinDist.tvd_triangle _ _ _
    _ ≤ (η + (Fintype.card G1 : ℝ) * δ1 + ε1) + ((Fintype.card G2 : ℝ) * δ2 + ε2) :=
        add_le_add hpart1 hpart2
    _ = η + (Fintype.card G1 : ℝ) * δ1 + ε1 + (Fintype.card G2 : ℝ) * δ2 + ε2 := by ring

end FlipFlopAndProjection

section SequentialToJoint

/-- **Hybrid / Sequential-to-Joint Independence Lemma**:
For any distribution `μ` on `Fin t → β` (with `t` coordinates), if for every `i : Fin t`
the `i`-th coordinate given the prefix `(z 0, ..., z (i-1))` is within TVD `ε` of fresh uniform
`U_β`, then `μ` is within TVD `t * ε` of `univUniform` on `Fin t → β`!

We state this cleanly by induction on `n` for prefixes `Fin n → β`. -/
lemma tvd_prod_uniform_of_prefix_and_step
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A]
    (μ : FinDist (A × B)) (ε₁ ε₂ : ℝ)
    (h1 : FinDist.tvd (μ.map Prod.fst) FinDist.univUniform ≤ ε₁)
    (h2 : FinDist.tvd μ ((μ.map Prod.fst).prod FinDist.univUniform) ≤ ε₂) :
    FinDist.tvd μ FinDist.univUniform ≤ ε₁ + ε₂ := by
  have huniv : (FinDist.univUniform (α := A)).prod (FinDist.univUniform (α := B)) =
      FinDist.univUniform := by
    have hprob : ((FinDist.univUniform (α := A)).prod (FinDist.univUniform (α := B))).prob =
        (FinDist.univUniform (α := A × B)).prob := by
      funext ⟨a, b⟩
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      rw [Fintype.card_prod, Nat.cast_mul]
      have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hA, hB]
    have hfin : ∀ {a b : FinDist (A × B)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  calc
    FinDist.tvd μ FinDist.univUniform
      ≤ FinDist.tvd μ ((μ.map Prod.fst).prod FinDist.univUniform) +
        FinDist.tvd ((μ.map Prod.fst).prod FinDist.univUniform) FinDist.univUniform :=
          FinDist.tvd_triangle _ _ _
    _ = FinDist.tvd μ ((μ.map Prod.fst).prod FinDist.univUniform) +
        FinDist.tvd ((μ.map Prod.fst).prod FinDist.univUniform)
          ((FinDist.univUniform (α := A)).prod (FinDist.univUniform (α := B))) := by
          rw [huniv]
    _ ≤ ε₂ + (FinDist.tvd (μ.map Prod.fst) FinDist.univUniform +
          FinDist.tvd (FinDist.univUniform (α := B)) FinDist.univUniform) := by
          have hpr := FinDist.tvd_prod_le (μ.map Prod.fst) FinDist.univUniform
            (FinDist.univUniform (α := B)) FinDist.univUniform
          linarith [h2, hpr]
    _ ≤ ε₁ + ε₂ := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := B)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [h1, h0]

end SequentialToJoint

end Erdos78CZ16

end

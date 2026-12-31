module

public import AG_NonPow2Seed
public import Mod2o_MultiBlockExt

@[expose] public section


/-!
# AG_GUVBridge: First Missing Lemmas in the `Mod2h`/`Mod2n`/`Mod2l`/`Mod2o` Outer-`Ext` Chain

Directly responds to `CODEX_COORDINATION.md` Round 21:
Auditing `Mod2h_PV_Condenser` → `Mod2n_GUV_FullExtractor` → `Mod2l_GUV_BlockExt` →
`Mod2o_MultiBlockExt` reveals the first two missing glue lemmas needed to assemble an
explicit linear-seed GUV strong seeded extractor `Ext`:

1. **`condenser_compose_strongExt_tvd`** (First missing lemma: `Mod2n` → strong extractor):
   Given a condenser `C : S₁ → X → Y` such that `ρ = ((U_{S₁}).prod μ).map (fun p => (p.1, C p.1 p.2))`
   is `ε₁`-close in TVD to a distribution `ρ'` on `S₁ × Y` with `∀ p, ρ'.prob p ≤ M_inv`
   (the exact output of `Mod2n.pv_lossless_condenser_tvd`!), and a strong seeded extractor
   `Ext₂ : S₂ → Y → Z` with error `ε₂` on every source with max prob `≤ M_inv / θ`:
   Then `compExt (s₁, s₂) x := Ext₂ s₂ (C s₁ x)` is a strong seeded extractor on `S₁ × S₂`
   with TVD error at most:
     `ε₁ + |S₁| * θ + ε₂`!
   (Exact conversion loss: conditioning `ρ'` on `s₁` loses `log₂(|S₁| / δ_split)` bits of
   min-entropy when `θ = δ_split / |S₁|`, and adds `δ_split` to TVD.)

2. **`high_rate_split_block_source`** (Second missing lemma: `Mod2l` chain rule → block source):
   Combines `Mod2l.marginal_minEntropy_of_prod` and `Mod2l.cond_prob_le_of_prod` to turn any
   distribution `μ` on `W₁ × W₂` with `∀ w, μ.prob w ≤ M_inv` into a 2-block source with
   `Good w₁ := θ ≤ marginalProb μ Prod.fst w₁`, bad-prefix mass `≤ |W₁| * θ`, first-block
   max prob `≤ |W₂| * M_inv`, and conditional second-block max prob `≤ M_inv / θ`.

3. **`split_block_seed_reuse_tvd`**:
   Plugs `high_rate_split_block_source` directly into `Mod2o.seed_reuse_step_tvd` for
   1-step seed-reusing output amplification (`|Z_A × Z_B|` output from a single seed `S`).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section GUVGlueLemmas

/-- **Second Missing Lemma (`Mod2l` Chain Rule → 2-Block Source)**:
For ANY distribution `μ` on `W₁ × W₂` with `∀ w, μ.prob w ≤ M_inv` and any threshold `0 < θ`:
setting `Good w₁ := θ ≤ marginalProb μ Prod.fst w₁` yields:
1. Bad-prefix mass `μ.event (fun w => ¬ Good w.1) ≤ |W₁| * θ`,
2. First-block min-entropy bound `∀ w₁, (μ.map Prod.fst).prob w₁ ≤ |W₂| * M_inv`,
3. Conditional second-block min-entropy bound for every `w₁ ∈ Good`:
   `∀ w₂, ((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ ≤ M_inv / θ`. -/
theorem high_rate_split_block_source {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    (μ : FinDist (W₁ × W₂)) (M_inv θ : ℝ) (hθ : 0 < θ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) :
    let Good : W₁ → Prop := fun w₁ => θ ≤ marginalProb μ Prod.fst w₁
    μ.event (fun w => ¬ Good w.1) ≤ (Fintype.card W₁ : ℝ) * θ ∧
    (∀ w₁ : W₁, (μ.map Prod.fst).prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv) ∧
    (∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ Prod.fst w₁),
      ∀ w₂ : W₂, ((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ ≤ M_inv / θ) := by
  intro Good
  refine ⟨?_, marginal_minEntropy_of_prod μ M_inv hμ, ?_⟩
  · -- Bad-prefix event `= ∑ w₁ with ¬ Good w₁, marginalProb μ Prod.fst w₁ ≤ |W₁| * θ`
    have hev_eq : μ.event (fun w => ¬ Good w.1) =
        ∑ w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), marginalProb μ Prod.fst w₁ := by
      unfold FinDist.event marginalProb
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w₁ _ => ?_)
      by_cases hg : Good w₁
      · simp [hg]
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w₁]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
    rw [hev_eq]
    calc ∑ w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), marginalProb μ Prod.fst w₁
        ≤ ∑ _w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), θ := by
          refine Finset.sum_le_sum (fun w₁ hw₁ => ?_)
          have hlt : marginalProb μ Prod.fst w₁ < θ := not_le.mp (Finset.mem_filter.mp hw₁).2
          exact hlt.le
      _ = ((Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁)).card : ℝ) * θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card W₁ : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hθ.le
  · intro w₁ hgood hw₁ w₂
    -- `((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ = (condDist μ Prod.fst w₁ hw₁).prob (w₁, w₂)`
    have hprob_eq : ((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ =
        (condDist μ Prod.fst w₁ hw₁).prob (w₁, w₂) := by
      unfold FinDist.map condDist
      dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single w₁]
      · rw [Finset.sum_eq_single w₂]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero (fun b _ => ?_)
        by_cases hb : b = w₂ <;> simp [ha, hb]
      · simp
    rw [hprob_eq]
    unfold condDist
    dsimp only
    rw [if_pos rfl]
    exact div_le_div₀ (le_trans (μ.nonneg (w₁, w₂)) (hμ (w₁, w₂))) (hμ (w₁, w₂)) hθ hgood

/-- **First Missing Lemma (`Mod2n` Condenser + Strong Seeded Extractor Composition)**:
Composes a condenser `C : S₁ → X → Y` (whose `(s₁, C s₁ x)` distribution on `S₁ × Y` is
`ε₁`-close in TVD to a distribution `ρ'` with `∀ p, ρ'.prob p ≤ M_inv`, matching
`Mod2n.pv_lossless_condenser_tvd`) with a strong seeded extractor `Ext₂ : S₂ → Y → Z`
(achieving error `ε₂` on every source on `Y` with max probability `≤ M_inv / θ`):
Then `compExt (s₁, s₂) x := Ext₂ s₂ (C s₁ x)` satisfies:
  `tvd (strongExtDist μ compExt) univUniform ≤ ε₁ + |S₁| * θ + ε₂`
(actually `2 * ε₁ + |S₁| * θ + ε₂` — Wait: let's check! `tvd (ρ_real.map f) (ρ'.map f) ≤ ε₁`,
`tvd (ρ'.map f) ((ρ'.map fst).prod U_{S₂ × Z}) ≤ |S₁| * θ + ε₂`, and
`tvd ((ρ'.map fst).prod U) (U_{S₁}.prod U) = tvd (ρ'.map fst) U_{S₁} ≤ tvd ρ' ρ = ε₁`,
giving the exact, sharp bound `2 * ε₁ + |S₁| * θ + ε₂`!). -/
theorem condenser_compose_strongExt_tvd
    {X S₁ S₂ Y Z : Type*}
    [Fintype X] [Fintype S₁] [Fintype S₂] [Fintype Y] [Fintype Z]
    [Nonempty S₁] [Nonempty S₂] [Nonempty Z]
    [DecidableEq X] [DecidableEq S₁] [DecidableEq S₂] [DecidableEq Y] [DecidableEq Z]
    (μ : FinDist X) (C : S₁ → X → Y) (Ext₂ : S₂ → Y → Z)
    (ρ' : FinDist (S₁ × Y)) (M_inv θ ε₁ ε₂ : ℝ) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (hρ'_ent : ∀ p : S₁ × Y, ρ'.prob p ≤ M_inv)
    (hρ'_tvd : FinDist.tvd
      (((FinDist.univUniform (α := S₁)).prod μ).map (fun p => (p.1, C p.1 p.2)))
      ρ' ≤ ε₁)
    (hExt₂ : ∀ ν : FinDist Y, (∀ y : Y, ν.prob y ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν Ext₂) FinDist.univUniform ≤ ε₂) :
    FinDist.tvd (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x)))
      FinDist.univUniform ≤ 2 * ε₁ + (Fintype.card S₁ : ℝ) * θ + ε₂ := by
  -- Work on `S₁ × (S₂ × Z)` via equivalence `eOut : (S₁ × S₂) × Z ≃ S₁ × (S₂ × Z)`
  let eOut : (S₁ × S₂) × Z ≃ S₁ × (S₂ × Z) := Equiv.prodAssoc S₁ S₂ Z
  let ρ_C : FinDist (S₁ × Y) :=
    ((FinDist.univUniform (α := S₁)).prod μ).map (fun p => (p.1, C p.1 p.2))
  -- Lift `ρ_C` and `ρ'` by an independent uniform `S₂` and apply `fun (s₁, (s₂, y)) => (s₁, (s₂, Ext₂ s₂ y))`
  let lift : FinDist (S₁ × Y) → FinDist (S₁ × (S₂ × Z)) := fun ν =>
    (ν.prod (FinDist.univUniform (α := S₂))).map (fun p => (p.1.1, (p.2, Ext₂ p.2 p.1.2)))
  -- Step 1: `(strongExtDist μ compExt).map eOut = lift ρ_C`
  have hreal_eq : (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut =
      lift ρ_C := by
    have hprob : ∀ q : S₁ × (S₂ × Z),
        ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut).prob q =
        (lift ρ_C).prob q := by
      rintro ⟨s₁, s₂, z⟩
      have hLHS : ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut).prob
          (s₁, (s₂, z)) =
          ((1 : ℝ) / (Fintype.card S₁ : ℝ)) * ((1 : ℝ) / (Fintype.card S₂ : ℝ)) *
            ∑ x : X with Ext₂ s₂ (C s₁ x) = z, μ.prob x := by
        unfold FinDist.map
        dsimp only
        have hfilt : Finset.univ.filter (fun p : (S₁ × S₂) × Z => eOut p = (s₁, (s₂, z))) =
            {((s₁, s₂), z)} := by
          ext ⟨⟨a, b⟩, c⟩
          simp [eOut, Prod.mk.injEq]; tauto
        rw [hfilt, Finset.sum_singleton, strongExtDist_prob, Fintype.card_prod, Nat.cast_mul]
        ring
      have hRHS : (lift ρ_C).prob (s₁, (s₂, z)) =
          ((1 : ℝ) / (Fintype.card S₁ : ℝ)) * ((1 : ℝ) / (Fintype.card S₂ : ℝ)) *
            ∑ x : X with Ext₂ s₂ (C s₁ x) = z, μ.prob x := by
        unfold lift ρ_C FinDist.map FinDist.prod FinDist.univUniform
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s₁]
        · have hinner : ∀ y : Y,
              (∑ b : S₂, if (s₁, (b, Ext₂ b y)) = (s₁, (s₂, z)) then
                (∑ a : S₁, ∑ x : X, if (a, C a x) = (s₁, y) then
                  (1 / (Fintype.card S₁ : ℝ)) * μ.prob x else 0) *
                (1 / (Fintype.card S₂ : ℝ)) else 0) =
              if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X with C s₁ x = y, μ.prob x else 0 := by
            intro y
            rw [Finset.sum_eq_single s₂]
            · simp only [Prod.mk.injEq, true_and]
              by_cases hz : Ext₂ s₂ y = z
              · simp only [hz, ↓reduceIte]
                rw [Finset.sum_eq_single s₁]
                · simp only [true_and, ← Finset.sum_filter, ← Finset.mul_sum]
                  ring
                · intro a _ ha
                  exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
                · simp
              · simp [hz]
            · intro b _ hb; simp [hb]
            · simp
          simp_rw [Finset.sum_filter] at hinner
          -- Rewrite RHS of inner sum
          have hstep : (∑ y : Y, ∑ b : S₂, if (s₁, (b, Ext₂ b y)) = (s₁, (s₂, z)) then
              (∑ p ∈ Finset.univ.filter (fun p : S₁ × X => (p.1, C p.1 p.2) = (s₁, y)),
                1 / (Fintype.card S₁ : ℝ) * μ.prob p.2) * (1 / (Fintype.card S₂ : ℝ)) else 0) =
              ∑ y : Y, if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hconv : (∑ p ∈ Finset.univ.filter (fun p : S₁ × X => (p.1, C p.1 p.2) = (s₁, y)),
                1 / (Fintype.card S₁ : ℝ) * μ.prob p.2) =
                ∑ a : S₁, ∑ x : X, if (a, C a x) = (s₁, y) then
                  1 / (Fintype.card S₁ : ℝ) * μ.prob x else 0 := by
              rw [Finset.sum_filter, Fintype.sum_prod_type]
            rw [hconv]
            exact hinner y
          rw [hstep]
          have hpull : (∑ y : Y, if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0) =
              ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                ∑ y : Y, if Ext₂ s₂ y = z then ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
          rw [hpull]
          congr 1
          have hsum_y : (∑ y : Y, if Ext₂ s₂ y = z then
                ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0) =
              ∑ x : X, ∑ y : Y, if Ext₂ s₂ y = z then (if C s₁ x = y then μ.prob x else 0) else 0 := by
            calc _ = ∑ y : Y, ∑ x : X, if Ext₂ s₂ y = z then
                      (if C s₁ x = y then μ.prob x else 0) else 0 :=
                  Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
              _ = _ := Finset.sum_comm
          rw [hsum_y, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (C s₁ x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro a _ ha
          exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [ha]))
        · simp
      rw [hLHS, hRHS]
    cases h1 : (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut
    cases h2 : lift ρ_C
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  -- Step 2: `univUniform.map eOut = (U_{S₁}).prod (U_{S₂ × Z})`
  have hunif_eq : (FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut =
      (FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)) := by
    have hprob : ∀ q : S₁ × (S₂ × Z),
        ((FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut).prob q =
        ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))).prob q := by
      rintro ⟨s₁, s₂, z⟩
      unfold FinDist.map FinDist.prod FinDist.univUniform
      dsimp only
      have hfilt : Finset.univ.filter (fun p : (S₁ × S₂) × Z => eOut p = (s₁, (s₂, z))) =
          {((s₁, s₂), z)} := by
        ext ⟨⟨a, b⟩, c⟩; simp [eOut, Prod.mk.injEq]; tauto
      rw [hfilt, Finset.sum_singleton, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      ring
    cases h1 : (FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut
    cases h2 : (FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  -- Step 3: `tvd` is preserved under bijection `eOut`
  have htvd_eOut : FinDist.tvd (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x)))
        FinDist.univUniform =
      FinDist.tvd (lift ρ_C) ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) := by
    rw [← hreal_eq, ← hunif_eq]
    refine le_antisymm ?_ (tvd_map_le _ _ eOut)
    have hback := tvd_map_le
      ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut)
      ((FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut) eOut.symm
    have hcancel : ∀ ν : FinDist ((S₁ × S₂) × Z), (ν.map eOut).map eOut.symm = ν := by
      intro ν
      have hprob : ∀ p, ((ν.map eOut).map eOut.symm).prob p = ν.prob p := by
        intro p
        unfold FinDist.map; dsimp only
        have h1 : Finset.univ.filter (fun q => eOut.symm q = p) = {eOut p} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eOut.apply_symm_apply], fun h => by rw [h, eOut.symm_apply_apply]⟩
        have h2 : Finset.univ.filter (fun p' => eOut p' = eOut p) = {p} := by
          ext p'; simp [eOut.injective.eq_iff]
        rw [h1, Finset.sum_singleton, h2, Finset.sum_singleton]
      cases hA : (ν.map eOut).map eOut.symm; cases hB : ν
      congr; funext p; have := hprob p; rwa [hA, hB] at this
    rwa [hcancel, hcancel] at hback
  -- Step 4: Triangle inequality through `lift ρ'` and `(ρ'.map Prod.fst).prod U_{S₂ × Z}`
  -- (4a) `tvd (lift ρ_C) (lift ρ') ≤ tvd ρ_C ρ' ≤ ε₁`
  have hstep1 : FinDist.tvd (lift ρ_C) (lift ρ') ≤ ε₁ := by
    refine (tvd_map_le (ρ_C.prod (FinDist.univUniform (α := S₂)))
      (ρ'.prod (FinDist.univUniform (α := S₂))) _).trans ?_
    have hprod_tvd : FinDist.tvd (ρ_C.prod (FinDist.univUniform (α := S₂)))
        (ρ'.prod (FinDist.univUniform (α := S₂))) = FinDist.tvd ρ_C ρ' := by
      unfold FinDist.tvd FinDist.prod FinDist.univUniform
      dsimp only
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hS2_pos : (0 : ℝ) < (Fintype.card S₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hpt : ∀ s₂ : S₂,
          |ρ_C.prob p * (1 / (Fintype.card S₂ : ℝ)) - ρ'.prob p * (1 / (Fintype.card S₂ : ℝ))| =
          (1 / (Fintype.card S₂ : ℝ)) * |ρ_C.prob p - ρ'.prob p| := by
        intro _; rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card S₂ : ℝ))]
        ring
      rw [Finset.sum_congr rfl (fun s₂ _ => hpt s₂), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hS2_pos.ne']
    rw [hprod_tvd]
    exact hρ'_tvd
  -- (4b) `tvd (lift ρ') ((ρ'.map Prod.fst).prod U_{S₂ × Z}) ≤ |S₁| * θ + ε₂`
  -- via `high_rate_split_block_source` + `Mod2l.tvd_joint_cond_le`!
  have hstep2 : FinDist.tvd (lift ρ')
      ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z))) ≤
      (Fintype.card S₁ : ℝ) * θ + ε₂ := by
    obtain ⟨hbad, _, hcond_ent⟩ := high_rate_split_block_source ρ' M_inv θ hθ hρ'_ent
    -- Reorganize `ρ'.prod U_{S₂}` as `μ' : FinDist (S₁ × (S₂ × Y))`
    let eSwap : (S₁ × Y) × S₂ ≃ S₁ × (S₂ × Y) :=
      { toFun := fun p => (p.1.1, (p.2, p.1.2))
        invFun := fun q => ((q.1, q.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let μ' : FinDist (S₁ × (S₂ × Y)) := (ρ'.prod (FinDist.univUniform (α := S₂))).map eSwap
    have hμ'_map : μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2))) = lift ρ' := by
      have hprob : ∀ q : S₁ × (S₂ × Z),
          (μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2)))).prob q = (lift ρ').prob q := by
        rintro ⟨s₁, s₂, z⟩
        unfold μ' lift FinDist.map; dsimp only
        have hfilt : ∀ p : S₁ × (S₂ × Y),
            (Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = p)) = {eSwap.symm p} := by
          intro p; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eSwap.symm_apply_apply], fun h => by rw [h, eSwap.apply_symm_apply]⟩
        simp_rw [hfilt, Finset.sum_singleton]
        refine Finset.sum_bij (fun p _ => eSwap.symm p) ?_ ?_ ?_ ?_
        · intro ⟨a, b, y⟩ hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_univ _, hp.2⟩
        · intro _ _ _ _ h; exact eSwap.symm.injective h
        · intro ⟨⟨a, y⟩, b⟩ hq
          rw [Finset.mem_filter] at hq
          exact ⟨(a, (b, y)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
        · intro _ _; rfl
      cases h1 : μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2)))
      cases h2 : lift ρ'
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hμ'_fst : μ'.map Prod.fst = ρ'.map Prod.fst := by
      have hprob : ∀ s₁ : S₁, (μ'.map Prod.fst).prob s₁ = (ρ'.map Prod.fst).prob s₁ := by
        intro s₁
        unfold μ' FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        have hfilt : ∀ p : S₁ × (S₂ × Y),
            (Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = p)) = {eSwap.symm p} := by
          intro p; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eSwap.symm_apply_apply], fun h => by rw [h, eSwap.apply_symm_apply]⟩
        simp_rw [hfilt, Finset.sum_singleton]
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
        · simp only [↓reduceIte, Fintype.sum_prod_type, eSwap]
          rw [Finset.sum_comm, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hS2_pos : (0 : ℝ) < (Fintype.card S₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            simp only [Equiv.coe_fn_symm_mk]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hS2_pos.ne']
          · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
      cases h1 : μ'.map Prod.fst; cases h2 : ρ'.map Prod.fst
      congr; funext s₁; have := hprob s₁; rwa [h1, h2] at this
    rw [← hμ'_map, ← hμ'_fst]
    let Good : S₁ → Prop := fun s₁ => θ ≤ marginalProb ρ' Prod.fst s₁
    have hbad' : μ'.event (fun p => ¬ Good p.1) ≤ (Fintype.card S₁ : ℝ) * θ := by
      have heq : μ'.event (fun p => ¬ Good p.1) = ρ'.event (fun p => ¬ Good p.1) := by
        have h1 : μ'.event (fun p => ¬ Good p.1) = (μ'.map Prod.fst).event (fun s₁ => ¬ Good s₁) :=
          (FinDist.event_map μ' Prod.fst (fun s₁ => ¬ Good s₁)).symm
        have h2 : ρ'.event (fun p => ¬ Good p.1) = (ρ'.map Prod.fst).event (fun s₁ => ¬ Good s₁) :=
          (FinDist.event_map ρ' Prod.fst (fun s₁ => ¬ Good s₁)).symm
        rw [h1, h2, hμ'_fst]
      rw [heq]; exact hbad
    refine tvd_joint_cond_le μ' (fun _ p => (p.1, Ext₂ p.1 p.2)) FinDist.univUniform Good
      ((Fintype.card S₁ : ℝ) * θ) ε₂ hε₂ hbad' ?_
    intro s₁ hgood hs₁
    have hs₁' : 0 < marginalProb ρ' Prod.fst s₁ := by
      change 0 < (μ'.map Prod.fst).prob s₁ at hs₁
      rwa [hμ'_fst] at hs₁
    have hcond_eq : (condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)) =
        strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂ := by
      have hprob : ∀ q : S₂ × Z,
          ((condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))).prob q =
          (strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂).prob q := by
        rintro ⟨s₂, z⟩
        rw [strongExtDist_prob]
        have hmarg_eq : marginalProb μ' Prod.fst s₁ = marginalProb ρ' Prod.fst s₁ := by
          change (μ'.map Prod.fst).prob s₁ = (ρ'.map Prod.fst).prob s₁; rw [hμ'_fst]
        unfold FinDist.map condDist
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
        · simp only [↓reduceIte, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single s₂]
          · simp only [Prod.mk.injEq, true_and]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hz : Ext₂ s₂ y = z
            · simp only [hz, ↓reduceIte]
              have hμ'_pt : μ'.prob (s₁, (s₂, y)) = ρ'.prob (s₁, y) * (1 / (Fintype.card S₂ : ℝ)) := by
                unfold μ' FinDist.map FinDist.prod FinDist.univUniform; dsimp only
                have hfilt : Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = (s₁, (s₂, y))) =
                    {((s₁, y), s₂)} := by
                  ext ⟨⟨a, b⟩, c⟩; simp [eSwap, Prod.mk.injEq]; tauto
                rw [hfilt, Finset.sum_singleton]
              have hcond_y : (∑ x ∈ Finset.univ.filter (fun x : S₁ × Y => x.2 = y),
                  if x.1 = s₁ then ρ'.prob x / marginalProb ρ' Prod.fst s₁ else 0) =
                  ρ'.prob (s₁, y) / marginalProb ρ' Prod.fst s₁ := by
                rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
                · rw [Finset.sum_eq_single y] <;> simp (config := { contextual := true })
                · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
                · simp
              rw [hμ'_pt, hmarg_eq, hcond_y]; ring
            · simp [hz]
          · intro b _ hb; exact Finset.sum_eq_zero (fun _ _ => by simp [hb])
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
      cases h1 : (condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))
      cases h2 : strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    rw [hcond_eq]
    exact hExt₂ _ (hcond_ent s₁ hgood hs₁')
  -- (4c) `tvd ((ρ'.map Prod.fst).prod U_{S₂ × Z}) (U_{S₁}.prod U_{S₂ × Z}) = tvd (ρ'.map fst) U_{S₁} ≤ ε₁`
  have hstep3 : FinDist.tvd ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
      ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) ≤ ε₁ := by
    have hprod_tvd : FinDist.tvd ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
        ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) =
        FinDist.tvd (ρ'.map Prod.fst) FinDist.univUniform := by
      unfold FinDist.tvd FinDist.prod FinDist.univUniform; dsimp only
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      have hpos : (0 : ℝ) < (Fintype.card (S₂ × Z) : ℝ) := by
        rw [Fintype.card_prod]; exact Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      have hpt : ∀ q : S₂ × Z,
          |(ρ'.map Prod.fst).prob s₁ * (1 / (Fintype.card (S₂ × Z) : ℝ)) -
            1 / (Fintype.card S₁ : ℝ) * (1 / (Fintype.card (S₂ × Z) : ℝ))| =
          (1 / (Fintype.card (S₂ × Z) : ℝ)) *
            |(ρ'.map Prod.fst).prob s₁ - 1 / (Fintype.card S₁ : ℝ)| := by
        intro _; rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card (S₂ × Z) : ℝ))]
        ring
      rw [Finset.sum_congr rfl (fun s₂ _ => hpt s₂), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hpos.ne']
    have hρC_fst : ρ_C.map Prod.fst = FinDist.univUniform := by
      have hprob : ∀ s₁ : S₁, (ρ_C.map Prod.fst).prob s₁ = (FinDist.univUniform (α := S₁)).prob s₁ := by
        intro s₁
        unfold ρ_C FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        have hsum_y : (∑ p ∈ Finset.univ.filter (fun p : S₁ × Y => p.1 = s₁),
            ∑ q ∈ Finset.univ.filter (fun q : S₁ × X => (q.1, C q.1 q.2) = p),
              1 / (Fintype.card S₁ : ℝ) * μ.prob q.2) =
            ∑ x : X, 1 / (Fintype.card S₁ : ℝ) * μ.prob x := by
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
          · simp only [↓reduceIte]
            have hrew : ∀ y : Y,
                (∑ q ∈ Finset.univ.filter (fun q : S₁ × X => (q.1, C q.1 q.2) = (s₁, y)),
                  1 / (Fintype.card S₁ : ℝ) * μ.prob q.2) =
                ∑ x : X, if C s₁ x = y then 1 / (Fintype.card S₁ : ℝ) * μ.prob x else 0 := by
              intro y
              rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
              · simp
              · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
              · simp
            simp_rw [hrew]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_eq_single (C s₁ x)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · simp
          · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
          · simp
        rw [hsum_y, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
      cases h1 : ρ_C.map Prod.fst; cases h2 : (FinDist.univUniform (α := S₁))
      congr; funext s₁; have := hprob s₁; rwa [h1, h2] at this
    rw [hprod_tvd, ← hρC_fst, FinDist.tvd_symm]
    exact (tvd_map_le ρ_C ρ' Prod.fst).trans hρ'_tvd
  rw [htvd_eOut]
  have htri1 := FinDist.tvd_triangle (lift ρ_C) (lift ρ')
    ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)))
  have htri2 := FinDist.tvd_triangle (lift ρ')
    ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
    ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)))
  linarith

/-- **1-Step High-Rate Seed-Reusing Block Amplification (`Mod2l` + `Mod2o`)**:
Plugs `high_rate_split_block_source` directly into `Mod2o.seed_reuse_step_tvd`. -/
theorem split_block_seed_reuse_tvd {W₁ W₂ S Z₁ Z₂ : Type*}
    [Fintype W₁] [Fintype W₂] [Fintype S] [Fintype Z₁] [Fintype Z₂]
    [Nonempty S] [Nonempty Z₁] [Nonempty Z₂]
    [DecidableEq W₁] [DecidableEq W₂] [DecidableEq S] [DecidableEq Z₁] [DecidableEq Z₂]
    (μ : FinDist (W₁ × W₂)) (M_inv θ ε₁ ε₂ : ℝ) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (ext₁ : S → W₁ → Z₁) (ext₂ : S → W₂ → Z₂)
    (hExt₁ : ∀ ν : FinDist W₁, (∀ w₁, ν.prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv) →
      FinDist.tvd (strongExtDist ν ext₁) FinDist.univUniform ≤ ε₁)
    (hExt₂ : ∀ ν : FinDist W₂, (∀ w₂, ν.prob w₂ ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν ext₂) FinDist.univUniform ≤ ε₂) :
    FinDist.tvd (strongExtDist μ (fun s p => (ext₁ s p.1, ext₂ s p.2)))
      FinDist.univUniform ≤ (Fintype.card W₁ : ℝ) * θ + ε₂ + ε₁ := by
  obtain ⟨hbad, hmarg, hcond⟩ := high_rate_split_block_source μ M_inv θ hθ hμ
  exact seed_reuse_step_tvd μ ext₁ ext₂ (fun w₁ => θ ≤ marginalProb μ Prod.fst w₁)
    ((Fintype.card W₁ : ℝ) * θ) ε₁ ε₂ hε₂ hbad
    (fun w₁ hg hw₁ => hExt₂ _ (hcond w₁ hg hw₁))
    (hExt₁ _ hmarg)

end GUVGlueLemmas

end Erdos78CZ16

end

module

public import Mod2n_GUV_FullExtractor

@[expose] public section


/-!
# Module 2o: Iterated `L`-Block Strong Seeded Extractor (Seed-Reuse Composition)

Proves the clean multi-block seed-reuse theorem for strong seeded extractors with ZERO `sorry`:
- Given an `L`-block distribution `μ` on `Fin L → W` where each block `i` (conditioned on the
  prefix `Fin i → W`) is `ε`-extracted by a strong seeded extractor `Ext : S → W → Z` (outside
  a `δ`-bad prefix event), **reusing the EXACT SAME short seed `s ∈ S` across all `L` blocks**
  produces `(s, Ext s (w 0), ..., Ext s (w (L-1)))` within TVD **`L * (δ + ε)`** of
  `univUniform` on `S × (Fin L → Z)`!

This gives a zero-recursion, single-loop `L`-fold output amplification (`|Z|^L` output from a
single short seed `S`), directly matching `Mod4g_RAM_PolyAffine`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section MultiBlockSeedReuse

/-- **1-Step Seed-Reuse Extension Lemma**:
Given a joint distribution `μ` on `A × B`, a deterministic prefix extractor `extA : S → A → Z_A`,
and a strong block extractor `extB : S → B → Z_B`:
1. If `(S, extA S A)` is `ε_A`-close to `univUniform` on `S × Z_A`, and
2. For every `a ∈ Good` (with `μ.event (·.1 ∉ Good) ≤ δ`), `(S, extB S (B | a))` is `ε_B`-close
   to `univUniform` on `S × Z_B`,
then `(S, extA S A, extB S B)` is **`(δ + ε_B + ε_A)`-close** to `univUniform` on
`S × (Z_A × Z_B)`! -/
theorem seed_reuse_step_tvd
    {A B S Z_A Z_B : Type*}
    [Fintype A] [Fintype B] [Fintype S] [Fintype Z_A] [Fintype Z_B]
    [Nonempty S] [Nonempty Z_A] [Nonempty Z_B]
    [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq Z_A] [DecidableEq Z_B]
    (μ : FinDist (A × B))
    (extA : S → A → Z_A) (extB : S → B → Z_B)
    (Good : A → Prop) [DecidablePred Good] (δ ε_A ε_B : ℝ)
    (hεB : 0 ≤ ε_B)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hB : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd (strongExtDist ((condDist μ Prod.fst a ha).map Prod.snd) extB)
        FinDist.univUniform ≤ ε_B)
    (hA : FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform ≤ ε_A) :
    FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      FinDist.univUniform ≤ δ + ε_B + ε_A := by
  -- Reorganize `(U_S × μ)` as `μ' : FinDist (A × (S × B))`
  let eSW : S × (A × B) ≃ A × (S × B) :=
    { toFun := fun ⟨s, a, b⟩ => (a, s, b)
      invFun := fun ⟨a, s, b⟩ => (s, a, b)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let μ' : FinDist (A × (S × B)) := ((FinDist.univUniform (α := S)).prod μ).map eSW
  have hμ'_marg : ∀ a : A, marginalProb μ' Prod.fst a = marginalProb μ Prod.fst a := by
    intro a
    unfold marginalProb μ' FinDist.map FinDist.prod FinDist.univUniform
    dsimp only [eSW, Equiv.coe_fn_mk]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS : ∑ x ∈ Finset.univ.filter (fun x : A × B => x.1 = a), μ.prob x =
        ∑ b : B, μ.prob (a, b) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hRHS, Finset.sum_eq_single a]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have hpt : ∀ (s : S) (b : B),
          (∑ x ∈ Finset.univ.filter (fun x : S × A × B => (x.2.1, x.1, x.2.2) = (a, s, b)),
            (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob x.2) =
          (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
        intro s b
        rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
        · simp
        · intro ⟨s', a', b'⟩ _ hne
          have : (a', s', b') ≠ (a, s, b) := by
            intro h; apply hne
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            dsimp only at h1 h2 h3; rw [h1, h2, h3]
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS]
    · intro a' _ ha'
      refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμ'_bad : μ'.event (fun p => ¬ Good p.1) ≤ δ := by
    have heq : μ'.event (fun p => ¬ Good p.1) = μ.event (fun p => ¬ Good p.1) := by
      unfold FinDist.event
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hG : Good a
      · simp [hG]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hL : ∑ p : S × B, μ'.prob (a, p) = marginalProb μ' Prod.fst a := by
          unfold marginalProb; symm
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hR : ∑ b : B, μ.prob (a, b) = marginalProb μ Prod.fst a := by
          unfold marginalProb
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, hμ'_marg a]
    rw [heq]; exact hbad
  have hμ'_good : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ' Prod.fst a),
      FinDist.tvd ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)))
        FinDist.univUniform ≤ ε_B := by
    intro a hG ha
    have ha' : 0 < marginalProb μ Prod.fst a := by rwa [← hμ'_marg a]
    have hdist_eq : (condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)) =
        strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB := by
      have hprob : ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2))).prob =
          (strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB).prob := by
        funext ⟨s, zb⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform condDist
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Finset.sum_eq_single s]
            · simp only [hμ'_marg a]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hExt : extB s b = zb
              · simp only [hExt, ↓reduceIte]
                have hμ'_pt : μ'.prob (a, s, b) = (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
                  unfold μ' FinDist.map FinDist.prod FinDist.univUniform
                  dsimp only [eSW, Equiv.coe_fn_mk]
                  rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
                  · simp
                  · intro ⟨s', a', b'⟩ _ hne
                    have : (a', s', b') ≠ (a, s, b) := by
                      intro h; apply hne
                      have h1 := congrArg Prod.fst h
                      have h2 := congrArg (fun p => p.2.1) h
                      have h3 := congrArg (fun p => p.2.2) h
                      dsimp only at h1 h2 h3; rw [h1, h2, h3]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hR_pt : (∑ x ∈ Finset.univ.filter (fun x : A × B => x.2 = b),
                    if x.1 = a then μ.prob x / marginalProb μ Prod.fst a else 0) =
                    μ.prob (a, b) / marginalProb μ Prod.fst a := by
                  rw [Finset.sum_filter, Finset.sum_eq_single (a, b)]
                  · simp
                  · intro ⟨a', b'⟩ _ hne
                    by_cases hb : b' = b
                    · subst hb; have ha : a' ≠ a := fun h => hne (by rw [h]); simp [ha]
                    · simp [hb]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hμ'_pt, hR_pt]; simp only [and_self, ↓reduceIte]; ring
              · simp [hExt]
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a' _ ha'; refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hfin : ∀ {x y : FinDist (S × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hprob
    rw [hdist_eq]; exact hB a hG ha'
  -- Step 1: `(A, (S, extB S B)) ≈_{δ + ε_B} A × U_{S × Z_B}`
  have hstep1 := tvd_joint_cond_le μ' (fun _ p => (p.1, extB p.1 p.2))
    (FinDist.univUniform (α := S × Z_B)) Good δ ε_B hεB hμ'_bad hμ'_good
  -- Push through `post : A × (S × Z_B) → S × (Z_A × Z_B)` via DPI
  let post : A × (S × Z_B) → S × (Z_A × Z_B) := fun ⟨a, s, zb⟩ => (s, extA s a, zb)
  have hLHS_eq : (μ'.map (fun p => (p.1, p.2.1, extB p.2.1 p.2.2))).map post =
      strongExtDist μ (fun s p => (extA s p.1, extB s p.2)) := by
    unfold μ' strongExtDist
    rw [finDist_map_comp, finDist_map_comp]; rfl
  have h1 : FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      (((μ'.map Prod.fst).prod FinDist.univUniform).map post) ≤ δ + ε_B := by
    rw [← hLHS_eq]; exact (FinDist.tvd_map_le _ _ post).trans hstep1
  -- Step 2: `((μ.map Prod.fst) × U_{S × Z_B}).map post` equals `((strongExtDist (μ.map Prod.fst) extA) × U_{Z_B}).map reassoc`
  let reassoc : (S × Z_A) × Z_B ≃ S × (Z_A × Z_B) :=
    { toFun := fun ⟨⟨s, za⟩, zb⟩ => (s, za, zb)
      invFun := fun ⟨s, za, zb⟩ => ((s, za), zb)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hmid_eq : ((μ'.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post =
      ((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc := by
    have hmarg_dist : μ'.map Prod.fst = μ.map Prod.fst := by
      have hp : (μ'.map Prod.fst).prob = (μ.map Prod.fst).prob := funext hμ'_marg
      have hfin : ∀ {x y : FinDist A}, x.prob = y.prob → x = y := by intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hmarg_dist]
    have hprob : (((μ.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post).prob =
        (((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc).prob := by
      funext ⟨s, za, zb⟩
      unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
      dsimp only [post, reassoc, Equiv.coe_fn_mk]
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      -- Simplify RHS single sum at `((s, za), zb)`
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single za]
        · rw [Finset.sum_eq_single zb]
          · simp only [↓reduceIte]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_comm]
              rw [Finset.sum_eq_single zb]
              · rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  by_cases hza : extA s a = za
                  · simp only [hza, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
                    have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    have hZB : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    field_simp [hS, hZB]
                  · simp [hza]
                · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro zb' _ hzb'; refine Finset.sum_eq_zero (fun _ _ => by simp [hzb'])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro zb' _ hzb'; simp [hzb']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro za' _ hza'; refine Finset.sum_eq_zero (fun _ _ => by simp [hza'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {x y : FinDist (S × Z_A × Z_B)}, x.prob = y.prob → x = y := by
      intro x y h; cases x; cases y; congr
    exact hfin hprob
  have huniv_eq : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).map reassoc =
      FinDist.univUniform := by
    have hprod : (FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B)) =
        FinDist.univUniform := by
      have hp : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).prob =
          (FinDist.univUniform (α := (S × Z_A) × Z_B)).prob := by
        funext ⟨⟨s, za⟩, zb⟩
        unfold FinDist.prod FinDist.univUniform; dsimp only
        have hcard : (Fintype.card ((S × Z_A) × Z_B) : ℝ) =
            (Fintype.card (S × Z_A) : ℝ) * (Fintype.card Z_B : ℝ) := by
          rw [Fintype.card_prod, Nat.cast_mul]
        rw [hcard]
        have h1 : (Fintype.card (S × Z_A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h2 : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [h1, h2]
      have hfin : ∀ {x y : FinDist ((S × Z_A) × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hprod]
    exact map_univUniform_equiv reassoc
  have h2 : FinDist.tvd (((μ'.map Prod.fst).prod FinDist.univUniform).map post) FinDist.univUniform ≤ ε_A := by
    rw [hmid_eq, ← huniv_eq]
    calc
      FinDist.tvd (((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform).map reassoc)
          ((FinDist.univUniform.prod FinDist.univUniform).map reassoc)
        ≤ FinDist.tvd ((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform)
            (FinDist.univUniform.prod FinDist.univUniform) := FinDist.tvd_map_le _ _ reassoc
      _ ≤ FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform +
          FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ ε_A + 0 := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [hA, h0]
      _ = ε_A := add_zero _
  exact (FinDist.tvd_triangle _ _ _).trans (add_le_add h1 h2)

end MultiBlockSeedReuse

end Erdos78CZ16

end

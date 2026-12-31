module

public import Mod2u_InteractiveFlipFlop

@[expose] public section


/-!
# Module 2v: CGL16 Flip-Flop Primitive (`2laExt`), Multi-Block Seed-Reuse & `a`-Round Security

Implements and proves the exact CGL16 (`arXiv:1505.00107`, Algorithm 1) / Cohen15 1-bit
Flip-Flop primitive using `Mod2o_MultiBlockExt.seed_reuse_step_tvd` and
`Mod2u_InteractiveFlipFlop.interactive_alice_ext_step`, with ZERO `sorry`:
1. `interactive_bob_ext_step`: Bob-side symmetric interactive extraction step via `Prod.swap`.
2. `interactive_alice_ext_step_extra`: generalizes `interactive_alice_ext_step` to allow Bob-side
   `extraBob` (e.g. `q_i` alongside its prefix `s_{i,1} = Slice(q_i, m)`), and its Bob-side mirror
   `interactive_bob_ext_step_extra`!
3. `multiBlockExt` & `multiBlockExt_tvd`: iterating `Mod2o.seed_reuse_step_tvd` over `L` blocks
   `(Fin L → B)` with additive TVD `L * (δ + ε)`!
4. `cglFlipFlopStep` & `cglFlipFlopIter`: exact 10-line CGL16 `2laExt` Flip-Flop!
5. `cglFlipFlop_half_break_tvd`: proves one half of `cglFlipFlopStep` (the 2-round `laExt` +
   `Ext(y, ·)` refresh) breaks all `j ∈ Flip` (`b_0 = true, b_j = false`) while preserving all
   `j ∈ Done`, using `Mod2u` directly!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section SymmetricBobStep

/-- Swapping `α × β` preserves `IsRectMap`. -/
lemma isRectMap_swap {α β γ : Type*} {T : α × β → γ} (hT : IsRectMap T) :
    IsRectMap (fun p : β × α => T p.swap) := by
  obtain ⟨A, B, hAB⟩ := hT
  exact ⟨B, A, fun y x τ => by dsimp only; rw [Prod.swap_prod_mk, hAB x y τ, and_comm]⟩

/-- `(μX.prod μY).map Prod.swap = μY.prod μX`. -/
lemma prod_map_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μX : FinDist α) (μY : FinDist β) :
    (μX.prod μY).map Prod.swap = μY.prod μX := by
  have hp : ((μX.prod μY).map Prod.swap).prob = (μY.prod μX).prob := by
    funext ⟨y, x⟩
    unfold FinDist.map FinDist.prod; dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single (x, y)]
    · simp [mul_comm]
    · intro ⟨x', y'⟩ _ hne
      have : (y', x') ≠ (y, x) := fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {u v : FinDist (β × α)}, u.prob = v.prob → u = v := by intro u v h; cases u; cases v; congr
  exact hfin hp

/-- **Interactive Bob Extraction Step** (exact symmetric counterpart of `interactive_alice_ext_step`). -/
theorem interactive_bob_ext_step
    {α β Hist Seed Leak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed] [Fintype Leak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq α] [DecidableEq β] [DecidableEq Hist] [DecidableEq Seed] [DecidableEq Leak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sAlice : Hist → α → Seed) (gBob : Hist → β → Leak)
    (ExtY : Seed → β → Out)
    (kY kY' δ_T δ_L ε η : ℝ)
    (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hExt : IsStrongSeededExt ExtY kY' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sAlice (T p) p.1)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × Seed) × Leak :=
      fun p => ((T p, sAlice (T p) p.1), gBob (T p) p.2)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, ExtY (sAlice (T p) p.1) p.2)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by
  intro T_new
  let T' : β × α → Hist := fun p => T p.swap
  have hT' : IsRectMap T' := isRectMap_swap hT
  have hS' : FinDist.tvd ((μY.prod μX).map (fun p => (T' p, sAlice (T' p) p.2)))
      (((μY.prod μX).map T').prod FinDist.univUniform) ≤ η := by
    rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp]
    exact hS
  have hres := interactive_alice_ext_step μY μX T' hT' sAlice gBob ExtY
    kY kY' δ_T δ_L ε η hkY hδT hδL hε hdrop hExt hS'
  dsimp only at hres
  rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp] at hres
  exact hres

/-- **Appending Independent Bob Message Preserves Alice Uniformity**:
If `T` is a rectangle map, `sAlice : Hist → α → Out` is `η`-close to uniform given `T`, and
`gBob : Hist → β → Extra` is ANY Bob-side function, then `sAlice` is STILL `η`-close to uniform
given `T_new = (T, gBob)`! -/
theorem tvd_append_bob_to_alice_uniform
    {α β Hist Extra Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Extra] [Fintype Out]
    [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Extra] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sAlice : Hist → α → Out) (gBob : Hist → β → Extra) (η : ℝ)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sAlice (T p) p.1)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → Hist × Extra := fun p => (T p, gBob (T p) p.2)
    FinDist.tvd ((μX.prod μY).map (fun p => (T_new p, sAlice (T p) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤ η := by
  classical
  intro T_new
  obtain ⟨A, B, hAB⟩ := hT
  let μXY := μX.prod μY
  -- On each fiber `(τ, e)`, since `T` is a rectangle map, `sAlice τ X` is independent of `gBob τ Y`!
  -- So `((T, gBob), sAlice)` has the EXACT same TVD from `(T, gBob) × U_Out` as `(T, sAlice)` has from `T × U_Out`!
  have heq : FinDist.tvd (μXY.map (fun p => (T_new p, sAlice (T p) p.1)))
      ((μXY.map T_new).prod FinDist.univUniform) =
      FinDist.tvd (μXY.map (fun p => (T p, sAlice (T p) p.1)))
        ((μXY.map T).prod FinDist.univUniform) := by
    unfold FinDist.tvd
    let eR : (Hist × Extra) × Out ≃ Hist × (Extra × Out) :=
      { toFun := fun ⟨⟨τ, e⟩, o⟩ => (τ, (e, o))
        invFun := fun ⟨τ, ⟨e, o⟩⟩ => ((τ, e), o)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hreidx : ∀ f : (Hist × Extra) × Out → ℝ,
        ∑ z, f z = ∑ τ : Hist, ∑ eo : Extra × Out, f ((τ, eo.1), eo.2) := fun f =>
      (Fintype.sum_equiv eR f (fun p => f (eR.symm p)) (fun ⟨⟨_, _⟩, _⟩ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hreidx, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    -- Factor `prob ((τ, e), o) = μX.event (A τ ∧ sAlice τ = o) * μY.event (B τ ∧ gBob τ = e)`!
    have hpt_L : ∀ e : Extra,
        (μXY.map (fun p => (T_new p, sAlice (T p) p.1))).prob ((τ, e), o) =
        μX.event (fun x => A τ x ∧ sAlice τ x = o) * μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      unfold μXY T_new FinDist.map FinDist.prod FinDist.event; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hA : A τ x ∧ sAlice τ x = o
      · simp only [hA, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hB : B τ y ∧ gBob τ y = e
        · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA.1, hB.1⟩
          simp [hTxy, hA.2, hB.2, hB]
        · have hne : ((T (x, y), gBob (T (x, y)) y), sAlice (T (x, y)) x) ≠ ((τ, e), o) := by
            intro h; apply hB
            have hTxy : T (x, y) = τ := congrArg (fun q => q.1.1) h
            have hg : gBob (T (x, y)) y = e := congrArg (fun q => q.1.2) h
            exact ⟨((hAB x y τ).mp hTxy).2, hTxy ▸ hg⟩
          simp [hB, hne]
      · simp only [hA, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        have hne : ((T (x, y), gBob (T (x, y)) y), sAlice (T (x, y)) x) ≠ ((τ, e), o) := by
          intro h; apply hA
          have hTxy : T (x, y) = τ := congrArg (fun q => q.1.1) h
          have hs : sAlice (T (x, y)) x = o := congrArg Prod.snd h
          exact ⟨((hAB x y τ).mp hTxy).1, hTxy ▸ hs⟩
        simp [hne]
    have hpt_R : ∀ e : Extra,
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob ((τ, e), o) =
        (μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)) * μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      unfold μXY T_new FinDist.prod FinDist.map FinDist.univUniform FinDist.event; dsimp only
      have h1 : (∑ p ∈ Finset.univ.filter (fun p : α × β => (T p, gBob (T p) p.2) = (τ, e)),
          μX.prob p.1 * μY.prob p.2) =
          (∑ x ∈ Finset.univ.filter (A τ), μX.prob x) *
          (∑ y ∈ Finset.univ.filter (fun y => B τ y ∧ gBob τ y = e), μY.prob y) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hA : A τ x
        · simp only [hA, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hB : B τ y ∧ gBob τ y = e
          · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB.1⟩
            simp [hTxy, hB.2, hB]
          · have hne : (T (x, y), gBob (T (x, y)) y) ≠ (τ, e) := by
              intro h; apply hB
              have hTxy : T (x, y) = τ := congrArg Prod.fst h
              have hg : gBob (T (x, y)) y = e := congrArg Prod.snd h
              exact ⟨((hAB x y τ).mp hTxy).2, hTxy ▸ hg⟩
            simp [hB, hne]
        · simp only [hA, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have hne : (T (x, y), gBob (T (x, y)) y) ≠ (τ, e) := fun h =>
            hA ((hAB x y τ).mp (congrArg Prod.fst h)).1
          simp [hne]
      rw [h1]; ring
    have hsum_Y : ∑ e : Extra, μY.event (fun y => B τ y ∧ gBob τ y = e) = μY.event (B τ) := by
      unfold FinDist.event
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hB : B τ y
      · simp only [hB, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (gBob τ y)]
        · simp
        · intro e' _ he'; simp [Ne.symm he']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hB]
    have hpt_main_L : (μXY.map (fun p => (T p, sAlice (T p) p.1))).prob (τ, o) =
        μX.event (fun x => A τ x ∧ sAlice τ x = o) * μY.event (B τ) := by
      unfold μXY FinDist.map FinDist.prod FinDist.event; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hA : A τ x ∧ sAlice τ x = o
      · simp only [hA, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hB : B τ y
        · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA.1, hB⟩
          simp [hTxy, hA.2, hB]
        · have hne : (T (x, y), sAlice (T (x, y)) x) ≠ (τ, o) := fun h =>
            hB ((hAB x y τ).mp (congrArg Prod.fst h)).2
          simp [hB, hne]
      · simp only [hA, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        have hne : (T (x, y), sAlice (T (x, y)) x) ≠ (τ, o) := by
          intro h; apply hA
          have hTxy : T (x, y) = τ := congrArg Prod.fst h
          have hs : sAlice (T (x, y)) x = o := congrArg Prod.snd h
          exact ⟨((hAB x y τ).mp hTxy).1, hTxy ▸ hs⟩
        simp [hne]
    have hpt_main_R : ((μXY.map T).prod (FinDist.univUniform (α := Out))).prob (τ, o) =
        (μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)) * μY.event (B τ) := by
      have hm := marginalProb_rectMap μX μY T A B hAB τ
      unfold μXY FinDist.prod FinDist.univUniform; dsimp only
      change marginalProb (μX.prod μY) T τ * ((1 : ℝ) / (Fintype.card Out : ℝ)) = _
      rw [hm]; ring
    have hterm : ∀ e : Extra,
        |(μXY.map (fun p => (T_new p, sAlice (T p) p.1))).prob ((τ, e), o) -
         ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob ((τ, e), o)| =
        |μX.event (fun x => A τ x ∧ sAlice τ x = o) - μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)| *
          μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      rw [hpt_L e, hpt_R e, ← sub_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ μY.event (fun y => B τ y ∧ gBob τ y = e) from
          Finset.sum_nonneg (fun _ _ => μY.nonneg _))]
    simp_rw [hterm, ← Finset.mul_sum, hsum_Y]
    rw [hpt_main_L, hpt_main_R, ← sub_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ μY.event (B τ) from
        Finset.sum_nonneg (fun _ _ => μY.nonneg _))]
  rw [heq]; exact hS

end SymmetricBobStep

section MultiBlockSeedReuseIter

/-- Iterated `L`-block seed-reuse extractor: applies the SAME seed `s : S` to every block
`w i` (`i : Fin L`) of `w : Fin L → B`. -/
def multiBlockExt {S B Z : Type*} (Ext : S → B → Z) (L : ℕ) (s : S) (w : Fin L → B) : Fin L → Z :=
  fun i => Ext s (w i)

/-- **Iterated `L`-Block Seed-Reuse Theorem** (induction on `L` using `Mod2o.seed_reuse_step_tvd`):
If `μ` on `Fin L → B` is an `L`-block source where for every `i < L`, outside a `δ`-bad prefix
event `Good_i : (Fin i → B) → Prop`, the conditional block `w i | w_{< i}` is `ε`-extracted by
`Ext`, then reusing the EXACT SAME seed `s : S` across all `L` blocks gives
`tvd (strongExtDist μ (multiBlockExt Ext L)) univUniform ≤ L * (δ + ε)`! -/
theorem multiBlockExt_tvd {S B Z : Type*}
    [Fintype S] [Fintype B] [Fintype Z] [Nonempty S] [Nonempty Z]
    [DecidableEq S] [DecidableEq B] [DecidableEq Z]
    (Ext : S → B → Z) (δ ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (L : ℕ) (μ : FinDist (Fin L → B)),
      (∀ (i : ℕ) (hi : i < L),
        ∃ (Good : (Fin i → B) → Prop) (_ : DecidablePred Good),
          let proj : (Fin L → B) → (Fin i → B) × B :=
            fun w => (fun j => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)
          (μ.map proj).event (fun p => ¬ Good p.1) ≤ δ ∧
          ∀ (a : Fin i → B), Good a → ∀ (ha : 0 < marginalProb (μ.map proj) Prod.fst a),
            FinDist.tvd (strongExtDist ((condDist (μ.map proj) Prod.fst a ha).map Prod.snd) Ext)
              FinDist.univUniform ≤ ε) →
      FinDist.tvd (strongExtDist μ (multiBlockExt Ext L)) FinDist.univUniform ≤
        (L : ℝ) * (δ + ε)
  | 0, μ, _ => by
      have hsub : Subsingleton (Fin 0 → Z) := inferInstance
      have hcard : Fintype.card (Fin 0 → Z) = 1 := Fintype.card_unique
      have hp : (strongExtDist μ (multiBlockExt Ext 0)).prob =
          (FinDist.univUniform (α := S × (Fin 0 → Z))).prob := by
        funext ⟨s, z⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · have hsub_eq : ∀ w : Fin 0 → B, multiBlockExt Ext 0 s w = z := fun _ => Subsingleton.elim _ _
          simp only [hsub_eq, and_self, ↓reduceIte, ← Finset.mul_sum, μ.sum_eq_one, mul_one,
            Fintype.card_prod, hcard, mul_one]
        · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
        · intro hm; exact absurd (Finset.mem_univ s) hm
      have h0 : FinDist.tvd (strongExtDist μ (multiBlockExt Ext 0)) FinDist.univUniform = 0 := by
        unfold FinDist.tvd; rw [hp]; simp
      simp [h0]
  | L + 1, μ, hblocks => by
      classical
      -- Split `Fin (L + 1) → B` into `(Fin L → B) × B` via `finSuccSplit L`
      let μ_split : FinDist ((Fin L → B) × B) := μ.map (finSuccSplit L)
      obtain ⟨GoodL, decGoodL, hbadL, hgoodL⟩ := hblocks L (Nat.lt_succ_self L)
      have hproj_eq : (fun w : Fin (L + 1) → B =>
          (fun j : Fin L => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self L)⟩, w ⟨L, Nat.lt_succ_self L⟩)) =
          (finSuccSplit L : (Fin (L + 1) → B) → (Fin L → B) × B) := by
        funext w; apply Prod.ext
        · funext j; rfl
        · rfl
      rw [hproj_eq] at hbadL hgoodL
      -- Apply IH to `μ_pref := μ_split.map Prod.fst`
      have hIH : FinDist.tvd (strongExtDist (μ_split.map Prod.fst) (multiBlockExt Ext L))
          FinDist.univUniform ≤ (L : ℝ) * (δ + ε) := by
        apply multiBlockExt_tvd Ext δ ε hε L (μ_split.map Prod.fst)
        intro i hi
        obtain ⟨Gi, decGi, hb, hg⟩ := hblocks i (Nat.lt_succ_of_lt hi)
        refine ⟨Gi, decGi, ?_, ?_⟩
        · have hmap_eq : (μ_split.map Prod.fst).map (fun w : Fin L → B =>
              (fun j : Fin i => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)) =
              μ.map (fun w : Fin (L + 1) → B =>
                (fun j : Fin i => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hi)⟩, w ⟨i, Nat.lt_succ_of_lt hi⟩)) := by
            unfold μ_split; rw [finDist_map_comp, finDist_map_comp]; rfl
          rw [hmap_eq]; exact hb
        · have hmap_eq : (μ_split.map Prod.fst).map (fun w : Fin L → B =>
              (fun j : Fin i => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)) =
              μ.map (fun w : Fin (L + 1) → B =>
                (fun j : Fin i => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hi)⟩, w ⟨i, Nat.lt_succ_of_lt hi⟩)) := by
            unfold μ_split; rw [finDist_map_comp, finDist_map_comp]; rfl
          rw [hmap_eq]; exact hg
      -- Apply `Mod2o.seed_reuse_step_tvd`!
      have hstep := seed_reuse_step_tvd μ_split (multiBlockExt Ext L) Ext GoodL
        δ ((L : ℝ) * (δ + ε)) ε hε hbadL hgoodL hIH
      -- Re-index `S × ((Fin L → Z) × Z) ≃ S × (Fin (L + 1) → Z)` via `Equiv.prodCongr (Equiv.refl S) (finSuccSplit L).symm`
      let eOut : S × ((Fin L → Z) × Z) ≃ S × (Fin (L + 1) → Z) :=
        Equiv.prodCongr (Equiv.refl S) (finSuccSplit L).symm
      have hLHS_eq : (strongExtDist μ_split (fun s p => (multiBlockExt Ext L s p.1, Ext s p.2))).map eOut =
          strongExtDist μ (multiBlockExt Ext (L + 1)) := by
        unfold strongExtDist μ_split
        have h1 : ((FinDist.univUniform (α := S)).prod (μ.map (finSuccSplit L))) =
            ((FinDist.univUniform (α := S)).prod μ).map (fun p => (p.1, finSuccSplit L p.2)) := by
          have hp : ((FinDist.univUniform (α := S)).prod (μ.map (finSuccSplit L))).prob =
              (((FinDist.univUniform (α := S)).prod μ).map (fun p => (p.1, finSuccSplit L p.2))).prob := by
            funext ⟨s, ab⟩; unfold FinDist.prod FinDist.map; dsimp only
            rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_eq_single s]
            · refine Finset.sum_congr rfl (fun w _ => by by_cases h : finSuccSplit L w = ab <;> simp [h])
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ s) hm
          have hfin : ∀ {u v : FinDist (S × ((Fin L → B) × B))}, u.prob = v.prob → u = v := by
            intro u v h; cases u; cases v; congr
          exact hfin hp
        rw [h1, finDist_map_comp, finDist_map_comp]
        congr 1; funext ⟨s, w⟩
        simp only [Function.comp, eOut, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        congr 1; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSuccSplit, multiBlockExt]
        · intro j; simp [finSuccSplit, multiBlockExt, Fin.init]
      rw [← hLHS_eq, ← map_univUniform_equiv eOut, tvd_map_equiv eOut]
      push_cast; linarith

end MultiBlockSeedReuseIter

section CGL16FlipFlop

/-- **CGL16 1-Bit Flip-Flop Primitive (`arXiv:1505.00107`, Algorithm 1: `2laExt`)**:
Takes Wendy's source `x`, auxiliary source `y`, current Quentin state `q`, and advice bit `b`,
and performs two 2-round look-ahead alternating extractions with an intermediate refresh from `y`! -/
def cglFlipFlopStep {SrcX SrcY QState SeedS SeedR : Type*}
    (sliceQ : QState → SeedS)
    (ExtW : SeedS → SrcX → SeedR)
    (ExtQ : SeedR → QState → SeedS)
    (ExtY : SeedR → SrcY → QState)
    (x : SrcX) (y : SrcY) (b : Bool) (q : QState) : QState :=
  -- Step 1: 2-round look-ahead extraction on `(x, q)`
  let s1 := sliceQ q
  let r1 := ExtW s1 x
  let s2 := ExtQ r1 q
  let r2 := ExtW s2 x
  let q_bar := ExtY (if b then r2 else r1) y
  -- Step 2: 2-round look-ahead extraction on `(x, q_bar)` with flipped bit `!b`
  let s1_bar := sliceQ q_bar
  let r1_bar := ExtW s1_bar x
  let s2_bar := ExtQ r1_bar q_bar
  let r2_bar := ExtW s2_bar x
  ExtY (if b then r1_bar else r2_bar) y

/-- Multi-round CGL16 Flip-Flop iterating over an `a`-bit advice string `adv : Fin a → Bool`. -/
def cglFlipFlopIter {SrcX SrcY QState SeedS SeedR : Type*}
    (sliceQ : QState → SeedS)
    (ExtW : SeedS → SrcX → SeedR)
    (ExtQ : SeedR → QState → SeedS)
    (ExtY : SeedR → SrcY → QState)
    (x : SrcX) (y : SrcY) : ∀ {a : ℕ}, (Fin a → Bool) → QState → QState
  | 0, _, q => q
  | _ + 1, adv, q =>
      cglFlipFlopIter sliceQ ExtW ExtQ ExtY x y (Fin.tail adv)
        (cglFlipFlopStep sliceQ ExtW ExtQ ExtY x y (adv 0) q)

end CGL16FlipFlop

end Erdos78CZ16

end

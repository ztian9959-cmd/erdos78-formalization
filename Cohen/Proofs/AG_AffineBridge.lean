module

public import AG_OuterSampler
public import Mod3e_Depth3Numeric

@[expose] public section


/-!
# AG_AffineBridge: Purely Numeric End-to-End Bridge from Row-Tagged Strong Extractor to CZ16 Depth-3 Disperser

Eliminates the raw probabilistic `hlow` and `hhigh` hypotheses of `Mod2i.cz16_depth3_rectangle_disperser`
when instantiated with `Mod2y2.affinePartClause`, by reusing:
- `Mod2y2.affinePartClause_card`, `affinePartClause_disjoint`, `affinePart_exists_good_slope`
- `Mod3d.disjoint_tribes_tail_le`
- `Mod3e.disjoint_tribes_clean_zero_le`, `disjoint_tribes_shrunk_zero_ge`
- `Mod2y6.strong_pad` (for `Mod2y15.point_public_bound` compatibility of `Fin M × Seed₂`)

## Main Results
1. `tagged_seed_pointExt` & `tagged_seed_enc_injective`: completes `Mod2y15.point_public_bound`
   compatibility for row-tagged seeds `Fin M × Seed₂` (reusing `Mod2y6.strong_pad` in 1 line,
   and lifting injective polynomial encoding `enc` at degree cost `d → d + 1`).
2. `affinePart_touched_le_all`: for EVERY slope `r : Fin R` (not just the good slope),
   at most `(Finset.univ \ G).card` clauses of `affinePartClause` are touched by bad rows.
3. `affinePart_hlow_of_numeric` & `affinePart_hhigh_of_numeric`: reduce `hlow` and `hhigh`
   of `cz16_depth3_rectangle_disperser` to two clean closed-form numeric inequalities.
4. `cz16_affinePart_tagged_disperser`: end-to-end rectangle disperser combining
   `strongExt_tagged_good_y_exists` + `affinePartClause` + `Mod3e_Depth3Numeric` + Codex's
   shared `hcodex` interface.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## Section 1: Remaining `Mod2y15.point_public_bound` Compatibility for Row-Tagged Seeds -/

section TaggedSeedCompat

/-- Compatibility with `Mod2y15.point_public_bound`: lifting the seed space from `Seed₂` to
`Fin M × Seed₂` preserves `IsStrongSeededExt` for the point generator `fun z => point (pub z.2)`,
directly reusing `Mod2y6.strong_pad`. -/
theorem tagged_seed_pointExt {M : ℕ} [NeZero M]
    {Seed₂ X F : Type} [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq Seed₂]
    [Fintype X] [Fintype F] [Nonempty F] [DecidableEq F]
    {E : Seed₂ → X → F} {K e : ℝ}
    (hE : IsStrongSeededExt E K e) :
    IsStrongSeededExt (fun z : Fin M × Seed₂ => E z.2) K e :=
  strong_pad (Fin M) hE

/-- Compatibility with `Mod2y15.point_public_bound`: if `enc₀ : Seed₂ → Fin (d + 1) → F` is
injective and `tag : Fin M ↪ F` embeds row indices into the advice field `F`, then
`Fin.cons (tag z.1) (enc₀ z.2) : Fin (d + 2) → F` is injective (degree cost `d → d + 1`). -/
theorem tagged_seed_enc_injective {M d : ℕ} {Seed₂ F : Type*}
    (tag : Fin M ↪ F) (enc₀ : Seed₂ → Fin (d + 1) → F)
    (henc₀ : Function.Injective enc₀) :
    Function.Injective (fun z : Fin M × Seed₂ =>
      (Fin.cons (α := fun _ => F) (tag z.1) (enc₀ z.2) : Fin (d + 2) → F)) := by
  intro ⟨r₁, y₁⟩ ⟨r₂, y₂⟩ hEq
  have h0 : tag r₁ = tag r₂ := by
    have := congrFun hEq 0
    simpa using this
  have htail : enc₀ y₁ = enc₀ y₂ := by
    funext j
    have := congrFun hEq j.succ
    simpa using this
  exact Prod.ext (tag.injective h0) (henc₀ htail)

end TaggedSeedCompat

/-! ## Section 2: Universal Touched-Clause Bound & Purely Numeric `hlow` / `hhigh` -/

section AffinePartNumeric

/-- For EVERY slope `r : Fin R` (not only the good slope), pairwise disjointness of
`affinePartClause` implies at most `(Finset.univ \ G).card` clauses are touched by bad rows. -/
theorem affinePart_touched_le_all (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)))) (r : Fin R) :
    let C := affinePartClause k_p w_cl R hR
    (Finset.univ.filter (fun b => ¬ (C r b ⊆ G))).card ≤ (Finset.univ \ G).card := by
  classical
  intro C
  let Bad := Finset.univ \ G
  let Touched := Finset.univ.filter (fun b => ¬ (C r b ⊆ G))
  have hpick : ∀ b ∈ Touched, ∃ z ∈ Bad, z ∈ C r b := by
    intro b hb
    have hnsub := (Finset.mem_filter.mp hb).2
    rw [Finset.not_subset] at hnsub
    obtain ⟨z, hzC, hzG⟩ := hnsub
    exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzG⟩, hzC⟩
  choose pick hpickB hpickC using hpick
  refine Finset.card_le_card_of_injOn
    (fun b => if hb : b ∈ Touched then pick b hb else ⟨0, by positivity⟩) ?_ ?_
  · intro b hb
    rw [Finset.mem_coe] at hb ⊢
    dsimp only
    rw [dif_pos hb]
    exact hpickB b hb
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_coe] at hb₁ hb₂
    dsimp only at heq
    rw [dif_pos hb₁, dif_pos hb₂] at heq
    by_contra hne
    have hdisj := affinePartClause_disjoint k_p w_cl R hR hw_pos hw_le r hne
    have hmem1 := hpickC b₁ hb₁
    have hmem2 := hpickC b₂ hb₂
    rw [heq] at hmem1
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2

/-- Purely numeric sufficient condition for `hlow` of `cz16_depth3_rectangle_disperser`
on `affinePartClause k_p w_cl R hR`. -/
theorem affinePart_hlow_of_numeric (k_p w_cl R s₀ q : ℕ) (ε : ℝ)
    (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (hε : 0 ≤ ε)
    (G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))))
    (hGbad : (Finset.univ \ G).card ≤ q)
    (hlow_num :
      let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
      (R : ℝ) * (Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) +
        ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ)) < 1) :
    let C := affinePartClause k_p w_cl R hR
    ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1 := by
  intro C
  let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
  have hterm : ∀ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) ≤
      Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) +
        ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) := by
    intro r
    dsimp only
    let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
    have hdisj : ∀ i ∈ Good, ∀ j ∈ Good, i ≠ j → Disjoint (C r i) (C r j) :=
      fun i _ j _ hij => affinePartClause_disjoint k_p w_cl R hR hw_pos hw_le r hij
    have hcard : ∀ i ∈ Good, (C r i).card = w_cl :=
      fun i _ => affinePartClause_card k_p w_cl R hR hw_pos hw_le r i
    have hGood_le : Good.card ≤ B_cl := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Good
    have hGood_ge : B_cl - q ≤ Good.card := by
      have ht := (affinePart_touched_le_all k_p w_cl R hR hw_pos hw_le G r).trans hGbad
      change (Finset.univ.filter (fun b : Fin B_cl => ¬ (C r b ⊆ G))).card ≤ q at ht
      have hpart : Good.card + (Finset.univ.filter (fun b : Fin B_cl => ¬ (C r b ⊆ G))).card = B_cl := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : Good ∪ Finset.univ.filter (fun b : Fin B_cl => ¬ (C r b ⊆ G)) = Finset.univ := by
            ext b; simp [Good, em]
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro b h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    -- Term 1: clean zero probability bound
    have h1 : 1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z) ≤
        Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) := by
      refine (disjoint_tribes_clean_zero_le (C r) Good w_cl hdisj hcard).trans ?_
      apply Real.exp_le_exp.mpr
      have hgeR : ((B_cl - q : ℕ) : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hGood_ge
      have hpow : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w_cl := by positivity
      nlinarith
    -- Term 2: Bonferroni tail bound
    have h2 : ∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card ≤
        ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) := by
      have hfac_pos : (0 : ℝ) < (((s₀ + 1).factorial : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [le_div_iff₀' hfac_pos]
      refine (disjoint_tribes_tail_le (C r) Good (s₀ + 1) hdisj).trans ?_
      have hsum_eq : ∑ i ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C r i).card =
          (Good.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl) := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hcard i hi]), Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_le) (by positivity)) _
    -- Term 3: ε-error sum monotonicity
    have h3 : ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ) ≤
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ hε
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact_mod_cast Nat.choose_le_choose j hGood_le
    linarith
  calc ∑ r : Fin R,
        (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
         (1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
            (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
         (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
         ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ))
      ≤ ∑ _r : Fin R,
          (Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) +
            ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
            ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ)) :=
        Finset.sum_le_sum (fun r _ => hterm r)
    _ = (R : ℝ) * (Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) +
          ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
          ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < 1 := hlow_num

/-- Purely numeric sufficient condition for `hhigh` of `cz16_depth3_rectangle_disperser`
on `affinePartClause k_p w_cl R hR`, using `affinePart_exists_good_slope` and
`Mod3e.disjoint_tribes_shrunk_zero_ge`. -/
theorem affinePart_hhigh_of_numeric (k_p w_cl R s₀ q : ℕ) (ε : ℝ)
    (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))))
    (hGbad : (Finset.univ \ G).card ≤ q)
    (hqR : q ^ 2 < R)
    (hhigh_num :
      let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
      (((B_cl + q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      Real.exp (-2 * (B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) *
        (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w_cl - 1)))) :
    let C := affinePartClause k_p w_cl R hR
    ∃ r : Fin R,
      let C' : Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)) →
          Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)))).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1),
          (Nat.choose (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)) j : ℝ) <
      1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)))),
          clauseTrue C' b z) := by
  intro C
  let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
  have hBad_lt : (Finset.univ \ G).card ^ 2 < R :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hGbad 2) hqR
  obtain ⟨r, hr_touched, hr_width⟩ :=
    affinePart_exists_good_slope k_p w_cl R hR hw_pos hw_le G hBad_lt
  refine ⟨r, ?_⟩
  dsimp only
  let C' : Fin B_cl → Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))) := fun b => C r b ∩ G
  have hdisj : ∀ i j : Fin B_cl, i ≠ j → Disjoint (C r i) (C r j) :=
    fun i j hij => affinePartClause_disjoint k_p w_cl R hR hw_pos hw_le r hij
  have hcard : ∀ i : Fin B_cl, (C r i).card = w_cl :=
    fun i => affinePartClause_card k_p w_cl R hR hw_pos hw_le r i
  have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin B_cl)), ∀ j ∈ (Finset.univ : Finset (Fin B_cl)),
      i ≠ j → Disjoint (C' i) (C' j) :=
    fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  -- Lower bound on RHS via `disjoint_tribes_shrunk_zero_ge`
  have hrhs : Real.exp (-2 * (B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) *
      (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w_cl - 1))) ≤
      1 - (FinDist.univUniform (α := Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue C' b z) :=
    disjoint_tribes_shrunk_zero_ge (C r) G w_cl 1 q hw_pos hdisj hcard (hr_touched.trans hGbad) hr_width
  -- Upper bound on `∑ b, 1 / 2^(C' b).card` by `(B_cl + q) / 2^w_cl`
  have hsum_C' : ∑ b : Fin B_cl, (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤
      ((B_cl + q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl) := by
    let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
    let Touched := Finset.univ.filter (fun b : Fin B_cl => ¬ (C r b ⊆ G))
    have hsplit : ∑ b : Fin B_cl, (1 : ℝ) / (2 : ℝ) ^ (C' b).card =
        (∑ b ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C' b).card) +
        (∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card) := by
      rw [← Finset.sum_union]
      · congr 1; ext b; simp [Good, Touched, em]
      · rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit]
    have hGood_sum : ∑ b ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C' b).card =
        (Good.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl) := by
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      have hsub : C r b ⊆ G := (Finset.mem_filter.mp hb).2
      have heq : C' b = C r b := Finset.inter_eq_left.mpr hsub
      rw [heq, hcard b]
    have hTouched_sum : ∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤
        (Touched.card : ℝ) * (2 * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) := by
      calc ∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card
          ≤ ∑ _b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (w_cl - 1) := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (hr_width b))
        _ = (Touched.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w_cl - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Touched.card : ℝ) * (2 * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) := by
            congr 1
            have hw_eq : (2 : ℝ) ^ w_cl = 2 * (2 : ℝ) ^ (w_cl - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ, mul_comm]
            rw [hw_eq]
            field_simp
    have hpart : Good.card + Touched.card = B_cl := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : Good ∪ Touched = Finset.univ := by ext b; simp [Good, Touched, em]
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have ht_le : (Touched.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_touched.trans hGbad
    have hpartR : (Good.card : ℝ) + (Touched.card : ℝ) = (B_cl : ℝ) := by exact_mod_cast hpart
    have hpow_nn : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w_cl := by positivity
    rw [hGood_sum, Nat.cast_add]
    nlinarith
  -- Upper bound on tail sum via `disjoint_tribes_tail_le`
  have htail : ∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard (s₀ + 1),
        (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card ≤
      (((B_cl + q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((s₀ + 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀' hfac_pos]
    refine (disjoint_tribes_tail_le C' Finset.univ (s₀ + 1) hdisj').trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hsum_C' _
  linarith

/-- **End-to-End Numeric Rectangle Disperser for Row-Tagged Strong Extractor + `affinePartClause`**:
Combines `strongExt_tagged_good_y_exists`, `affinePart_hlow_of_numeric`,
`affinePart_hhigh_of_numeric`, `cz16_disperser_of_good_inj_rows`, and Codex's shared `hcodex`
interface into a single theorem taking ONLY closed-form numeric inequalities (`hq`, `hqR`,
`hlow_num`, `hhigh_num`). -/
theorem cz16_affinePart_tagged_disperser
    {α β Seed₂ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq Seed₂]
    (k_p w_cl R s₀ t q : ℕ) (β₀ ε₁ ε : ℝ)
    (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (hε : 0 ≤ ε) (heven : Even s₀) (ht : (s₀ + 1) * w_cl ≤ t)
    (A : Finset α) (hA : A.Nonempty) (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → β → Seed₂)
    (nmExt : α → Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) × Seed₂ → Bool)
    (Bad : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) × Seed₂))
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad.card : ℝ) /
      (Fintype.card (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) × Seed₂) : ℝ) ≤ β₀)
    (hq : ((2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p) : ℕ) : ℝ) * (β₀ + ε₁) < (q + 1 : ℝ))
    (hqR : q ^ 2 < R)
    (hcodex : ∀ (y₀ : β) (G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)))),
      (∀ r ∈ G, (r, Ext r y₀) ∉ Bad) →
      Set.InjOn (fun r => (r, Ext r y₀)) (G : Set (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)))) →
      ∀ I : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))), I ⊆ G → I.card ≤ t →
        FinDist.tvd (((FinDist.uniform A hA).map (fun x r => nmExt x (r, Ext r y₀))).restrict I)
          FinDist.univUniform ≤ ε)
    (hlow_num :
      let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
      (R : ℝ) * (Real.exp (-((B_cl - q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) +
        ((B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ)) < 1)
    (hhigh_num :
      let B_cl := 2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)
      (((B_cl + q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      Real.exp (-2 * (B_cl : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w_cl)) *
        (1 - (q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w_cl - 1)))) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool (affinePartClause k_p w_cl R hR) (fun r => nmExt x (r, Ext r y)) = b := by
  have : NeZero (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) := ⟨by positivity⟩
  obtain ⟨y₀, hy₀B, G, hGgood, hGinj, hGbad⟩ :=
    strongExt_tagged_good_y_exists B hB Ext Bad β₀ ε₁ q hExt hdens hq
  exact cz16_disperser_of_good_inj_rows A hA B (fun y r => (r, Ext r y)) nmExt Bad
    (affinePartClause k_p w_cl R hR) w_cl s₀ t ε hε heven
    (fun r b => le_of_eq (affinePartClause_card k_p w_cl R hR hw_pos hw_le r b)) ht
    y₀ hy₀B G hGgood hGinj (hcodex y₀ G)
    (affinePart_hlow_of_numeric k_p w_cl R s₀ q ε hR hw_pos hw_le hε G hGbad hlow_num)
    (affinePart_hhigh_of_numeric k_p w_cl R s₀ q ε hR hw_pos hw_le G hGbad hqR hhigh_num)

end AffinePartNumeric

end Erdos78CZ16

end

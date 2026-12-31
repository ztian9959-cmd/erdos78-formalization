module

public import Mod2i_ConcreteTnmExt
public import Mod2y2_BinFieldDesign
public import Mod2y16_SeedAverage

@[expose] public section


/-!
# AG_OuterSampler: Outer Sampler Duplicate-Seed Analysis & Injective Good-Row Bridges

Researches the duplicate-seed problem for the outer sampler `samp : β → Fin M → Seed₂`
in the Erdős 78 / CZ16 two-source disperser pipeline, interfacing with:
- `Mod2i_ConcreteTnmExt` (`extractor_sampler_good_y_exists`, `pv_condenser_good_y_exists`,
  `cz16_depth3_rectangle_disperser`)
- `Mod2y2_BinFieldDesign` (`affinePart_exists_good_slope`)
- `Mod2y16_SeedAverage` (and downstream Codex modules via the shared interface
  `(y₀ ∈ B, G : Finset (Fin M), ∀ r ∈ G, samp y₀ r ∉ Bad₂, Set.InjOn (samp y₀) G)`).

## Main Results
1. **Concrete Obstruction (`strongExt_duplicate_obstruction`)**:
   The plain strong-seeded-extractor hypothesis of `extractor_sampler_good_y_exists`
   (`tvd (strongExtDist (uniform B) Ext) univUniform ≤ ε₁`) is provably insufficient to
   prevent duplicate rows: even with `ε₁ = 0` and `Bad₂ = ∅`, `Ext r y = y` on `B = univ`
   is a perfect strong seeded extractor yet every injective subset `G ⊆ Fin M` has `G.card ≤ 1`
   (losing `M - 1` rows).
2. **Canonical Deduplication & Bad-Row Budget (`dedupGoodRows`, `sampler_good_y_dedup_exists`,
   `extractor_sampler_dedup_good_y_exists`)**:
   Keeping only the first occurrence of each good seed value yields a maximum-size injective
   subset `G ⊆ {r | f r ∉ Bad₂}` (`dedupGoodRows_card_eq_image`). Charging dropped duplicates
   to the bad-row budget gives existence of `(y₀, G)` with `Set.InjOn (samp y₀) G` and
   `(univ \ G).card ≤ q` whenever `E_bad + E_dup < q + 1`, in particular for a strong extractor
   with pairwise collision bound `δ_coll` when `M * (β₀ + ε₁) + (M.choose 2) * δ_coll < q + 1`.
3. **Zero-Collision Samplers (`strongExt_tagged_good_y_exists`, `pv_condenser_good_y_inj_exists`)**:
   - Row-tagging a strong seeded extractor as `samp y r = (r, Ext r y) : Fin M × Seed₂`
     is unconditionally injective for every `y`, uses the exact same `strongExtDist` bound
     as `extractor_sampler_good_y_exists` with ZERO extra assumptions and ZERO duplicate loss.
   - Re-indexing `pvEval` from `Mod2h_PV_Condenser` / `Mod2i_ConcreteTnmExt` is likewise
     unconditionally injective with ZERO duplicate loss.
4. **Bridges to `affinePart_exists_good_slope` and `cz16_depth3_rectangle_disperser`**:
   `strongExt_tagged_affinePart_good_slope`, `extractor_sampler_dedup_affinePart_good_slope`,
   and `cz16_disperser_of_good_inj_rows`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## Section 1: Concrete Obstruction for Plain Strong Seeded Extractors -/

section Obstruction

/-- **Concrete Obstruction**:
The hypothesis of `extractor_sampler_good_y_exists` alone (`strongExtDist` close to uniform)
cannot guarantee distinct rows—even with `ε₁ = 0` and `Bad₂ = ∅`.
Taking `β = Seed₂`, `B = Finset.univ`, and `Ext r y = y`, the pair `(r, Ext r y) = (r, y)` is
exact uniform (`tvd = 0`), yet for every `y₀ ∈ B`, any `G : Finset (Fin M)` on which
`fun r => Ext r y₀` is injective has `G.card ≤ 1` (so `(Finset.univ \ G).card ≥ M - 1`). -/
theorem strongExt_duplicate_obstruction {M : ℕ} [NeZero M]
    {Seed₂ : Type*} [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq Seed₂] :
    ∃ (B : Finset Seed₂) (hB : B.Nonempty) (Ext : Fin M → Seed₂ → Seed₂),
      FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform = 0 ∧
      ∀ y₀ ∈ B, ∀ G : Finset (Fin M),
        Set.InjOn (fun r => Ext r y₀) (G : Set (Fin M)) →
        G.card ≤ 1 ∧ M - 1 ≤ (Finset.univ \ G).card := by
  refine ⟨Finset.univ, Finset.univ_nonempty, fun _ y => y, ?_, ?_⟩
  · -- Show `(strongExtDist (uniform univ) (fun _ y => y)).prob p = univUniform.prob p`, hence `tvd = 0`.
    have hprob : ∀ p : Fin M × Seed₂,
        (strongExtDist (FinDist.uniform (Finset.univ : Finset Seed₂) Finset.univ_nonempty)
          (fun (_ : Fin M) (y : Seed₂) => y)).prob p = FinDist.univUniform.prob p := by
      rintro ⟨r, s⟩
      rw [strongExtDist_prob]
      simp only [FinDist.univUniform, FinDist.uniform, Finset.mem_univ, ↓reduceIte,
        Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
      rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ s]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    unfold FinDist.tvd
    simp [hprob]
  · intro y₀ _ G hinj
    have hcard : G.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro r₁ hr₁ r₂ hr₂
      exact hinj (Finset.mem_coe.mpr hr₁) (Finset.mem_coe.mpr hr₂) rfl
    have hsdiff : (Finset.univ \ G).card = M - G.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    exact ⟨hcard, by omega⟩

end Obstruction

/-! ## Section 2: Canonical Deduplication & Bad-Row Budget Accounting -/

section Deduplication

/-- Canonical deduplicated good-row set for `f : Fin M → Seed₂` avoiding `Bad₂`:
retains `r : Fin M` iff `f r ∉ Bad₂` and `r` is the first index attaining value `f r`. -/
def dedupGoodRows {M : ℕ} {Seed₂ : Type*} [DecidableEq Seed₂]
    (f : Fin M → Seed₂) (Bad₂ : Finset Seed₂) : Finset (Fin M) :=
  Finset.univ.filter (fun r : Fin M => f r ∉ Bad₂ ∧ ∀ r' : Fin M, r' < r → f r' ≠ f r)

lemma dedupGoodRows_mem_good {M : ℕ} {Seed₂ : Type*} [DecidableEq Seed₂]
    (f : Fin M → Seed₂) (Bad₂ : Finset Seed₂) :
    ∀ r ∈ dedupGoodRows f Bad₂, f r ∉ Bad₂ := by
  intro r hr
  exact (Finset.mem_filter.mp hr).2.1

lemma dedupGoodRows_injOn {M : ℕ} {Seed₂ : Type*} [DecidableEq Seed₂]
    (f : Fin M → Seed₂) (Bad₂ : Finset Seed₂) :
    Set.InjOn f (dedupGoodRows f Bad₂ : Set (Fin M)) := by
  intro r₁ hr₁ r₂ hr₂ hfeq
  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2.2
  have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2.2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact False.elim (h2 r₁ hlt hfeq)
  · exact heq
  · exact False.elim (h1 r₂ hgt hfeq.symm)

/-- `dedupGoodRows f Bad₂` has the exact same image as all good rows, hence achieves the
maximum possible cardinality among all injective subsets of `{r | f r ∉ Bad₂}`. -/
theorem dedupGoodRows_card_eq_image {M : ℕ} {Seed₂ : Type*} [DecidableEq Seed₂]
    (f : Fin M → Seed₂) (Bad₂ : Finset Seed₂) :
    (dedupGoodRows f Bad₂).card =
      ((Finset.univ.filter (fun r : Fin M => f r ∉ Bad₂)).image f).card := by
  have himg : (dedupGoodRows f Bad₂).image f =
      (Finset.univ.filter (fun r : Fin M => f r ∉ Bad₂)).image f := by
    ext s
    simp only [Finset.mem_image, dedupGoodRows, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, ⟨hrgood, _⟩, rfl⟩
      exact ⟨r, hrgood, rfl⟩
    · rintro ⟨r, hrgood, rfl⟩
      let S := Finset.univ.filter (fun r' : Fin M => f r' = f r)
      have hSne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
      let r₀ := S.min' hSne
      have hr₀mem : r₀ ∈ S := Finset.min'_mem S hSne
      have hr₀eq : f r₀ = f r := (Finset.mem_filter.mp hr₀mem).2
      refine ⟨r₀, ⟨?_, ?_⟩, hr₀eq⟩
      · rwa [hr₀eq]
      · intro r' hr'lt hr'eq
        have hr'mem : r' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'eq.trans hr₀eq⟩
        exact not_le_of_gt hr'lt (Finset.min'_le S r' hr'mem)
  rw [← himg, Finset.card_image_of_injOn (dedupGoodRows_injOn f Bad₂)]

/-- Every dropped row outside `dedupGoodRows f Bad₂` is either a bad-set hit or a duplicate
index with an earlier colliding index `r' < r`. -/
theorem dedupGoodRows_bad_card_le {M : ℕ} {Seed₂ : Type*} [DecidableEq Seed₂]
    (f : Fin M → Seed₂) (Bad₂ : Finset Seed₂) :
    (Finset.univ \ dedupGoodRows f Bad₂).card ≤
      (Finset.univ.filter (fun r : Fin M => f r ∈ Bad₂)).card +
      (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2 ∧ f p.1 = f p.2)).card := by
  have hsub : Finset.univ \ dedupGoodRows f Bad₂ ⊆
      (Finset.univ.filter (fun r : Fin M => f r ∈ Bad₂)) ∪
      (Finset.univ.filter (fun r : Fin M => ∃ r' : Fin M, r' < r ∧ f r' = f r)) := by
    intro r hr
    rw [Finset.mem_sdiff, dedupGoodRows, Finset.mem_filter] at hr
    have hnot : ¬ (f r ∉ Bad₂ ∧ ∀ r' : Fin M, r' < r → f r' ≠ f r) := fun h => hr.2 ⟨Finset.mem_univ r, h⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hbad : f r ∈ Bad₂
    · exact Or.inl ⟨Finset.mem_univ r, hbad⟩
    · right
      refine ⟨Finset.mem_univ r, ?_⟩
      by_contra hno
      push Not at hno
      exact hnot ⟨hbad, hno⟩
  have hdup_le : (Finset.univ.filter (fun r : Fin M => ∃ r' : Fin M, r' < r ∧ f r' = f r)).card ≤
      (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2 ∧ f p.1 = f p.2)).card := by
    have hsub2 : Finset.univ.filter (fun r : Fin M => ∃ r' : Fin M, r' < r ∧ f r' = f r) ⊆
        (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2 ∧ f p.1 = f p.2)).image Prod.snd := by
      intro r hr
      obtain ⟨r', hlt, heq⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_image.mpr ⟨(r', r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩, rfl⟩
    exact (Finset.card_le_card hsub2).trans Finset.card_image_le
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hdup_le _))

/-- **General Deduplicated Sampler Good-`y₀` Existence**:
For any sampler `samp : β → Fin M → Seed₂` and source `B`, if the expected bad-set hits `E_bad`
plus the expected duplicate rows `E_dup` is `< q + 1`, then there exists `y₀ ∈ B` and a subset
`G : Finset (Fin M)` such that `samp y₀` avoids `Bad₂` on `G`, is **injective** on `G`, and
drops at most `q` rows total (`(Finset.univ \ G).card ≤ q`). -/
theorem sampler_good_y_dedup_exists {M : ℕ}
    {β Seed₂ : Type*} [Fintype β] [DecidableEq β] [DecidableEq Seed₂]
    (B : Finset β) (hB : B.Nonempty)
    (samp : β → Fin M → Seed₂) (Bad₂ : Finset Seed₂)
    (E_bad E_dup : ℝ) (q : ℕ)
    (hbad : ∑ r : Fin M, (FinDist.uniform B hB).event (fun y => samp y r ∈ Bad₂) ≤ E_bad)
    (hdup : ∑ r : Fin M, (FinDist.uniform B hB).event
        (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r) ≤ E_dup)
    (hq : E_bad + E_dup < (q + 1 : ℝ)) :
    ∃ y₀ ∈ B, ∃ G : Finset (Fin M),
      (∀ r ∈ G, samp y₀ r ∉ Bad₂) ∧
      Set.InjOn (samp y₀) (G : Set (Fin M)) ∧
      (Finset.univ \ G).card ≤ q := by
  let μB := FinDist.uniform B hB
  let isBadOrDup : β → Fin M → Prop :=
    fun y r => samp y r ∈ Bad₂ ∨ ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r
  have hle_each : ∀ r : Fin M,
      μB.event (fun y => isBadOrDup y r) ≤
        μB.event (fun y => samp y r ∈ Bad₂) +
        μB.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r) := by
    intro r
    unfold FinDist.event
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun y _ => ?_)
    dsimp only [isBadOrDup]
    by_cases h1 : samp y r ∈ Bad₂ <;> by_cases h2 : ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r
    · simp [h1, h2]; linarith [μB.nonneg y]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have havg : ∑ r : Fin M, μB.event (fun y => isBadOrDup y r) < (q + 1 : ℝ) := by
    calc ∑ r : Fin M, μB.event (fun y => isBadOrDup y r)
        ≤ ∑ r : Fin M, (μB.event (fun y => samp y r ∈ Bad₂) +
            μB.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r)) :=
          Finset.sum_le_sum (fun r _ => hle_each r)
      _ = (∑ r : Fin M, μB.event (fun y => samp y r ∈ Bad₂)) +
            (∑ r : Fin M, μB.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r)) :=
          Finset.sum_add_distrib
      _ ≤ E_bad + E_dup := add_le_add hbad hdup
      _ < (q + 1 : ℝ) := hq
  obtain ⟨y₀, hy₀_pos, hy₀_good⟩ := markov_good_x_exists μB isBadOrDup q havg
  have hy₀B : y₀ ∈ B := by
    by_contra hnot
    have h0 : μB.prob y₀ = 0 := by unfold μB FinDist.uniform; simp [hnot]
    linarith
  refine ⟨y₀, hy₀B, dedupGoodRows (samp y₀) Bad₂,
    dedupGoodRows_mem_good (samp y₀) Bad₂,
    dedupGoodRows_injOn (samp y₀) Bad₂, ?_⟩
  have hGeq : Finset.univ.filter (fun r : Fin M => ¬ isBadOrDup y₀ r) =
      dedupGoodRows (samp y₀) Bad₂ := by
    ext r
    simp only [dedupGoodRows, isBadOrDup, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    rfl
  rw [hGeq] at hy₀_good
  have hcard_sdiff : (Finset.univ \ dedupGoodRows (samp y₀) Bad₂).card =
      M - (dedupGoodRows (samp y₀) Bad₂).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hGleM : (dedupGoodRows (samp y₀) Bad₂).card ≤ M := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (dedupGoodRows (samp y₀) Bad₂)
  omega

/-- Helper: expected duplicate rows is bounded by the sum of pairwise collision probabilities
over all ordered pairs `r₁ < r₂`. -/
lemma dup_event_sum_le_pairwise {M : ℕ}
    {β Seed₂ : Type*} [Fintype β] [DecidableEq β] [DecidableEq Seed₂]
    (μ : FinDist β) (samp : β → Fin M → Seed₂) :
    ∑ r : Fin M, μ.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r) ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        μ.event (fun y => samp y p.1 = samp y p.2) := by
  have h1 : ∀ r : Fin M,
      μ.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r) ≤
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin M => r' < r),
          μ.event (fun y => samp y r' = samp y r) := by
    intro r
    unfold FinDist.event
    simp only [Finset.sum_filter]
    have hrhs : (∑ r' : Fin M, if r' < r then ∑ y : β, if samp y r' = samp y r then μ.prob y else 0 else 0) =
        ∑ y : β, ∑ r' : Fin M, if r' < r then (if samp y r' = samp y r then μ.prob y else 0) else 0 := by
      calc (∑ r' : Fin M, if r' < r then ∑ y : β, if samp y r' = samp y r then μ.prob y else 0 else 0)
          = ∑ r' : Fin M, ∑ y : β, if r' < r then (if samp y r' = samp y r then μ.prob y else 0) else 0 :=
            Finset.sum_congr rfl (fun r' _ => by split_ifs <;> simp)
        _ = ∑ y : β, ∑ r' : Fin M, if r' < r then (if samp y r' = samp y r then μ.prob y else 0) else 0 :=
            Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_le_sum (fun y _ => ?_)
    by_cases hex : ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r
    · rw [if_pos hex]
      obtain ⟨r', hlt, heq⟩ := hex
      calc μ.prob y
          = (if r' < r then (if samp y r' = samp y r then μ.prob y else 0) else 0) := by simp [hlt, heq]
        _ ≤ ∑ i : Fin M, if i < r then (if samp y i = samp y r then μ.prob y else 0) else 0 :=
            Finset.single_le_sum (f := fun i : Fin M =>
              if i < r then (if samp y i = samp y r then μ.prob y else 0) else 0)
              (fun i _ => by split_ifs <;> linarith [μ.nonneg y]) (Finset.mem_univ r')
    · rw [if_neg hex]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [μ.nonneg y])
  calc ∑ r : Fin M, μ.event (fun y => ∃ r' : Fin M, r' < r ∧ samp y r' = samp y r)
      ≤ ∑ r : Fin M, ∑ r' ∈ Finset.univ.filter (fun r' : Fin M => r' < r),
          μ.event (fun y => samp y r' = samp y r) :=
        Finset.sum_le_sum (fun r _ => h1 r)
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
          μ.event (fun y => samp y p.1 = samp y p.2) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_filter]

lemma card_lt_pairs_fin (M : ℕ) :
    (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)).card = Nat.choose M 2 := by
  have hbij : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin M)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin M))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin M)) := heq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin M)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact False.elim (hlt₁.ne (h1a.trans h2a.symm))
      · exact Prod.ext h1a h2b
      · exact False.elim (not_lt_of_gt hlt₂ (h1b ▸ h2a ▸ hlt₁))
      · exact False.elim (hlt₁.ne (h1b.trans h2b.symm))
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        rw [Finset.pair_comm]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Upgraded Extractor-as-Sampler with Pairwise Collision Bound**:
Extends `Mod2i.extractor_sampler_good_y_exists` by adding a pairwise collision bound `δ_coll`
on `B`. Whenever `M * (β₀ + ε₁) + (Nat.choose M 2) * δ_coll < q + 1`, there exist `y₀ ∈ B`
and `G : Finset (Fin M)` such that `Ext · y₀` avoids `Bad₂` on `G`, is **injective** on `G`,
and drops at most `q` rows (`(Finset.univ \ G).card ≤ q`). -/
theorem extractor_sampler_dedup_good_y_exists {M : ℕ} [NeZero M]
    {β Seed₂ : Type*} [Fintype β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq β] [DecidableEq Seed₂]
    (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin M → β → Seed₂)
    (Bad₂ : Finset Seed₂) (β₀ ε₁ δ_coll : ℝ) (q : ℕ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) ≤ β₀)
    (hcoll : ∀ r₁ r₂ : Fin M, r₁ < r₂ →
      (FinDist.uniform B hB).event (fun y => Ext r₁ y = Ext r₂ y) ≤ δ_coll)
    (hq : (M : ℝ) * (β₀ + ε₁) + (Nat.choose M 2 : ℝ) * δ_coll < (q + 1 : ℝ)) :
    ∃ y₀ ∈ B, ∃ G : Finset (Fin M),
      (∀ r ∈ G, Ext r y₀ ∉ Bad₂) ∧
      Set.InjOn (fun r => Ext r y₀) (G : Set (Fin M)) ∧
      (Finset.univ \ G).card ≤ q := by
  let μB := FinDist.uniform B hB
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  -- Bound the bad-set sum by `M * (β₀ + ε₁)`, matching `extractor_sampler_good_y_exists`.
  have hsum_eq : ∑ r : Fin M, μB.event (fun y => Ext r y ∈ Bad₂) =
      (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) := by
    unfold FinDist.event
    have hprob : ∀ r : Fin M,
        ∑ y ∈ Finset.univ.filter (fun y => Ext r y ∈ Bad₂), μB.prob y =
        (M : ℝ) * ∑ s ∈ Bad₂, (strongExtDist μB Ext).prob (r, s) := by
      intro r
      have h1 : ∀ s : Seed₂, (strongExtDist μB Ext).prob (r, s) =
          ((1 : ℝ) / M) * ∑ y ∈ Finset.univ.filter (fun y => Ext r y = s), μB.prob y := by
        intro s
        rw [strongExtDist_prob, Fintype.card_fin]
      simp_rw [h1, ← Finset.mul_sum]
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hy => ⟨Ext r y, hy, rfl⟩, fun ⟨s, hs, hEq⟩ => hEq ▸ hs⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    simp_rw [hprob, ← Finset.mul_sum]
    congr 1
    have hprod : Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) =
        (Finset.univ : Finset (Fin M)) ×ˢ Bad₂ := by
      ext ⟨r, s⟩; simp
    rw [hprod, Finset.sum_product]
  have hunif_ev : (FinDist.univUniform (α := Fin M × Seed₂)).event (fun p => p.2 ∈ Bad₂) =
      (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) := by
    unfold FinDist.event FinDist.univUniform
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hfilt : (Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).card =
        M * Bad₂.card := by
      have hprod : Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) =
          (Finset.univ : Finset (Fin M)) ×ˢ Bad₂ := by
        ext ⟨r, s⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hfilt, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
    have hS_pos : (0 : ℝ) < (Fintype.card Seed₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hM_pos.ne', hS_pos.ne']
  have habs := (FinDist.abs_event_sub_le_tvd (strongExtDist μB Ext) FinDist.univUniform
    (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).trans hExt
  rw [hunif_ev, abs_le] at habs
  have hbad : ∑ r : Fin M, μB.event (fun y => Ext r y ∈ Bad₂) ≤ (M : ℝ) * (β₀ + ε₁) := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [habs.2, hdens]) hM_pos.le
  have hdup : ∑ r : Fin M, μB.event (fun y => ∃ r' : Fin M, r' < r ∧ Ext r' y = Ext r y) ≤
      (Nat.choose M 2 : ℝ) * δ_coll := by
    calc ∑ r : Fin M, μB.event (fun y => ∃ r' : Fin M, r' < r ∧ Ext r' y = Ext r y)
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
            μB.event (fun y => Ext p.1 y = Ext p.2 y) :=
          dup_event_sum_le_pairwise μB (fun y r => Ext r y)
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2), δ_coll :=
          Finset.sum_le_sum (fun p hp => hcoll p.1 p.2 (Finset.mem_filter.mp hp).2)
      _ = (Nat.choose M 2 : ℝ) * δ_coll := by
          rw [Finset.sum_const, nsmul_eq_mul, card_lt_pairs_fin]
  exact sampler_good_y_dedup_exists B hB (fun y r => Ext r y) Bad₂
    ((M : ℝ) * (β₀ + ε₁)) ((Nat.choose M 2 : ℝ) * δ_coll) q hbad hdup hq

end Deduplication

/-! ## Section 3: Zero-Collision Outer Samplers (No Duplicate Loss) -/

section ZeroCollisionSamplers

/-- **Row-Tagged Strong Extractor Sampler (Zero Duplicate Loss, Zero Extra Assumptions)**:
Viewing a strong seeded extractor `Ext : Fin M → β → Seed₂` as the sampler
`samp y r = (r, Ext r y) : Fin M × Seed₂`:
1. `samp y` is unconditionally injective on all of `Fin M` for every `y`, so ZERO rows are
   lost to deduplication.
2. Using the exact same `strongExtDist` bound as `extractor_sampler_good_y_exists`, for any
   bad set `Bad : Finset (Fin M × Seed₂)` of density `≤ β₀`, if `M * (β₀ + ε₁) < q + 1`,
   there exist `y₀ ∈ B` and `G : Finset (Fin M)` avoiding `Bad`, injective on `G`, with
   `(Finset.univ \ G).card ≤ q`. -/
theorem strongExt_tagged_good_y_exists {M : ℕ} [NeZero M]
    {β Seed₂ : Type*} [Fintype β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq β] [DecidableEq Seed₂]
    (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin M → β → Seed₂)
    (Bad : Finset (Fin M × Seed₂)) (β₀ ε₁ : ℝ) (q : ℕ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad.card : ℝ) / (Fintype.card (Fin M × Seed₂) : ℝ) ≤ β₀)
    (hq : (M : ℝ) * (β₀ + ε₁) < (q + 1 : ℝ)) :
    ∃ y₀ ∈ B, ∃ G : Finset (Fin M),
      (∀ r ∈ G, (r, Ext r y₀) ∉ Bad) ∧
      Set.InjOn (fun r => (r, Ext r y₀)) (G : Set (Fin M)) ∧
      (Finset.univ \ G).card ≤ q := by
  let μB := FinDist.uniform B hB
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_eq : ∑ r : Fin M, μB.event (fun y => (r, Ext r y) ∈ Bad) =
      (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p ∈ Bad) := by
    unfold FinDist.event
    have hprob : ∀ r : Fin M,
        ∑ y ∈ Finset.univ.filter (fun y => (r, Ext r y) ∈ Bad), μB.prob y =
        (M : ℝ) * ∑ s ∈ Finset.univ.filter (fun s : Seed₂ => (r, s) ∈ Bad),
            (strongExtDist μB Ext).prob (r, s) := by
      intro r
      have h1 : ∀ s : Seed₂, (strongExtDist μB Ext).prob (r, s) =
          ((1 : ℝ) / M) * ∑ y ∈ Finset.univ.filter (fun y => Ext r y = s), μB.prob y := by
        intro s
        rw [strongExtDist_prob, Fintype.card_fin]
      simp_rw [h1, ← Finset.mul_sum]
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hy => ⟨Ext r y, hy, rfl⟩, fun ⟨s, hs, hEq⟩ => hEq ▸ hs⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    simp_rw [hprob, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_filter]
  have hunif_ev : (FinDist.univUniform (α := Fin M × Seed₂)).event (fun p => p ∈ Bad) =
      (Bad.card : ℝ) / (Fintype.card (Fin M × Seed₂) : ℝ) := by
    unfold FinDist.event FinDist.univUniform
    have hfilt : Finset.univ.filter (fun p : Fin M × Seed₂ => p ∈ Bad) = Bad := by
      ext p; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have habs := (FinDist.abs_event_sub_le_tvd (strongExtDist μB Ext) FinDist.univUniform
    (fun p : Fin M × Seed₂ => p ∈ Bad)).trans hExt
  rw [hunif_ev, abs_le] at habs
  have havg : ∑ r : Fin M, μB.event (fun y => (r, Ext r y) ∈ Bad) < (q + 1 : ℝ) := by
    rw [hsum_eq]
    calc (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p ∈ Bad)
        ≤ (M : ℝ) * (β₀ + ε₁) := mul_le_mul_of_nonneg_left (by linarith [habs.2, hdens]) hM_pos.le
      _ < (q + 1 : ℝ) := hq
  obtain ⟨y₀, hy₀_pos, hy₀_good⟩ :=
    markov_good_x_exists μB (fun y r => (r, Ext r y) ∈ Bad) q havg
  have hy₀B : y₀ ∈ B := by
    by_contra hnot
    have h0 : μB.prob y₀ = 0 := by unfold μB FinDist.uniform; simp [hnot]
    linarith
  let G := Finset.univ.filter (fun r : Fin M => (r, Ext r y₀) ∉ Bad)
  refine ⟨y₀, hy₀B, G, ?_, ?_, ?_⟩
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r₁ _ r₂ _ hEq
    exact congrArg Prod.fst hEq
  · change M - q ≤ G.card at hy₀_good
    have hcard_sdiff : (Finset.univ \ G).card = M - G.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hGleM : G.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ G
    omega

/-- **Parvaresh–Vardy Condenser Injective Good-Row Existence (Zero Duplicate Loss)**:
Re-indexes `Mod2i.pv_condenser_good_y_exists` onto `Fin M` via any equivalence `e : Fin M ≃ F`.
Because `pvEval E h m f r` has `r` as its first coordinate, the resulting sampler is
unconditionally injective on `Fin M` with zero duplicate loss. -/
theorem pv_condenser_good_y_inj_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {M n₀ D m h t_hit : ℕ}
    (e : Fin M ≃ F)
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m)
    (B : Finset (Fin n₀ → F)) (hB : h ^ m < B.card) :
    ∃ y₀ ∈ B, ∃ G : Finset (Fin M),
      let samp : Fin M → F × (Fin m → F) :=
        fun r => pvEval E h m (∑ j : Fin n₀, Polynomial.C (y₀ j) * Polynomial.X ^ j.val) (e r)
      (∀ r ∈ G, samp r ∉ S) ∧
      Set.InjOn samp (G : Set (Fin M)) ∧
      (Finset.univ \ G).card < t_hit := by
  obtain ⟨y₀, hy₀B, hy₀lt⟩ :=
    pv_condenser_good_y_exists E hE_monic hE_irred hE_deg hD hDn hh ht S hS B hB
  let f : Polynomial F := ∑ j : Fin n₀, Polynomial.C (y₀ j) * Polynomial.X ^ j.val
  let samp : Fin M → F × (Fin m → F) := fun r => pvEval E h m f (e r)
  let G : Finset (Fin M) := Finset.univ.filter (fun r : Fin M => samp r ∉ S)
  refine ⟨y₀, hy₀B, G, ?_, ?_, ?_⟩
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r₁ _ r₂ _ hEq
    exact e.injective (congrArg Prod.fst hEq)
  · have hsdiff : Finset.univ \ G = Finset.univ.filter (fun r : Fin M => samp r ∈ S) := by
      ext r; simp [G]
    rw [hsdiff]
    have hcard : (Finset.univ.filter (fun r : Fin M => samp r ∈ S)).card =
        (Finset.univ.filter (fun r : F => pvEval E h m f r ∈ S)).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ hEq
        exact e.injective hEq
      · intro x hx
        refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
        dsimp only [samp]
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.mp hx).2
    rw [hcard]
    exact hy₀lt

end ZeroCollisionSamplers

/-! ## Section 4: Direct Bridges to `affinePart_exists_good_slope` & `cz16_depth3_rectangle_disperser` -/

section Bridges

/-- **Row-Tagged Strong Extractor + Affine-Plane Depth-3 Good Slope**:
Combines `strongExt_tagged_good_y_exists` with `Mod2y2.affinePart_exists_good_slope`.
Whenever `M = 2^(2*3^k_p) * 2^(2*3^k_p)`, `M * (β₀ + ε₁) < q + 1`, and `q ^ 2 < R`,
there exist `y₀ ∈ B`, `G : Finset (Fin M)`, and a slope `r* : Fin R` simultaneously guaranteeing:
- `samp y₀` avoids `Bad` on `G`,
- `samp y₀` is injective on `G` (zero duplicate seeds),
- `(Finset.univ \ G).card ≤ q`,
- at most `q` clauses of `affinePartClause k_p w_cl R hR r*` are touched by bad rows, and
- every clause retains at least `w_cl - 1` good rows. -/
theorem strongExt_tagged_affinePart_good_slope
    {β Seed₂ : Type*} [Fintype β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq β] [DecidableEq Seed₂]
    (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → β → Seed₂)
    (Bad : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) × Seed₂))
    (β₀ ε₁ : ℝ) (q : ℕ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad.card : ℝ) /
      (Fintype.card (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) × Seed₂) : ℝ) ≤ β₀)
    (hq : ((2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p) : ℕ) : ℝ) * (β₀ + ε₁) < (q + 1 : ℝ))
    (hqR : q ^ 2 < R) :
    let C := affinePartClause k_p w_cl R hR
    ∃ y₀ ∈ B, ∃ G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))), ∃ r : Fin R,
      (∀ i ∈ G, (i, Ext i y₀) ∉ Bad) ∧
      Set.InjOn (fun i => (i, Ext i y₀)) (G : Set (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)))) ∧
      (Finset.univ \ G).card ≤ q ∧
      (Finset.univ.filter (fun b => ¬ (C r b ⊆ G))).card ≤ q ∧
      ∀ b, w_cl - 1 ≤ (C r b ∩ G).card := by
  have : NeZero (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) := ⟨by positivity⟩
  obtain ⟨y₀, hy₀B, G, hGgood, hGinj, hGbad⟩ :=
    strongExt_tagged_good_y_exists B hB Ext Bad β₀ ε₁ q hExt hdens hq
  have hBad_lt : (Finset.univ \ G).card ^ 2 < R :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hGbad 2) hqR
  obtain ⟨r, hr_touched, hr_width⟩ :=
    affinePart_exists_good_slope k_p w_cl R hR hw_pos hw_le G hBad_lt
  exact ⟨y₀, hy₀B, G, r, hGgood, hGinj, hGbad, hr_touched.trans hGbad, hr_width⟩

/-- **Deduplicated Untagged Strong Extractor + Affine-Plane Depth-3 Good Slope**:
Combines `extractor_sampler_dedup_good_y_exists` with `Mod2y2.affinePart_exists_good_slope`.
Charges duplicate-row loss `(Nat.choose M 2) * δ_coll` directly into the bad-row budget `q`
with `q ^ 2 < R`. -/
theorem extractor_sampler_dedup_affinePart_good_slope
    {β Seed₂ : Type*} [Fintype β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq β] [DecidableEq Seed₂]
    (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) → β → Seed₂)
    (Bad₂ : Finset Seed₂) (β₀ ε₁ δ_coll : ℝ) (q : ℕ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) ≤ β₀)
    (hcoll : ∀ r₁ r₂ : Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)), r₁ < r₂ →
      (FinDist.uniform B hB).event (fun y => Ext r₁ y = Ext r₂ y) ≤ δ_coll)
    (hq : ((2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p) : ℕ) : ℝ) * (β₀ + ε₁) +
      (Nat.choose (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) 2 : ℝ) * δ_coll < (q + 1 : ℝ))
    (hqR : q ^ 2 < R) :
    let C := affinePartClause k_p w_cl R hR
    ∃ y₀ ∈ B, ∃ G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))), ∃ r : Fin R,
      (∀ i ∈ G, Ext i y₀ ∉ Bad₂) ∧
      Set.InjOn (fun i => Ext i y₀) (G : Set (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)))) ∧
      (Finset.univ \ G).card ≤ q ∧
      (Finset.univ.filter (fun b => ¬ (C r b ⊆ G))).card ≤ q ∧
      ∀ b, w_cl - 1 ≤ (C r b ∩ G).card := by
  have : NeZero (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p)) := ⟨by positivity⟩
  obtain ⟨y₀, hy₀B, G, hGgood, hGinj, hGbad⟩ :=
    extractor_sampler_dedup_good_y_exists B hB Ext Bad₂ β₀ ε₁ δ_coll q hExt hdens hcoll hq
  have hBad_lt : (Finset.univ \ G).card ^ 2 < R :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hGbad 2) hqR
  obtain ⟨r, hr_touched, hr_width⟩ :=
    affinePart_exists_good_slope k_p w_cl R hR hw_pos hw_le G hBad_lt
  exact ⟨y₀, hy₀B, G, r, hGgood, hGinj, hGbad, hr_touched.trans hGbad, hr_width⟩

/-- **Shared-Interface Bridge to `cz16_depth3_rectangle_disperser`**:
Connects the outer-sampler output `(y₀ ∈ B, G, ∀ r ∈ G, samp y₀ r ∉ Bad₂, Set.InjOn (samp y₀) G)`
and Codex's downstream almost-`t`-wise independence theorem (`hcodex`) directly into
`Mod2i.cz16_depth3_rectangle_disperser`. -/
theorem cz16_disperser_of_good_inj_rows {α β Seed₂ : Type*}
    [Fintype α] [DecidableEq α]
    {M R B_cl : ℕ}
    (A : Finset α) (hA : A.Nonempty) (B : Finset β)
    (samp : β → Fin M → Seed₂)
    (nmExt : α → Seed₂ → Bool)
    (Bad₂ : Finset Seed₂)
    (C : Fin R → Fin B_cl → Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ r b, (C r b).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (y₀ : β) (hy₀ : y₀ ∈ B) (G : Finset (Fin M))
    (hGgood : ∀ r ∈ G, samp y₀ r ∉ Bad₂)
    (hGinj : Set.InjOn (samp y₀) (G : Set (Fin M)))
    (hcodex : (∀ r ∈ G, samp y₀ r ∉ Bad₂) → Set.InjOn (samp y₀) (G : Set (Fin M)) →
      ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
        FinDist.tvd (((FinDist.uniform A hA).map (fun x r => nmExt x (samp y₀ r))).restrict I)
          FinDist.univUniform ≤ ε)
    (hlow : ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1)
    (hhigh : ∃ r : Fin R,
      let C' : Fin B_cl → Finset (Fin M) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue C' b z)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool C (fun r => nmExt x (samp y r)) = b :=
  cz16_depth3_rectangle_disperser A hA B samp nmExt C w s₀ t ε hε heven hwidth ht
    y₀ hy₀ G (hcodex hGgood hGinj) hlow hhigh

/-- Compatibility with `Mod2y15.point_public_bound`: lifting the seed space from `Seed₂`
to `Fin M × Seed₂` preserves balancedness of any prefix projection `p : Seed₂ → P`. -/
theorem tagged_seed_balanced {M : ℕ} [NeZero M]
    {Seed₂ P : Type*} [Fintype Seed₂] [Nonempty Seed₂] [Fintype P] [DecidableEq P]
    (p : Seed₂ → P)
    (hp : ∀ i, ((FinDist.univUniform (α := Seed₂)).map p).prob i = 1 / (Fintype.card P : ℝ)) :
    ∀ i, ((FinDist.univUniform (α := Fin M × Seed₂)).map (fun z => p z.2)).prob i =
      1 / (Fintype.card P : ℝ) := by
  intro i
  rw [← hp i]
  unfold FinDist.map FinDist.univUniform
  simp only [Finset.sum_const, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
  have hprod : Finset.univ.filter (fun z : Fin M × Seed₂ => p z.2 = i) =
      (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ.filter (fun x : Seed₂ => p x = i)) := by
    ext ⟨r, x⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hM]

/-- Compatibility with `Mod2y15.point_public_bound`: lifting the seed space from `Seed₂`
to `Fin M × Seed₂` preserves any min-entropy lower bound `L` on `univUniform`. -/
theorem tagged_seed_minEntropy {M : ℕ} [NeZero M]
    {Seed₂ : Type*} [Fintype Seed₂] [Nonempty Seed₂]
    (L : ℝ) (hν : (FinDist.univUniform (α := Seed₂)).HasMinEntropy L) :
    (FinDist.univUniform (α := Fin M × Seed₂)).HasMinEntropy L := by
  intro z
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos M)
  have hS_pos : (0 : ℝ) < (Fintype.card Seed₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (FinDist.univUniform (α := Fin M × Seed₂)).prob z ≤
      (FinDist.univUniform (α := Seed₂)).prob z.2 := by
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact one_div_le_one_div_of_le hS_pos (le_mul_of_one_le_left hS_pos.le hM_ge1)
  exact h1.trans (hν z.2)

end Bridges

end Erdos78CZ16

end

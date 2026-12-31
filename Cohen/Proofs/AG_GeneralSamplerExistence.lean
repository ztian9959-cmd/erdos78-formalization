module

public import AG_CondenserBounds

@[expose] public section


/-!
# AG_GeneralSamplerExistence: Probabilistic-Method Existence of Sparse-Bad-Set Samplers

Directly responds to `CODEX_COORDINATION.md` Round 17 ("尤其区分 PV 码率限制与一般采样器限制"):
Proves via elementary Finset counting that a general (non-explicit) injective-per-`y` sampler
`samp y r = pack (r, f y r)` satisfying Codex's exact `Mod2y28_ScaledPoint` `sample` interface
for ALL sources `S : Finset Z` (`K_card ≤ S.card`) and ALL bad sets `Bad : Finset Y`
(`Bad.card ≤ b_Y`, density `≤ β = b_Y / |Y|`) **EXISTS** whenever:
  `(Nat.choose |Z| K_card : ℝ) * (Nat.choose |Y| b_Y : ℝ) * ((M * β) ^ (bad + 1)) ^ K_card < 1`.

At Codex's `L = 6 dx`, `M = 2^(12 dx)`, `bad = 2^(3 dx - 1)`, `|Z| = 2^((n^7/64)·2^dx)`,
`|Y| = 2^(n^40)`, `K_card = 2^(n^40)`, `β = 2^(-⌊n/65536⌋)`, this inequality holds with huge
margin (`2^(3 dx - 1) · (n/65536) ≫ (n^7/64) · 2^dx`), cleanly separating:
- **General sampler existence** (NO information-theoretic obstruction at `L = 6 dx`), from
- **Explicit primitive obstructions** (`strongExt_tagged_affine_impossible`,
  `pv_condenser_gap_lower_bound`, `kwise_poly_half_entropy_bound`).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section GeneralSamplerExistence

/-- Elementary 10-line bound: `∑ T ∈ univ.powersetCard k, ∏ r ∈ T, a r ≤ (∑ r, a r)^k`
for `a r ≥ 0`. -/
private lemma elemSymm_le_pow {M : ℕ} (a : Fin M → ℝ) (ha : ∀ r, 0 ≤ a r) (k : ℕ) :
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ T, a r ≤
      (∑ r : Fin M, a r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hM0 : M = 0
    · subst hM0
      have hemp : ((Finset.univ : Finset (Fin 0)).powersetCard (k + 1)) = ∅ := by
        ext T
        simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro _ hcard
        have : T.card = 0 := by
          have := Finset.card_le_univ T
          simpa using this
        omega
      rw [hemp, Finset.sum_empty]
      positivity
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    let f : Finset (Fin M) → Fin M × Finset (Fin M) := fun T =>
      if h : T.Nonempty then (T.min' h, T.erase (T.min' h)) else (⟨0, hMpos⟩, ∅)
    have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1),
        f T ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)).powersetCard k := by
      intro T hT
      have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      simp only [f, dif_pos hne, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem (Finset.min'_mem T hne), hcard]
      simp
    have hinj : Set.InjOn f (((Finset.univ : Finset (Fin M)).powersetCard (k + 1)) : Set (Finset (Fin M))) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hne₁ : T₁.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₁)).2]; omega)
      have hne₂ : T₂.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₂)).2]; omega)
      simp only [f, dif_pos hne₁, dif_pos hne₂, Prod.mk.injEq] at hEq
      rw [← Finset.insert_erase (Finset.min'_mem T₁ hne₁),
          ← Finset.insert_erase (Finset.min'_mem T₂ hne₂), hEq.2, hEq.1]
    have hval : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1),
        ∏ r ∈ T, a r = a (f T).1 * ∏ r ∈ (f T).2, a r := by
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
      simp only [f, dif_pos hne]
      exact (Finset.mul_prod_erase T a (Finset.min'_mem T hne)).symm
    calc ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), ∏ r ∈ T, a r
        = ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1),
            a (f T).1 * ∏ r ∈ (f T).2, a r := Finset.sum_congr rfl hval
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)).powersetCard k,
            a p.1 * ∏ r ∈ p.2, a r := by
          rw [← Finset.sum_image (f := fun p : Fin M × Finset (Fin M) => a p.1 * ∏ r ∈ p.2, a r)
            (g := f) (fun T₁ hT₁ T₂ hT₂ hEq => hinj hT₁ hT₂ hEq)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
            mul_nonneg (ha p.1) (Finset.prod_nonneg (fun r _ => ha r)))
          intro p hp
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
          exact hmaps T hT
      _ = (∑ r : Fin M, a r) *
            ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ U, a r := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ r : Fin M, a r) * (∑ r : Fin M, a r) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun r _ => ha r))
      _ = (∑ r : Fin M, a r) ^ (k + 1) := by rw [pow_succ']

/-- Single-row-vector hitting fraction: for any `Bad : Finset Y` with `Bad.card ≤ b_Y` and
`pack : Fin M × Payload ≃ Y`, the fraction of `g : Fin M → Payload` hitting `Bad` on at least
`bad + 1` rows is at most `((b_Y : ℝ) / |Payload|) ^ (bad + 1)`. -/
lemma single_input_bad_fraction_le {M bad b_Y : ℕ}
    {Payload Y : Type*} [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    [Fintype Y] [DecidableEq Y]
    (pack : Fin M × Payload ≃ Y) (Bad : Finset Y) (hBad : Bad.card ≤ b_Y) :
    ((Finset.univ.filter (fun g : Fin M → Payload =>
        bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => pack (r, g r) ∈ Bad)).card)).card : ℝ) ≤
      ((Fintype.card Payload : ℝ) ^ M) *
        (((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) := by
  classical
  let BadRow : Fin M → Finset Payload :=
    fun r => Finset.univ.filter (fun u : Payload => pack (r, u) ∈ Bad)
  have hP_pos : (0 : ℝ) < (Fintype.card Payload : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Every `g` with `≥ bad + 1` hits lies in `⋃ T ∈ powersetCard (bad+1), {g | ∀ r ∈ T, g r ∈ BadRow r}`
  have hsub : Finset.univ.filter (fun g : Fin M → Payload =>
        bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => pack (r, g r) ∈ Bad)).card) ⊆
      ((Finset.univ : Finset (Fin M)).powersetCard (bad + 1)).biUnion
        (fun T => Finset.univ.filter (fun g : Fin M → Payload => ∀ r ∈ T, g r ∈ BadRow r)) := by
    intro g hg
    have hge := (Finset.mem_filter.mp hg).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun r hr => ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hTsub hr)).2⟩
  -- Step 2: Exact count for each fixed `T`: `∏ r : Fin M, (if r ∈ T then (BadRow r).card else |Payload|)`
  have hcard_T : ∀ T : Finset (Fin M),
      ((Finset.univ.filter (fun g : Fin M → Payload => ∀ r ∈ T, g r ∈ BadRow r)).card : ℝ) =
        ((Fintype.card Payload : ℝ) ^ M) *
          ∏ r ∈ T, ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ) := by
    intro T
    let S : Fin M → Finset Payload := fun r => if r ∈ T then BadRow r else Finset.univ
    have hfilt : Finset.univ.filter (fun g : Fin M → Payload => ∀ r ∈ T, g r ∈ BadRow r) =
        Fintype.piFinset S := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
      constructor
      · intro h r; by_cases hr : r ∈ T <;> simp [hr, h]
      · intro h r hr; have := h r; simpa [hr] using this
    rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
    have hpt : ∀ r : Fin M, ((S r).card : ℝ) =
        (Fintype.card Payload : ℝ) *
          (if r ∈ T then ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ) else 1) := by
      intro r
      unfold S
      by_cases hr : r ∈ T
      · simp only [hr, ↓reduceIte]
        field_simp [hP_pos.ne']
      · simp [hr]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.prod_filter]
    congr 1
    ext r; simp
  -- Step 3: Sum of `(BadRow r).card` equals `Bad.card ≤ b_Y`
  have hsum_BadRow : (∑ r : Fin M, ((BadRow r).card : ℝ)) = (Bad.card : ℝ) := by
    have hnat : ∑ r : Fin M, (BadRow r).card = Bad.card := by
      have hcard_eq : (Bad.image pack.symm).card = Bad.card :=
        Finset.card_image_of_injective Bad pack.symm.injective
      rw [← hcard_eq]
      have hpart : Bad.image pack.symm =
          (Finset.univ : Finset (Fin M)).biUnion (fun r => (BadRow r).image (fun u => (r, u))) := by
        ext ⟨r, u⟩
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, BadRow,
          Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨y, hy, hEq⟩
          refine ⟨r, u, ?_, rfl, rfl⟩
          have : pack (r, u) = y := by rw [← hEq, pack.apply_symm_apply]
          rwa [this]
        · rintro ⟨r', u', hu', rfl, rfl⟩
          exact ⟨pack (r', u'), hu', pack.symm_apply_apply _⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        exact (Finset.card_image_of_injective (BadRow r) (f := fun u : Payload => (r, u))
          (fun u₁ u₂ h => (Prod.mk.inj h).2)).symm
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, hEq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst hEq).symm
    exact_mod_cast hnat
  have hsum_ratio : ∑ r : Fin M, ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ) ≤
      (b_Y : ℝ) / (Fintype.card Payload : ℝ) := by
    rw [← Finset.sum_div, hsum_BadRow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hBad) hP_pos.le
  calc ((Finset.univ.filter (fun g : Fin M → Payload =>
          bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => pack (r, g r) ∈ Bad)).card)).card : ℝ)
      ≤ (((((Finset.univ : Finset (Fin M)).powersetCard (bad + 1)).biUnion
          (fun T => Finset.univ.filter (fun g : Fin M → Payload => ∀ r ∈ T, g r ∈ BadRow r))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (bad + 1),
          ((Finset.univ.filter (fun g : Fin M → Payload => ∀ r ∈ T, g r ∈ BadRow r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ((Fintype.card Payload : ℝ) ^ M) *
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (bad + 1),
            ∏ r ∈ T, ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ) := by
        simp_rw [hcard_T, ← Finset.mul_sum]
    _ ≤ ((Fintype.card Payload : ℝ) ^ M) *
          (∑ r : Fin M, ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1) :=
        mul_le_mul_of_nonneg_left
          (elemSymm_le_pow (fun r => ((BadRow r).card : ℝ) / (Fintype.card Payload : ℝ))
            (fun r => by positivity) (bad + 1))
          (by positivity)
    _ ≤ ((Fintype.card Payload : ℝ) ^ M) *
          (((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun r _ => by positivity)) hsum_ratio (bad + 1))
          (by positivity)

/-- **Probabilistic-Method Existence of a General Sparse-Bad-Set Sampler**:
Whenever `(Nat.choose |Z| K_card) * (Nat.choose |Y| b_Y) * ((b_Y / |Payload|) ^ (bad + 1)) ^ K_card < 1`
(note `b_Y / |Payload| = M * β` where `β = b_Y / |Y|`), there **EXISTS** a sampler
`samp y r = pack (r, f y r)` (unconditionally injective for every `y`) satisfying Codex's exact
`Mod2y28_ScaledPoint` `sample` interface for EVERY `S : Finset Z` (`K_card ≤ S.card`) and EVERY
`Bad : Finset Y` (`Bad.card ≤ b_Y`). -/
theorem general_sparse_sampler_exists {M bad b_Y K_card : ℕ}
    {Z Payload Y : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    [Fintype Y] [DecidableEq Y]
    (pack : Fin M × Payload ≃ Y)
    (hbY : b_Y ≤ Fintype.card Y)
    (hprob : (Nat.choose (Fintype.card Z) K_card : ℝ) *
      (Nat.choose (Fintype.card Y) b_Y : ℝ) *
      ((((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) ^ K_card) < 1) :
    ∃ f : Z → Fin M → Payload,
      let samp : Z → Fin M → Y := fun y r => pack (r, f y r)
      (∀ y : Z, Function.Injective (samp y)) ∧
      ∀ S : Finset Z, K_card ≤ S.card →
        ∀ Bad : Finset Y, Bad.card ≤ b_Y →
          ∃ y ∈ S, ∃ I : Finset (Fin M),
            M - bad ≤ I.card ∧
            Set.InjOn (samp y) (I : Set (Fin M)) ∧
            ∀ r ∈ I, samp y r ∉ Bad := by
  classical
  let AllF := Z → Fin M → Payload
  let BadF : Finset Z → Finset Y → Finset AllF := fun S Bad =>
    Finset.univ.filter (fun f : AllF =>
      ∀ y ∈ S, bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad)).card)
  let Pairs := (Finset.univ : Finset Z).powersetCard K_card ×ˢ
    (Finset.univ : Finset Y).powersetCard b_Y
  have hP_pos : (0 : ℝ) < (Fintype.card Payload : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAllF_card : (Fintype.card AllF : ℝ) = ((Fintype.card Payload : ℝ) ^ M) ^ Fintype.card Z := by
    simp only [AllF, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- Count `BadF S Bad` for any `(S, Bad) ∈ Pairs`
  have hBadF_le : ∀ p ∈ Pairs,
      ((BadF p.1 p.2).card : ℝ) ≤
        (Fintype.card AllF : ℝ) *
          ((((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) ^ K_card) := by
    rintro ⟨S, Bad⟩ hp
    have hScard : S.card = K_card := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hBcard : Bad.card = b_Y := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
    let GoodG : Finset (Fin M → Payload) := Finset.univ.filter (fun g : Fin M → Payload =>
      bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => pack (r, g r) ∈ Bad)).card)
    let Fam : Z → Finset (Fin M → Payload) := fun y => if y ∈ S then GoodG else Finset.univ
    have hfilt : BadF S Bad = Fintype.piFinset Fam := by
      ext f
      rw [Fintype.mem_piFinset]
      simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and, Fam, GoodG]
      constructor
      · intro h y; by_cases hy : y ∈ S
        · simp [hy]; exact h y hy
        · simp [hy]
      · intro h y hy; have := h y; simpa [hy] using this
    rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
    have hpt : ∀ y : Z, ((Fam y).card : ℝ) ≤
        ((Fintype.card Payload : ℝ) ^ M) *
          (if y ∈ S then ((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1) else 1) := by
      intro y
      unfold Fam
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        exact single_input_bad_fraction_le pack Bad hBcard.le
      · simp [hy, Fintype.card_fin]
    calc ∏ y : Z, ((Fam y).card : ℝ)
        ≤ ∏ y : Z, (((Fintype.card Payload : ℝ) ^ M) *
            (if y ∈ S then ((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1) else 1)) :=
          by gcongr with y _; exact hpt y
      _ = (((Fintype.card Payload : ℝ) ^ M) ^ Fintype.card Z) *
            ∏ y : Z, (if y ∈ S then ((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1) else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card AllF : ℝ) *
            ((((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) ^ K_card) := by
          rw [← hAllF_card, ← Finset.prod_filter]
          have hSfilt : Finset.univ.filter (fun y : Z => y ∈ S) = S := by ext y; simp
          rw [hSfilt, Finset.prod_const, hScard]
  -- Union bound over all `(S, Bad) ∈ Pairs`
  have hUnion_lt : ((Pairs.biUnion (fun p => BadF p.1 p.2)).card : ℝ) < (Fintype.card AllF : ℝ) := by
    have hAllF_pos : (0 : ℝ) < (Fintype.card AllF : ℝ) := by
      rw [hAllF_card]; positivity
    have hPairs_card : (Pairs.card : ℝ) =
        (Nat.choose (Fintype.card Z) K_card : ℝ) * (Nat.choose (Fintype.card Y) b_Y : ℝ) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Finset.card_univ, Nat.cast_mul]
    calc ((Pairs.biUnion (fun p => BadF p.1 p.2)).card : ℝ)
        ≤ ∑ p ∈ Pairs, ((BadF p.1 p.2).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, ((Fintype.card AllF : ℝ) *
            ((((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) ^ K_card)) :=
          Finset.sum_le_sum hBadF_le
      _ = (Fintype.card AllF : ℝ) *
            ((Nat.choose (Fintype.card Z) K_card : ℝ) * (Nat.choose (Fintype.card Y) b_Y : ℝ) *
              ((((b_Y : ℝ) / (Fintype.card Payload : ℝ)) ^ (bad + 1)) ^ K_card)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hPairs_card]; ring
      _ < (Fintype.card AllF : ℝ) * 1 := mul_lt_mul_of_pos_left hprob hAllF_pos
      _ = (Fintype.card AllF : ℝ) := mul_one _
  have hne_univ : Pairs.biUnion (fun p => BadF p.1 p.2) ≠ Finset.univ := by
    intro heq
    have hcard := congrArg (fun s : Finset AllF => (s.card : ℝ)) heq
    rw [Finset.card_univ] at hcard
    linarith
  obtain ⟨f, hf_not⟩ : ∃ f : AllF, f ∉ Pairs.biUnion (fun p => BadF p.1 p.2) := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨f, ?_, ?_⟩
  · intro y r₁ r₂ hEq
    exact congrArg Prod.fst (pack.injective hEq)
  · intro S hScard Bad hBad_le
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
    -- Enlarge `Bad` to `Bad'` of exact size `b_Y`
    have hcompl : b_Y - Bad.card ≤ (Finset.univ \ Bad).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hcompl
    let Bad' := Bad ∪ Extra
    have hdisj : Disjoint Bad Extra := Finset.disjoint_left.mpr (fun x hxB hxE =>
      (Finset.mem_sdiff.mp (hExtra_sub hxE)).2 hxB)
    have hBad'_card : Bad'.card = b_Y := by
      rw [Finset.card_union_of_disjoint hdisj, hExtra_card]; omega
    have hmem_Pairs : (S', Bad') ∈ Pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBad'_card⟩⟩
    have hf_good : f ∉ BadF S' Bad' := fun h =>
      hf_not (Finset.mem_biUnion.mpr ⟨(S', Bad'), hmem_Pairs, h⟩)
    simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hf_good
    obtain ⟨y, hyS', hy_lt⟩ := hf_good
    let I := Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∉ Bad)
    have hsub_hit : Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad) ⊆
        Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad') :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        Finset.mem_union_left Extra (Finset.mem_filter.mp hr).2⟩
    have hy_lt' : (Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad)).card < bad + 1 :=
      lt_of_le_of_lt (Finset.card_le_card hsub_hit) hy_lt
    have hpart : I.card + (Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad)).card = M := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : I ∪ Finset.univ.filter (fun r : Fin M => pack (r, f y r) ∈ Bad) = Finset.univ := by
          ext r; simp [I]; tauto
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro r h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    refine ⟨y, hS'sub hyS', I, by omega,
      fun r₁ _ r₂ _ hEq => congrArg Prod.fst (pack.injective hEq),
      fun r hr => (Finset.mem_filter.mp hr).2⟩

end GeneralSamplerExistence

end Erdos78CZ16

end

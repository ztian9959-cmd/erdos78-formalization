module

public import AG_SamplerObstructions

@[expose] public section


/-!
# AG_SmallBadSamplers: Small-Bad-Set Sampler Bridges (Route I) & `rsPart` Bridge (Route II)

Directly follows up on `CODEX_COORDINATION.md` (Round 16, `L = 6 dx`, `β = 2^(-⌊n/65536⌋)`):
1. **Route I — Condenser-to-`sample` Bridge (`condenser_small_bad_sample_exists`)**:
   Shows that an injective-per-`y` sampler whose induced distribution on `Y` is `ε_cond`-close
   in TVD to a distribution of min-entropy `k_out` (entropy gap `Δ = log₂|Y| - k_out`)
   satisfies Codex's `sample` interface whenever
     `M * (β * (|Y| * 2^(-k_out)) + ε_cond) < bad + 1`.
   Crucially, unlike `strongExt` TVD (`Δ = 0`), a condenser with `Δ > 0` (up to `~ n/65536`
   bits at Codex's `β = 2^(-⌊n/65536⌋)`) avoids the `Ω(1/√M)` TVD barrier.
2. **Route I — `k`-wise Independent Small-Bad-Set Hitting Bound (`kwise_small_bad_hitting_bound`,
   `kwise_small_bad_sample_exists`)**:
   Elementary `k`-th binomial moment bound `E[choose (hits) k] ≤ (M * β)^k / k!` via
   Markov's inequality, giving `sample` whenever `|Z| * (M * β)^k < |S| * (choose (bad+1) k * k!)`.
3. **PV Condenser Rate Obstruction (`pv_condenser_rate_conflict`)**:
   Formalizes the exact inequality showing why single-shot PV into `|Y| = |F|^(m+1) = 2^(n^40)`
   cannot simultaneously satisfy `|Bad| < D * h^m` and `h ≪ |F|` when `m ≫ log₂(1/β)`.
4. **Route II — Row-Tagged Strong Extractor + `Mod3d.rsPart_exists_good_partition`
   (`strongExt_tagged_rsPart_good_partition`)**:
   Bridges `strongExt_tagged_good_y_exists` directly to `Mod3d.rsPart_exists_good_partition`
   (which tolerates `bad.choose (d + 1) < p^d`, i.e., `bad ≈ M^(d/(d+1)) ≫ √M` for `d ≥ 2`,
   bypassing `strongExt_tagged_affine_impossible` and matching `Mod4e.progDepth3Full d`).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## Section 1: Condenser-to-`sample` Bridge (Route I) -/

section CondenserSample

/-- **Condenser-to-`sample` Bridge**:
If `samp : Z → Fin M → Y` is injective for every `y ∈ S`, and the induced distribution
`ρ = ((univUniform : FinDist (Fin M)).prod (uniform S)).map (fun p => samp p.2 p.1)` is within
TVD `ε_cond` of a distribution `ρ'` on `Y` with `∀ u, ρ'.prob u ≤ 2^(-k_out)`, then for every
`Bad : Finset Y` of density `≤ β`, whenever
  `M * (β * (|Y| * 2^(-k_out)) + ε_cond) < bad + 1`,
there exist `y₀ ∈ S` and `I : Finset (Fin M)` with `M - bad ≤ I.card`, `Set.InjOn (samp y₀) I`,
and `∀ r ∈ I, samp y₀ r ∉ Bad`. -/
theorem condenser_small_bad_sample_exists {M bad : ℕ} [NeZero M]
    {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (S : Finset Z) (hS : S.Nonempty)
    (samp : Z → Fin M → Y)
    (hinj : ∀ y ∈ S, Function.Injective (samp y))
    (k_out ε_cond β : ℝ)
    (hcond : ∃ ρ' : FinDist Y,
      (∀ u : Y, ρ'.prob u ≤ (2 : ℝ) ^ (-k_out)) ∧
      FinDist.tvd
        (((FinDist.univUniform (α := Fin M)).prod (FinDist.uniform S hS)).map
          (fun p => samp p.2 p.1))
        ρ' ≤ ε_cond)
    (hbudget : (M : ℝ) * (β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) + ε_cond) < (bad : ℝ) + 1)
    (Bad : Finset Y) (hdens : (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β) :
    ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
      M - bad ≤ I.card ∧
      Set.InjOn (samp y₀) (I : Set (Fin M)) ∧
      ∀ r ∈ I, samp y₀ r ∉ Bad := by
  obtain ⟨ρ', hρ'_ent, htvd⟩ := hcond
  let μS := FinDist.uniform S hS
  let ρ : FinDist Y :=
    ((FinDist.univUniform (α := Fin M)).prod μS).map (fun p => samp p.2 p.1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  -- Step 1: `∑ r, μS.event (samp · r ∈ Bad) = M * ρ.event (· ∈ Bad)`
  have hsum_eq : ∑ r : Fin M, μS.event (fun y => samp y r ∈ Bad) =
      (M : ℝ) * ρ.event (fun u => u ∈ Bad) := by
    unfold ρ
    rw [FinDist.event_map]
    unfold FinDist.event FinDist.prod FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hmem : samp y r ∈ Bad <;> simp [hmem, Fintype.card_fin]
    field_simp [hM_pos.ne']
  -- Step 2: `ρ'.event (· ∈ Bad) ≤ β * (|Y| * 2^(-k_out))`
  have hρ'_ev : ρ'.event (fun u => u ∈ Bad) ≤ β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) := by
    unfold FinDist.event
    have hfilt : Finset.univ.filter (fun u : Y => u ∈ Bad) = Bad := by ext u; simp
    rw [hfilt]
    have h1 : ∑ u ∈ Bad, ρ'.prob u ≤ (Bad.card : ℝ) * (2 : ℝ) ^ (-k_out) := by
      calc ∑ u ∈ Bad, ρ'.prob u ≤ ∑ _u ∈ Bad, (2 : ℝ) ^ (-k_out) :=
            Finset.sum_le_sum (fun u _ => hρ'_ent u)
        _ = (Bad.card : ℝ) * (2 : ℝ) ^ (-k_out) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (Bad.card : ℝ) ≤ β * (Fintype.card Y : ℝ) := by
      by_cases hY0 : Fintype.card Y = 0
      · have hBad0 : Bad.card = 0 := by
          have := Finset.card_le_univ Bad
          omega
        simp [hY0, hBad0]
      · have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
        exact (div_le_iff₀ hY_pos).mp hdens
    calc ∑ u ∈ Bad, ρ'.prob u ≤ (Bad.card : ℝ) * (2 : ℝ) ^ (-k_out) := h1
      _ ≤ (β * (Fintype.card Y : ℝ)) * (2 : ℝ) ^ (-k_out) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) := by ring
  -- Step 3: `ρ.event (· ∈ Bad) ≤ ρ'.event (· ∈ Bad) + ε_cond`
  have habs := (FinDist.abs_event_sub_le_tvd ρ ρ' (fun u => u ∈ Bad)).trans htvd
  rw [abs_le] at habs
  have hρ_ev : ρ.event (fun u => u ∈ Bad) ≤ β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) + ε_cond := by
    linarith [habs.2, hρ'_ev]
  -- Step 4: Markov gives `y₀ ∈ S` with `M - bad ≤ #{r | samp y₀ r ∉ Bad}`
  have havg : ∑ r : Fin M, μS.event (fun y => samp y r ∈ Bad) < (bad : ℝ) + 1 := by
    rw [hsum_eq]
    calc (M : ℝ) * ρ.event (fun u => u ∈ Bad)
        ≤ (M : ℝ) * (β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) + ε_cond) :=
          mul_le_mul_of_nonneg_left hρ_ev hM_pos.le
      _ < (bad : ℝ) + 1 := hbudget
  obtain ⟨y₀, hy₀_pos, hy₀_good⟩ := markov_good_x_exists μS (fun y r => samp y r ∈ Bad) bad havg
  have hy₀S : y₀ ∈ S := by
    by_contra hnot
    have h0 : μS.prob y₀ = 0 := by unfold μS FinDist.uniform; simp [hnot]
    linarith
  let I := Finset.univ.filter (fun r : Fin M => samp y₀ r ∉ Bad)
  refine ⟨y₀, hy₀S, I, hy₀_good, (hinj y₀ hy₀S).injOn, fun r hr => (Finset.mem_filter.mp hr).2⟩

end CondenserSample

/-! ## Section 2: `k`-wise Independent Small-Bad-Set Hitting Bound (Route I) -/

section KWiseSmallBad

/-- Elementary Maclaurin-style inequality on `Fin M`:
`k! * ∑ T ∈ univ.powersetCard k, ∏ r ∈ T, a r ≤ (∑ r, a r)^k` for `a r ≥ 0`. -/
private lemma factorial_mul_elemSymm_le_pow {M : ℕ} (a : Fin M → ℝ) (ha : ∀ r, 0 ≤ a r) (k : ℕ) :
    (k.factorial : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ T, a r ≤
      (∑ r : Fin M, a r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) *
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), ∏ r ∈ T, a r ≤
        (∑ r : Fin M, a r) *
          ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ U, a r := by
      -- Double-count `(r, U)` with `U.card = k`, `r ∉ U`, forming `T = insert r U`
      have hLHS : ((k + 1 : ℕ) : ℝ) *
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), ∏ r ∈ T, a r =
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1),
            ∑ r ∈ T, a r * ∏ j ∈ T.erase r, a j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hTcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        have hpt : ∀ r ∈ T, a r * ∏ j ∈ T.erase r, a j = ∏ j ∈ T, a j :=
          fun r hr => Finset.mul_prod_erase T a hr
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hTcard, nsmul_eq_mul]
      rw [hLHS]
      have hRHS : (∑ r : Fin M, a r) *
            ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ j ∈ U, a j =
          ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
            ∑ r : Fin M, a r * ∏ j ∈ U, a j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U _ => Finset.sum_mul _ _ _)
      rw [hRHS]
      -- Each `(T, r ∈ T)` maps injectively to `(T.erase r, r)` with `r ∉ T.erase r`
      have hbi : (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1),
            ∑ r ∈ T, a r * ∏ j ∈ T.erase r, a j) =
          ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
            ∑ r ∈ Finset.univ \ U, a r * ∏ j ∈ U, a j := by
        rw [← Finset.sum_sigma (s := (Finset.univ : Finset (Fin M)).powersetCard (k + 1))
              (t := fun T => T) (f := fun p : Σ _ : Finset (Fin M), Fin M => a p.2 * ∏ j ∈ p.1.erase p.2, a j),
            ← Finset.sum_sigma (s := (Finset.univ : Finset (Fin M)).powersetCard k)
              (t := fun U => Finset.univ \ U) (f := fun p : Σ _ : Finset (Fin M), Fin M => a p.2 * ∏ j ∈ p.1, a j)]
        refine Finset.sum_bij
          (fun p _ => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset (Fin M), Fin M)) ?_ ?_ ?_ ?_
        · intro ⟨T, r⟩ hp
          rw [Finset.mem_sigma] at hp ⊢
          dsimp only at hp ⊢
          have hTcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hp.1).2
          refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, Finset.notMem_erase r T⟩⟩
          rw [Finset.card_erase_of_mem hp.2, hTcard]
          simp
        · intro ⟨T₁, r₁⟩ hp₁ ⟨T₂, r₂⟩ hp₂ heq
          rw [Finset.mem_sigma] at hp₁ hp₂
          dsimp only at hp₁ hp₂
          have hr : r₁ = r₂ := by
            have := congrArg Sigma.snd heq
            exact this
          subst hr
          have hT : T₁.erase r₁ = T₂.erase r₁ := by
            have := congrArg Sigma.fst heq
            exact this
          have hTeq : T₁ = T₂ := by
            rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hT]
          exact Sigma.ext hTeq (heq_of_eq rfl)
        · intro ⟨U, r⟩ hq
          rw [Finset.mem_sigma] at hq
          dsimp only at hq
          have hUcard : U.card = k := (Finset.mem_powersetCard.mp hq.1).2
          have hrU : r ∉ U := (Finset.mem_sdiff.mp hq.2).2
          refine ⟨⟨insert r U, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hrU, hUcard]⟩,
            Finset.mem_insert_self r U⟩, ?_⟩
          exact Sigma.ext (Finset.erase_insert hrU) (heq_of_eq rfl)
        · intro ⟨T, r⟩ _
          rfl
      rw [hbi]
      refine Finset.sum_le_sum (fun U _ => ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => mul_nonneg (ha r) (Finset.prod_nonneg (fun j _ => ha j)))
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), ∏ r ∈ T, a r)
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), ∏ r ∈ T, a r) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ r : Fin M, a r) *
            ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ U, a r) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ r : Fin M, a r) * ((k.factorial : ℝ) *
            ∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ U, a r) := by ring
      _ ≤ (∑ r : Fin M, a r) * (∑ r : Fin M, a r) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun r _ => ha r))

/-- **`k`-wise Independent Small-Bad-Set Hitting Bound**:
If for every `k`-subset `T ⊆ Fin M`, the fraction of `y ∈ Z` hitting `Bad` on all `r ∈ T`
is at most `∏ r ∈ T, β_r` (with `0 ≤ β_r` and `∑ r, β_r ≤ M * β`), then for any threshold
`t_hit : ℕ`:
  `#{y ∈ Z | t_hit ≤ hits y} * (choose t_hit k * k!) ≤ |Z| * (M * β)^k`. -/
theorem kwise_small_bad_hitting_bound {M k t_hit : ℕ}
    {Z Y : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq Y]
    (samp : Z → Fin M → Y) (Bad : Finset Y)
    (β_row : Fin M → ℝ) (β : ℝ)
    (hβ_nn : ∀ r, 0 ≤ β_row r)
    (hβ_sum : ∑ r : Fin M, β_row r ≤ (M : ℝ) * β)
    (hkwise : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ((Finset.univ.filter (fun y : Z => ∀ r ∈ T, samp y r ∈ Bad)).card : ℝ) ≤
        (Fintype.card Z : ℝ) * ∏ r ∈ T, β_row r) :
    ((Finset.univ.filter (fun y : Z =>
        t_hit ≤ (Finset.univ.filter (fun r : Fin M => samp y r ∈ Bad)).card)).card : ℝ) *
      ((Nat.choose t_hit k * k.factorial : ℕ) : ℝ) ≤
    (Fintype.card Z : ℝ) * ((M : ℝ) * β) ^ k := by
  let hits : Z → Finset (Fin M) := fun y => Finset.univ.filter (fun r : Fin M => samp y r ∈ Bad)
  let Heavy : Finset Z := Finset.univ.filter (fun y : Z => t_hit ≤ (hits y).card)
  -- Step 1: `Heavy.card * choose t_hit k ≤ ∑ y : Z, choose (hits y).card k`
  have hmarkov : (Heavy.card : ℝ) * (Nat.choose t_hit k : ℝ) ≤
      ∑ y : Z, (Nat.choose (hits y).card k : ℝ) := by
    calc (Heavy.card : ℝ) * (Nat.choose t_hit k : ℝ)
        = ∑ _y ∈ Heavy, (Nat.choose t_hit k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Heavy, (Nat.choose (hits y).card k : ℝ) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          exact_mod_cast Nat.choose_le_choose k (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y : Z, (Nat.choose (hits y).card k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Heavy)
            (fun _ _ _ => Nat.cast_nonneg _)
  -- Step 2: `∑ y, choose (hits y).card k = ∑ T ∈ univ.powersetCard k, #{y | ∀ r ∈ T, samp y r ∈ Bad}`
  have hdouble : ∑ y : Z, (Nat.choose (hits y).card k : ℝ) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ((Finset.univ.filter (fun y : Z => ∀ r ∈ T, samp y r ∈ Bad)).card : ℝ) := by
    have hnat : ∑ y : Z, Nat.choose (hits y).card k =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          (Finset.univ.filter (fun y : Z => ∀ r ∈ T, samp y r ∈ Bad)).card := by
      have h1 : ∀ y : Z, Nat.choose (hits y).card k =
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
            if ∀ r ∈ T, samp y r ∈ Bad then 1 else 0 := by
        intro y
        rw [← Finset.card_powersetCard, Finset.sum_boole]
        congr 1
        ext T
        simp only [Finset.mem_powersetCard, Finset.mem_filter, hits, Finset.subset_iff,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hsub, hcard⟩ => ⟨⟨fun _ _ => trivial, hcard⟩, hsub⟩,
          fun ⟨⟨_, hcard⟩, hsub⟩ => ⟨hsub, hcard⟩⟩
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [Finset.sum_boole, Nat.cast_id]
    exact_mod_cast hnat
  -- Step 3: Combine with `hkwise` and `factorial_mul_elemSymm_le_pow`
  have hZ_nn : (0 : ℝ) ≤ (Fintype.card Z : ℝ) := Nat.cast_nonneg _
  have hsum_nn : 0 ≤ ∑ r : Fin M, β_row r := Finset.sum_nonneg (fun r _ => hβ_nn r)
  rw [Nat.cast_mul]
  calc (Heavy.card : ℝ) * ((Nat.choose t_hit k : ℝ) * (k.factorial : ℝ))
      = (k.factorial : ℝ) * ((Heavy.card : ℝ) * (Nat.choose t_hit k : ℝ)) := by ring
    _ ≤ (k.factorial : ℝ) * ∑ y : Z, (Nat.choose (hits y).card k : ℝ) :=
        mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)
    _ = (k.factorial : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          ((Finset.univ.filter (fun y : Z => ∀ r ∈ T, samp y r ∈ Bad)).card : ℝ) := by rw [hdouble]
    _ ≤ (k.factorial : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          ((Fintype.card Z : ℝ) * ∏ r ∈ T, β_row r) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun T hT => hkwise T hT)) (Nat.cast_nonneg _)
    _ = (Fintype.card Z : ℝ) * ((k.factorial : ℝ) *
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k, ∏ r ∈ T, β_row r) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Fintype.card Z : ℝ) * (∑ r : Fin M, β_row r) ^ k :=
        mul_le_mul_of_nonneg_left (factorial_mul_elemSymm_le_pow β_row hβ_nn k) hZ_nn
    _ ≤ (Fintype.card Z : ℝ) * ((M : ℝ) * β) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hβ_sum k) hZ_nn

/-- Corollary: `k`-wise independent small-bad-set sampler gives Codex's `sample` interface
whenever `|Z| * (M * β)^k < |S| * (choose (bad + 1) k * k!)`. -/
theorem kwise_small_bad_sample_exists {M k bad : ℕ}
    {Z Y : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq Y]
    (S : Finset Z) (samp : Z → Fin M → Y)
    (hinj : ∀ y ∈ S, Function.Injective (samp y))
    (Bad : Finset Y) (β_row : Fin M → ℝ) (β : ℝ)
    (hβ_nn : ∀ r, 0 ≤ β_row r)
    (hβ_sum : ∑ r : Fin M, β_row r ≤ (M : ℝ) * β)
    (hkwise : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ((Finset.univ.filter (fun y : Z => ∀ r ∈ T, samp y r ∈ Bad)).card : ℝ) ≤
        (Fintype.card Z : ℝ) * ∏ r ∈ T, β_row r)
    (hsmall : (Fintype.card Z : ℝ) * ((M : ℝ) * β) ^ k <
      (S.card : ℝ) * ((Nat.choose (bad + 1) k * k.factorial : ℕ) : ℝ)) :
    ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
      M - bad ≤ I.card ∧
      Set.InjOn (samp y₀) (I : Set (Fin M)) ∧
      ∀ r ∈ I, samp y₀ r ∉ Bad := by
  let Heavy := Finset.univ.filter (fun y : Z =>
    bad + 1 ≤ (Finset.univ.filter (fun r : Fin M => samp y r ∈ Bad)).card)
  have hbound := kwise_small_bad_hitting_bound samp Bad β_row β hβ_nn hβ_sum hkwise (t_hit := bad + 1)
  have hlt : Heavy.card < S.card := by
    by_contra hge
    push Not at hge
    have hgeR : (S.card : ℝ) ≤ (Heavy.card : ℝ) := by exact_mod_cast hge
    have hmul : (S.card : ℝ) * ((Nat.choose (bad + 1) k * k.factorial : ℕ) : ℝ) ≤
        (Heavy.card : ℝ) * ((Nat.choose (bad + 1) k * k.factorial : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hgeR (Nat.cast_nonneg _)
    linarith
  have hnot_sub : ¬ (S ⊆ Heavy) := fun hsub => not_le_of_gt hlt (Finset.card_le_card hsub)
  obtain ⟨y₀, hy₀S, hy₀not⟩ := Finset.not_subset.mp hnot_sub
  have hy₀lt : (Finset.univ.filter (fun r : Fin M => samp y₀ r ∈ Bad)).card < bad + 1 := by
    simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy₀not
    exact hy₀not
  let I := Finset.univ.filter (fun r : Fin M => samp y₀ r ∉ Bad)
  have hpart : I.card + (Finset.univ.filter (fun r : Fin M => samp y₀ r ∈ Bad)).card = M := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : I ∪ Finset.univ.filter (fun r : Fin M => samp y₀ r ∈ Bad) = Finset.univ := by
        ext r; simp [I]; tauto
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro r h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  refine ⟨y₀, hy₀S, I, by omega, (hinj y₀ hy₀S).injOn, fun r hr => (Finset.mem_filter.mp hr).2⟩

end KWiseSmallBad

/-! ## Section 3: PV Condenser Rate Obstruction (Numerical Check) -/

section PVObs

/-- **PV Condenser Rate Obstruction**:
In `pv_condenser_good_y_exists` (`|Y| = |F|^(m+1)`), if `Bad` has size `≥ β * |F|^(m+1)`
and satisfies `hS : |Bad| < D * h^m` with `0 < h` and `0 < β`, then
  `(|F| / h)^m < D / (β * |F|)`.
Thus whenever `m ≫ log₂(1/β)` (as in `|Y| = 2^(n^40)` with `β = 2^(-n/65536)`),
`|F| / h < 2`, forcing `h > |F| / 2` and `t_hit ≥ m * (h - 1) * n₀ ≫ |F|`. -/
theorem pv_condenser_rate_conflict {F_card D m h Bad_card : ℕ} {β : ℝ}
    (hF : 0 < F_card) (hh : 0 < h) (hβ : 0 < β)
    (hBad_ge : β * ((F_card : ℝ) ^ (m + 1)) ≤ (Bad_card : ℝ))
    (hS : Bad_card < D * h ^ m) :
    ((F_card : ℝ) / (h : ℝ)) ^ m < (D : ℝ) / (β * (F_card : ℝ)) := by
  have hF_pos : (0 : ℝ) < (F_card : ℝ) := Nat.cast_pos.mpr hF
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hSR : (Bad_card : ℝ) < (D : ℝ) * (h : ℝ) ^ m := by exact_mod_cast hS
  have hlt : β * ((F_card : ℝ) ^ (m + 1)) < (D : ℝ) * (h : ℝ) ^ m := lt_of_le_of_lt hBad_ge hSR
  rw [div_pow, div_lt_div_iff₀ (pow_pos hh_pos m) (mul_pos hβ hF_pos)]
  calc (F_card : ℝ) ^ m * (β * (F_card : ℝ))
      = β * ((F_card : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
    _ < (D : ℝ) * (h : ℝ) ^ m := hlt

end PVObs

/-! ## Section 4: Route II — Row-Tagged Strong Extractor + `Mod3d.rsPart_exists_good_partition` -/

section RSPartBridge

/-- **Route II Bridge (Row-Tagged Strong Extractor + Reed-Solomon Depth-3 Partition)**:
Combines `strongExt_tagged_good_y_exists` with `Mod3d.rsPart_exists_good_partition`.
Using `M = w * p` rows (`Fin w × ZMod p ≃ Fin (w * p)`), whenever `M * (β + δ) < bad + 1`
and `bad.choose (d + 1) < p ^ d` (allowing `bad ≈ p^(d/(d+1)) ≫ √M` for any `d ≥ 2`,
breaking the `√M` barrier of `affinePart`), there exist `y₀ ∈ S`, an injective good-row set
`G : Finset (Fin (w * p))` avoiding `Bad` with `(univ \ G).card ≤ bad`, and a partition
`c* : Fin d → ZMod p` such that EVERY clause `rsPartClause p d w c* b` has at most `d` bad
coordinates (hence retains at least `w - d` good coordinates). -/
theorem strongExt_tagged_rsPart_good_partition
    {Z Payload : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    (p d w bad : ℕ) [Fact p.Prime] [NeZero (w * p)] (hw : w ≤ p)
    (S : Finset Z) (hS : S.Nonempty)
    (Ext : Fin (w * p) → Z → Payload)
    (Bad : Finset (Fin (w * p) × Payload))
    (β δ : ℝ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform ≤ δ)
    (hdens : (Bad.card : ℝ) / (Fintype.card (Fin (w * p) × Payload) : ℝ) ≤ β)
    (hcount : ((w * p : ℕ) : ℝ) * (β + δ) < (bad : ℝ) + 1)
    (hbad_rs : bad.choose (d + 1) < p ^ d) :
    let e : Fin w × ZMod p ≃ Fin (w * p) :=
      (Equiv.prodCongr (Equiv.refl (Fin w)) (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv
    ∃ y₀ ∈ S, ∃ G : Finset (Fin (w * p)), ∃ c : Fin d → ZMod p,
      (∀ r ∈ G, (r, Ext r y₀) ∉ Bad) ∧
      Set.InjOn (fun r => (r, Ext r y₀)) (G : Set (Fin (w * p))) ∧
      (Finset.univ \ G).card ≤ bad ∧
      ∀ b : ZMod p, ((rsPartClause p d w c b).image e ∩ (Finset.univ \ G)).card ≤ d := by
  obtain ⟨y₀, hy₀S, G, hGgood, hGinj, hGbad⟩ :=
    strongExt_tagged_good_y_exists S hS Ext Bad β δ bad hExt hdens hcount
  let e : Fin w × ZMod p ≃ Fin (w * p) :=
    (Equiv.prodCongr (Equiv.refl (Fin w)) (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv
  let BadRS : Finset (Fin w × ZMod p) := (Finset.univ \ G).image e.symm
  have hBadRS_card : BadRS.card ≤ bad := by
    rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hGbad
  have hBadRS_choose : BadRS.card.choose (d + 1) < p ^ d :=
    lt_of_le_of_lt (Nat.choose_le_choose (d + 1) hBadRS_card) hbad_rs
  obtain ⟨c, hc⟩ := rsPart_exists_good_partition p d w hw BadRS hBadRS_choose
  refine ⟨y₀, hy₀S, G, c, hGgood, hGinj, hGbad, ?_⟩
  intro b
  have himg_eq : (rsPartClause p d w c b).image e ∩ (Finset.univ \ G) =
      (rsPartClause p d w c b ∩ BadRS).image e := by
    ext idx
    simp only [Finset.mem_inter, Finset.mem_image, BadRS]
    constructor
    · rintro ⟨⟨pt, hpt, rfl⟩, hidx⟩
      exact ⟨pt, ⟨hpt, e pt, hidx, e.symm_apply_apply pt⟩, rfl⟩
    · rintro ⟨pt, ⟨hpt, idx', hidx', heq⟩, rfl⟩
      have hidx_eq : idx' = e pt := by rw [← heq, e.apply_symm_apply]
      exact ⟨⟨pt, hpt, rfl⟩, hidx_eq ▸ hidx'⟩
  rw [himg_eq, Finset.card_image_of_injective _ e.injective]
  exact hc b

end RSPartBridge

end Erdos78CZ16

end

module

public import AG_GUVBlockRate
public import AG_ExplicitEquiv
public import Mod2t_BinFieldExt

@[expose] public section


/-!
# AG_GUVTower: Concrete Linear-Tower Strong Seeded Extractor (`Mod2n` + `Mod2t` + `AG_GUVBlockRate`)

Constructs a **100% concrete** (zero abstract `hExt` hypothesis) strong seeded extractor by
combining:
1. `guvTowerExt`: a `T`-level `18`-block recursive tower using `Mod2t.binFieldTruncExt_strongExt`
   and `AG_GUVBlockRate.guv_block_amp_step_tvd` / `iterated_seed_reuse_tvd`.
   - At level `j ≤ T`, each of the 18 blocks is `TowerBlock k₀ T j := Fin (3^(T - j)) → BinField (k₀ + j)`,
     having uniform bit-width `2 * 3^(k₀ + T)` independent of `j`!
   - Each level outputs `18 * 3^(k₀ + j) = 6 * 3^(k₀ + j + 1)` bits = exact cardinality of
     `BinFieldSeed (k₀ + j + 1) := BinField (k₀ + j + 1) × (BinField (k₀ + j + 1) × BinField (k₀ + j + 1))`.
   - Thus `T` levels amplify seed length `6 * 3^k₀` to output length `6 * 3^(k₀ + T + 1)` with
     ZERO additional external seed bits!
2. `guvTowerExt_strongExt`: exact TVD upper bound `t * δ_split + 18 * (t + 1) * (δ_step + ε_blk)`
   for any high-rate source on `TowerInput k₀ T t` with deficiency `D_def`.
3. `pv_guvTower_strongExt`: composes `Mod2n.pv_lossless_condenser_tvd` with `guvTowerExt_strongExt`
   via `AG_GUVBridge.condenser_compose_strongExt_tvd` to obtain a concrete strong seeded extractor
   on `B ⊆ (Fin n₀ → F)` with seed `F × BinFieldSeed k₀` and output `BinFieldSeed (k₀ + T + 1)`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section GUVTower

/-- Seed type for `Mod2t.fieldTruncPolyAffineExt` over `BinField k`. -/
abbrev BinFieldSeed (k : ℕ) := BinField k × (BinField k × BinField k)

lemma binFieldSeed_card (k : ℕ) :
    Fintype.card (BinFieldSeed k) = 2 ^ (6 * 3 ^ k) := by
  simp only [BinFieldSeed, Fintype.card_prod, binField_card]
  rw [← pow_add, ← pow_add]
  congr 1; ring

/-- Exact equivalence between `18` truncated outputs of `3^k` bits and `BinFieldSeed (k + 1)`. -/
noncomputable def seedStepEquiv (k : ℕ) :
    (Fin 18 → Fin (3 ^ k) → ZMod 2) ≃ BinFieldSeed (k + 1) :=
  explicitSeedStepEquiv k

/-- Single block at level `j ≤ T`: `Fin (3^(T - j)) → BinField (k₀ + j)`.
Every level `j ≤ T` has the EXACT same bit-width `2 * 3^(k₀ + T)`! -/
abbrev TowerBlock (k₀ T j : ℕ) := Fin (3 ^ (T - j)) → BinField (k₀ + j)

lemma towerBlock_card (k₀ T j : ℕ) (hj : j ≤ T) :
    Fintype.card (TowerBlock k₀ T j) = 2 ^ (2 * 3 ^ (k₀ + T)) := by
  simp only [TowerBlock, Fintype.card_fun, Fintype.card_fin, binField_card]
  rw [← pow_mul]
  congr 1
  have h1 : 3 ^ (k₀ + j) * 3 ^ (T - j) = 3 ^ (k₀ + T) := by
    rw [← pow_add]; congr 1; omega
  calc 2 * 3 ^ (k₀ + j) * 3 ^ (T - j) = 2 * (3 ^ (k₀ + j) * 3 ^ (T - j)) := by ring
    _ = 2 * 3 ^ (k₀ + T) := by rw [h1]

/-- Recursive input space for levels `0 .. t` of the GUV tower. -/
def TowerInput (k₀ T : ℕ) : ℕ → Type
  | 0 => Fin 18 → TowerBlock k₀ T 0
  | t + 1 => (Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t

noncomputable instance instFintypeTowerInput (k₀ T : ℕ) : (t : ℕ) → Fintype (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      haveI := instFintypeTowerInput k₀ T t
      infer_instance

noncomputable instance instDecidableEqTowerInput (k₀ T : ℕ) :
    (t : ℕ) → DecidableEq (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      haveI := instDecidableEqTowerInput k₀ T t
      infer_instance

instance instNonemptyTowerInput (k₀ T : ℕ) : (t : ℕ) → Nonempty (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      have := instNonemptyTowerInput k₀ T t
      infer_instance

lemma towerInput_card (k₀ T : ℕ) :
    ∀ t ≤ T, Fintype.card (TowerInput k₀ T t) = (2 ^ (2 * 3 ^ (k₀ + T))) ^ (18 * (t + 1))
  | 0, h0 => by
      change Fintype.card (Fin 18 → TowerBlock k₀ T 0) = _
      rw [Fintype.card_fun, Fintype.card_fin, towerBlock_card k₀ T 0 h0]
  | t + 1, ht => by
      change Fintype.card ((Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t) = _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        towerBlock_card k₀ T (t + 1) ht, towerInput_card k₀ T t (Nat.le_of_succ_le ht),
        ← pow_add]
      congr 1; ring

lemma three_pow_le_two_mul_three_pow (k : ℕ) : 3 ^ k ≤ 2 * 3 ^ k := by omega

/-- Single-block `Mod2t` extractor at level `j ≤ T`, outputting `3^(k₀ + j)` bits. -/
noncomputable def towerBlockExt (k₀ T j : ℕ) :
    BinFieldSeed (k₀ + j) → TowerBlock k₀ T j → (Fin (3 ^ (k₀ + j)) → ZMod 2) :=
  let hpos : 0 < 3 ^ (T - j) := Nat.pow_pos (by decide)
  let e : TowerBlock k₀ T j ≃ (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hpos).symm) (Equiv.refl _)
  fun s x =>
    fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
      (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)) s (e x)

/-- Concrete `Mod2t` TVD bound for `towerBlockExt k₀ T j` on any source with max probability `≤ P_max`. -/
theorem towerBlockExt_tvd (k₀ T j : ℕ) (ν : FinDist (TowerBlock k₀ T j)) (P_max : ℝ)
    (hP_pos : 0 < P_max) (hν : ∀ x, ν.prob x ≤ P_max) :
    FinDist.tvd (strongExtDist ν (towerBlockExt k₀ T j)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
          (P_max + ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) := by
  let hpos : 0 < 3 ^ (T - j) := Nat.pow_pos (by decide)
  let e : TowerBlock k₀ T j ≃ (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hpos).symm) (Equiv.refl _)
  let ν' : FinDist (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) := ν.map e
  have hν'_prob : ∀ y, ν'.prob y = ν.prob (e.symm y) := by
    intro y
    unfold ν' FinDist.map; dsimp only
    have hfilt : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
    rw [hfilt, Finset.sum_singleton]
  have hmin : ν'.HasMinEntropy (-Real.logb 2 P_max) := by
    intro y
    rw [hν'_prob, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hP_pos]
    exact hν _
  have hstrong : strongExtDist ν (towerBlockExt k₀ T j) =
      strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
        (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _))) := by
    have hprob : ∀ p, (strongExtDist ν (towerBlockExt k₀ T j)).prob p =
        (strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
          (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)))).prob p := by
      rintro ⟨s, z⟩
      rw [strongExtDist_prob, strongExtDist_prob]
      congr 1
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
        unfold towerBlockExt; dsimp only [e]; rw [Equiv.apply_symm_apply]; exact hy.2
      · intro x _; rw [hν'_prob, e.symm_apply_apply]
    cases h1 : strongExtDist ν (towerBlockExt k₀ T j)
    cases h2 : strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
      (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)))
    congr; funext p; have := hprob p; rwa [h1, h2] at this
  rw [hstrong]
  have hmain := binFieldTruncExt_strongExt (k₀ + j) (3 ^ (k₀ + j)) (3 ^ (T - j) - 1)
    (three_pow_le_two_mul_three_pow _) ν' (-Real.logb 2 P_max) hmin
  rwa [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hP_pos] at hmain

/-- Concrete `t`-level GUV tower extractor: takes seed `BinFieldSeed k₀` and `TowerInput k₀ T t`,
outputs `BinFieldSeed (k₀ + t + 1)` (bit-length `6 * 3^(k₀ + t + 1) = 18 * 3^(k₀ + t)`). -/
noncomputable def guvTowerExt (k₀ T : ℕ) :
    (t : ℕ) → BinFieldSeed k₀ → TowerInput k₀ T t → BinFieldSeed (k₀ + t + 1)
  | 0, s₀, w =>
      seedStepEquiv (k₀ + 0) (fun i => towerBlockExt k₀ T 0 s₀ (w i))
  | t + 1, s₀, w =>
      let s₁ := guvTowerExt k₀ T t s₀ w.2
      seedStepEquiv (k₀ + t + 1) (fun i => towerBlockExt k₀ T (t + 1) s₁ (w.1 i))

/-- Helper: transporting the output of a strong extractor through an equivalence preserves TVD. -/
private lemma strongExtDist_comp_equiv_tvd {X S Z₁ Z₂ : Type*}
    [Fintype X] [DecidableEq X]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Z₁] [Nonempty Z₁] [DecidableEq Z₁]
    [Fintype Z₂] [Nonempty Z₂] [DecidableEq Z₂]
    (μ : FinDist X) (ext : S → X → Z₁) (e : Z₁ ≃ Z₂) :
    FinDist.tvd (strongExtDist μ (fun s x => e (ext s x))) FinDist.univUniform ≤
      FinDist.tvd (strongExtDist μ ext) FinDist.univUniform := by
  let eOut : S × Z₁ ≃ S × Z₂ := Equiv.prodCongr (Equiv.refl S) e
  have hreal : (strongExtDist μ ext).map eOut = strongExtDist μ (fun s x => e (ext s x)) := by
    have hprob : ∀ p : S × Z₂, ((strongExtDist μ ext).map eOut).prob p =
        (strongExtDist μ (fun s x => e (ext s x))).prob p := by
      rintro ⟨s, z₂⟩
      unfold FinDist.map; dsimp only
      have hfilt : Finset.univ.filter (fun p : S × Z₁ => eOut p = (s, z₂)) = {(s, e.symm z₂)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by
            have := congrArg eOut.symm h
            rw [eOut.symm_apply_apply] at this
            exact this,
          fun h => by rw [h]; simp [eOut]⟩
      rw [hfilt, Finset.sum_singleton, strongExtDist_prob, strongExtDist_prob]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [h, e.apply_symm_apply], fun h => by rw [← h, e.symm_apply_apply]⟩
    cases h1 : (strongExtDist μ ext).map eOut
    cases h2 : strongExtDist μ (fun s x => e (ext s x))
    congr; funext p; have := hprob p; rwa [h1, h2] at this
  have hunif : (FinDist.univUniform (α := S × Z₁)).map eOut = FinDist.univUniform := by
    have hprob : ∀ p : S × Z₂,
        ((FinDist.univUniform (α := S × Z₁)).map eOut).prob p =
        (FinDist.univUniform (α := S × Z₂)).prob p := by
      intro p
      unfold FinDist.map FinDist.univUniform; dsimp only
      have hfilt : Finset.univ.filter (fun q => eOut q = p) = {eOut.symm p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by rw [← h, eOut.symm_apply_apply], fun h => by rw [h, eOut.apply_symm_apply]⟩
      rw [hfilt, Finset.sum_singleton, Fintype.card_congr eOut]
    cases h1 : (FinDist.univUniform (α := S × Z₁)).map eOut
    cases h2 : (FinDist.univUniform (α := S × Z₂))
    congr; funext p; have := hprob p; rwa [h1, h2] at this
  rw [← hreal, ← hunif]
  exact tvd_map_le _ _ eOut

/-- **Concrete `t`-Level GUV Tower Strong Extractor Theorem**:
For any `t ≤ T` and any distribution `μ` on `TowerInput k₀ T t` with entropy deficiency `D_def`
(i.e. `∀ w, μ.prob w ≤ D_def / |TowerInput k₀ T t|`), if for every level `j ≤ t` the single-block
`Mod2t` error on max probability `P_max := D_def / (δ_split ^ t * δ_step * 2^(2 * 3^(k₀ + T)))`
is at most `ε_blk`, then:
  `tvd (strongExtDist μ (guvTowerExt k₀ T t)) univUniform ≤ t * δ_split + 18 * (t + 1) * (δ_step + ε_blk)`. -/
theorem guvTowerExt_strongExt (k₀ T : ℕ) :
    ∀ (t : ℕ) (_ht : t ≤ T) (μ : FinDist (TowerInput k₀ T t))
      (D_def δ_split δ_step ε_blk : ℝ)
      (_hD_pos : 0 < D_def) (_hδs_pos : 0 < δ_split) (_hδs_le : δ_split ≤ 1)
      (_hδst_pos : 0 < δ_step) (_hε : 0 ≤ ε_blk)
      (_hμ : ∀ w, μ.prob w ≤ D_def / (Fintype.card (TowerInput k₀ T t) : ℝ))
      (_hblk : ∀ j ≤ t,
        (1 / 2 : ℝ) * Real.sqrt
          ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
            (D_def / (δ_split ^ t * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) +
              ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) ≤ ε_blk),
      FinDist.tvd (strongExtDist μ (guvTowerExt k₀ T t)) FinDist.univUniform ≤
        (t : ℝ) * δ_split + (18 * (t + 1) : ℝ) * (δ_step + ε_blk)
  | 0, h0, μ, D_def, δ_split, δ_step, ε_blk, hD_pos, _hδs_pos, _hδs_le, hδst_pos, hε, hμ, hblk => by
      have hcard0 : (Fintype.card (TowerInput k₀ T 0) : ℝ) =
          ((2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) ^ 18 := by
        rw [towerInput_card k₀ T 0 h0]; push_cast; norm_num
      have hcardB : (Fintype.card (TowerBlock k₀ T 0) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by
        rw [towerBlock_card k₀ T 0 h0]; push_cast; rfl
      have hB_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by positivity
      have hstep : FinDist.tvd
          (strongExtDist μ (fun s w i => towerBlockExt k₀ T 0 s (w i)))
          FinDist.univUniform ≤ (18 : ℝ) * (δ_step + ε_blk) := by
        refine iterated_seed_reuse_tvd 18 μ (D_def / (Fintype.card (TowerInput k₀ T 0) : ℝ))
          δ_step ε_blk hδst_pos hε (by positivity) hμ (towerBlockExt k₀ T 0) ?_
        intro ν hν
        have hP_eq : ((Fintype.card (TowerBlock k₀ T 0) : ℝ) ^ (18 - 1)) *
            (D_def / (Fintype.card (TowerInput k₀ T 0) : ℝ)) / δ_step =
            D_def / (δ_split ^ 0 * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
          rw [hcardB, hcard0, pow_zero, one_mul]
          have h17 : (18 : ℕ) - 1 = 17 := rfl
          rw [h17]
          field_simp [hδst_pos.ne', hB_pos.ne']
        rw [hP_eq] at hν
        have hP_pos : 0 < D_def / (δ_split ^ 0 * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
          rw [pow_zero, one_mul]; positivity
        exact (towerBlockExt_tvd k₀ T 0 ν _ hP_pos hν).trans (hblk 0 (le_refl 0))
      calc FinDist.tvd (strongExtDist μ (guvTowerExt k₀ T 0)) FinDist.univUniform
          ≤ FinDist.tvd (strongExtDist μ (fun s w i => towerBlockExt k₀ T 0 s (w i)))
              FinDist.univUniform :=
            strongExtDist_comp_equiv_tvd μ (fun s w i => towerBlockExt k₀ T 0 s (w i))
              (seedStepEquiv (k₀ + 0))
        _ ≤ (18 : ℝ) * (δ_step + ε_blk) := hstep
        _ = ((0 : ℕ) : ℝ) * δ_split + (18 * ((0 : ℕ) + 1) : ℝ) * (δ_step + ε_blk) := by
            push_cast; ring
  | t + 1, ht, μ, D_def, δ_split, δ_step, ε_blk, hD_pos, hδs_pos, hδs_le, hδst_pos, hε, hμ, hblk => by
      have ht_le : t ≤ T := Nat.le_of_succ_le ht
      have hcardB : (Fintype.card (TowerBlock k₀ T (t + 1)) : ℝ) =
          (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by
        rw [towerBlock_card k₀ T (t + 1) ht]; push_cast; rfl
      have hcardW1 : (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ) =
          ((2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) ^ 18 := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hcardB]
      have hcardW2 : (Fintype.card (TowerInput k₀ T t) : ℝ) =
          ((2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) ^ (18 * (t + 1)) := by
        rw [towerInput_card k₀ T t ht_le]; push_cast; rfl
      have hcardAll : (Fintype.card (TowerInput k₀ T (t + 1)) : ℝ) =
          (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ) *
            (Fintype.card (TowerInput k₀ T t) : ℝ) := by
        change (Fintype.card ((Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t) : ℝ) = _
        rw [Fintype.card_prod, Nat.cast_mul]
      have hB_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by positivity
      have hW1_pos : (0 : ℝ) < (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ) := by
        rw [hcardW1]; positivity
      have hW2_pos : (0 : ℝ) < (Fintype.card (TowerInput k₀ T t) : ℝ) := by
        rw [hcardW2]; positivity
      let M_inv : ℝ := D_def / (Fintype.card (TowerInput k₀ T (t + 1)) : ℝ)
      let θ : ℝ := δ_split / (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ)
      have hθ_pos : 0 < θ := div_pos hδs_pos hW1_pos
      have hε2_nn : 0 ≤ (t : ℝ) * δ_split + (18 * (t + 1) : ℝ) * (δ_step + ε_blk) := by positivity
      -- Apply `guv_block_amp_step_tvd` to `(Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t`
      have hamp := guv_block_amp_step_tvd 18 μ M_inv θ δ_step ε_blk
        ((t : ℝ) * δ_split + (18 * (t + 1) : ℝ) * (δ_step + ε_blk))
        hθ_pos hδst_pos hε hε2_nn (by positivity) hμ
        (guvTowerExt k₀ T t) (towerBlockExt k₀ T (t + 1))
        (fun ν hν => by
          have hν' : ∀ w, ν.prob w ≤ (D_def / δ_split) / (Fintype.card (TowerInput k₀ T t) : ℝ) := by
            intro w
            refine (hν w).trans (le_of_eq ?_)
            unfold M_inv θ
            rw [hcardAll]
            field_simp [hδs_pos.ne', hW1_pos.ne', hW2_pos.ne']
          refine guvTowerExt_strongExt k₀ T t ht_le ν (D_def / δ_split) δ_split δ_step ε_blk
            (div_pos hD_pos hδs_pos) hδs_pos hδs_le hδst_pos hε hν' ?_
          intro j hj
          have hP_eq : (D_def / δ_split) / (δ_split ^ t * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) =
              D_def / (δ_split ^ (t + 1) * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
            rw [pow_succ]; field_simp [hδs_pos.ne', hδst_pos.ne', hB_pos.ne']
          rw [hP_eq]
          exact hblk j (Nat.le_succ_of_le hj))
        (fun ν hν => by
          have hP_le : ((Fintype.card (TowerBlock k₀ T (t + 1)) : ℝ) ^ (18 - 1)) *
              ((Fintype.card (TowerInput k₀ T t) : ℝ) * M_inv) / δ_step ≤
              D_def / (δ_split ^ (t + 1) * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
            have heq : ((Fintype.card (TowerBlock k₀ T (t + 1)) : ℝ) ^ (18 - 1)) *
                ((Fintype.card (TowerInput k₀ T t) : ℝ) * M_inv) / δ_step =
                D_def / (δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
              unfold M_inv
              rw [hcardAll, hcardW1, hcardB]
              have h17 : (18 : ℕ) - 1 = 17 := rfl
              rw [h17]
              field_simp [hδst_pos.ne', hB_pos.ne', hW2_pos.ne']
            rw [heq]
            have hpow_le : δ_split ^ (t + 1) ≤ 1 := pow_le_one₀ hδs_pos.le hδs_le
            have hden_pos : 0 < δ_split ^ (t + 1) * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by
              positivity
            have hden_le : δ_split ^ (t + 1) * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) ≤
                δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by
              nlinarith [mul_pos hδst_pos hB_pos]
            exact div_le_div_of_nonneg_left hD_pos.le hden_pos hden_le
          have hP_pos : 0 < D_def / (δ_split ^ (t + 1) * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) := by
            positivity
          exact (towerBlockExt_tvd k₀ T (t + 1) ν _ hP_pos
            (fun x => (hν x).trans hP_le)).trans (hblk (t + 1) (le_refl _)))
      -- Project `(s₀, (s₁, (Fin 18 → Fin (3^(k₀+t+1)) → ZMod 2)))` to `(s₀, BinFieldSeed (k₀+t+2))`
      let proj : BinFieldSeed k₀ × (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2)) →
          BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2) :=
        fun p => (p.1, seedStepEquiv (k₀ + t + 1) p.2.2)
      let compAmp : BinFieldSeed k₀ → TowerInput k₀ T (t + 1) →
          BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2) :=
        fun s₀ w => let s₁ := guvTowerExt k₀ T t s₀ w.2
          (s₁, fun i => towerBlockExt k₀ T (t + 1) s₁ (w.1 i))
      have hmap_real : (strongExtDist μ compAmp).map proj =
          strongExtDist μ (guvTowerExt k₀ T (t + 1)) := by
        have hprob : ∀ q : BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2),
            ((strongExtDist μ compAmp).map proj).prob q =
            (strongExtDist μ (guvTowerExt k₀ T (t + 1))).prob q := by
          rintro ⟨s₀, z⟩
          unfold FinDist.map; dsimp only
          rw [strongExtDist_prob]
          let zRaw := (seedStepEquiv (k₀ + t + 1)).symm z
          have hfilt : Finset.univ.filter (fun p => proj p = (s₀, z)) =
              Finset.univ.image (fun s₁ : BinFieldSeed (k₀ + t + 1) => (s₀, (s₁, zRaw))) := by
            ext ⟨s₀', s₁, f⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, proj,
              Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, hz⟩
              refine ⟨s₁, rfl, rfl, ?_⟩
              dsimp only [zRaw]; rw [← hz, Equiv.symm_apply_apply]
            · rintro ⟨s₁', rfl, rfl, rfl⟩
              exact ⟨rfl, Equiv.apply_symm_apply _ _⟩
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)]
          have hsum_eq : ∑ s₁ : BinFieldSeed (k₀ + t + 1),
              (strongExtDist μ compAmp).prob (s₀, (s₁, zRaw)) =
              (1 / (Fintype.card (BinFieldSeed k₀) : ℝ)) *
                ∑ s₁ : BinFieldSeed (k₀ + t + 1),
                  ∑ w ∈ Finset.univ.filter (fun w : TowerInput k₀ T (t + 1) =>
                    compAmp s₀ w = (s₁, zRaw)), μ.prob w := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s₁ _ => ?_)
            exact strongExtDist_prob μ compAmp s₀ (s₁, zRaw)
          rw [hsum_eq]; congr 1
          rw [← Finset.sum_sigma (s := Finset.univ)
            (t := fun s₁ => Finset.univ.filter (fun w => compAmp s₀ w = (s₁, zRaw)))
            (f := fun p => μ.prob p.2)]
          refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
          · intro ⟨s₁, w⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h2 := congrArg Prod.snd hp
            change (fun i => towerBlockExt k₀ T (t + 1) (guvTowerExt k₀ T t s₀ w.2) (w.1 i)) = zRaw at h2
            change seedStepEquiv (k₀ + t + 1)
              (fun i => towerBlockExt k₀ T (t + 1) (guvTowerExt k₀ T t s₀ w.2) (w.1 i)) = z
            rw [h2]; exact Equiv.apply_symm_apply _ _
          · intro ⟨s₁, w₁⟩ hp₁ ⟨s₁', w₂⟩ hp₂ hw
            dsimp only at hw; subst hw
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
            have h1 := congrArg Prod.fst hp₁
            have h2 := congrArg Prod.fst hp₂
            have hs : s₁ = s₁' := h1.symm.trans h2
            subst hs; rfl
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨⟨guvTowerExt k₀ T t s₀ w.2, w⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
            refine Prod.ext rfl ?_
            have hz := hw.2
            change seedStepEquiv (k₀ + t + 1)
              (fun i => towerBlockExt k₀ T (t + 1) (guvTowerExt k₀ T t s₀ w.2) (w.1 i)) = z at hz
            dsimp only [zRaw]; rw [← hz, Equiv.symm_apply_apply]
          · intro _ _; rfl
        cases h1 : (strongExtDist μ compAmp).map proj
        cases h2 : strongExtDist μ (guvTowerExt k₀ T (t + 1))
        congr; funext q; have := hprob q; rwa [h1, h2] at this
      have hmap_unif : (FinDist.univUniform (α := BinFieldSeed k₀ ×
          (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2)))).map proj =
          FinDist.univUniform := by
        have hprob : ∀ q : BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2),
            ((FinDist.univUniform (α := BinFieldSeed k₀ ×
              (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2)))).map proj).prob q =
            (FinDist.univUniform (α := BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2))).prob q := by
          rintro ⟨s₀, z⟩
          unfold FinDist.map FinDist.univUniform; dsimp only
          let zRaw := (seedStepEquiv (k₀ + t + 1)).symm z
          have hfilt : Finset.univ.filter (fun p => proj p = (s₀, z)) =
              Finset.univ.image (fun s₁ : BinFieldSeed (k₀ + t + 1) => (s₀, (s₁, zRaw))) := by
            ext ⟨s₀', s₁, f⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, proj,
              Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, hz⟩
              refine ⟨s₁, rfl, rfl, ?_⟩
              dsimp only [zRaw]; rw [← hz, Equiv.symm_apply_apply]
            · rintro ⟨s₁', rfl, rfl, rfl⟩
              exact ⟨rfl, Equiv.apply_symm_apply _ _⟩
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have heqC : Fintype.card (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2) =
              Fintype.card (BinFieldSeed (k₀ + t + 2)) :=
            Fintype.card_congr (seedStepEquiv (k₀ + t + 1))
          have hcardL : Fintype.card (BinFieldSeed k₀ ×
              (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2))) =
              Fintype.card (BinFieldSeed k₀) *
                (Fintype.card (BinFieldSeed (k₀ + t + 1)) * Fintype.card (BinFieldSeed (k₀ + t + 2))) := by
            rw [Fintype.card_prod (α := BinFieldSeed k₀),
              Fintype.card_prod (α := BinFieldSeed (k₀ + t + 1)), heqC]
          have hcardR : Fintype.card (BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2)) =
              Fintype.card (BinFieldSeed k₀) * Fintype.card (BinFieldSeed (k₀ + t + 2)) :=
            Fintype.card_prod _ _
          rw [hcardL, hcardR]
          have hc1 : (Fintype.card (BinFieldSeed (k₀ + t + 1)) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hc0 : (Fintype.card (BinFieldSeed k₀) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hc2 : (Fintype.card (BinFieldSeed (k₀ + t + 2)) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          push_cast
          field_simp [hc0, hc1, hc2]
        cases h1 : (FinDist.univUniform (α := BinFieldSeed k₀ ×
          (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2)))).map proj
        cases h2 : (FinDist.univUniform (α := BinFieldSeed k₀ × BinFieldSeed (k₀ + t + 2)))
        congr; funext q; have := hprob q; rwa [h1, h2] at this
      have hθ_mul : (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ) * θ = δ_split := by
        unfold θ; field_simp [hW1_pos.ne']
      calc FinDist.tvd (strongExtDist μ (guvTowerExt k₀ T (t + 1))) FinDist.univUniform
          = FinDist.tvd ((strongExtDist μ compAmp).map proj)
              ((FinDist.univUniform (α := BinFieldSeed k₀ ×
                (BinFieldSeed (k₀ + t + 1) × (Fin 18 → Fin (3 ^ (k₀ + t + 1)) → ZMod 2)))).map proj) := by
            rw [hmap_real, hmap_unif]
        _ ≤ FinDist.tvd (strongExtDist μ compAmp) FinDist.univUniform := tvd_map_le _ _ proj
        _ ≤ (Fintype.card (Fin 18 → TowerBlock k₀ T (t + 1)) : ℝ) * θ +
              ((t : ℝ) * δ_split + (18 * (t + 1) : ℝ) * (δ_step + ε_blk)) +
              (18 : ℝ) * (δ_step + ε_blk) := hamp
        _ = ((t + 1 : ℕ) : ℝ) * δ_split + (18 * ((t + 1 : ℕ) + 1) : ℝ) * (δ_step + ε_blk) := by
            rw [hθ_mul]; push_cast; ring

end GUVTower

section ConcreteOuterExtractor

/-- **Concrete End-to-End Outer Strong Seeded Extractor (`Mod2n` PV + `guvTowerExt`)**:
Given an irreducible degree-`n₀` polynomial `E` over a finite field `F` with
`|(Fin m → F)| = |TowerInput k₀ T T|` (equivalently `m * log₂|F| = 18 * (T + 1) * 2 * 3^(k₀ + T)`),
composing `Mod2n.pv_lossless_condenser_tvd` with `guvTowerExt k₀ T T` via
`condenser_compose_strongExt_tvd` yields a **100% concrete** strong seeded extractor
  `ext : (F × BinFieldSeed k₀) → (Fin n₀ → F) → BinFieldSeed (k₀ + T + 1)`
with NO abstract `hExt` hypothesis! -/
theorem pv_guvTower_strongExt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n₀ D m h t_hit k₀ T : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (hK_card : D * h ^ m ≤ Fintype.card (F × (Fin m → F)))
    (eY : (Fin m → F) ≃ TowerInput k₀ T T)
    (B : Finset (Fin n₀ → F)) (hB : B.Nonempty)
    (δ_pv δ_split δ_step ε_blk : ℝ)
    (hδpv_pos : 0 < δ_pv) (hδs_pos : 0 < δ_split) (hδs_le : δ_split ≤ 1)
    (hδst_pos : 0 < δ_step) (hε : 0 ≤ ε_blk)
    (hblk : ∀ j ≤ T,
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
          (((Fintype.card (F × (Fin m → F)) : ℝ) / (((D * h ^ m : ℕ) : ℝ) * δ_pv)) /
              (δ_split ^ T * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) +
            ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) ≤ ε_blk) :
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let pvMap : F → (Fin n₀ → F) → TowerInput k₀ T T :=
      fun s₁ x => eY (pvEval E h m (toPoly x) s₁).2
    let compExt : (F × BinFieldSeed k₀) → (Fin n₀ → F) → BinFieldSeed (k₀ + T + 1) :=
      fun s x => guvTowerExt k₀ T T s.2 (pvMap s.1 x)
    FinDist.tvd (strongExtDist (FinDist.uniform B hB) compExt) FinDist.univUniform ≤
      2 * (((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ)) +
        δ_pv + ((T : ℝ) * δ_split + (18 * (T + 1) : ℝ) * (δ_step + ε_blk)) := by
  intro toPoly pvMap compExt
  obtain ⟨ρ', hρ'_max, hρ'_tvd⟩ :=
    pv_lossless_condenser_tvd E hE_monic hE_irred hE_deg hD hDn hh ht hK_card B hB
  -- Push `ρ'` along `id × eY` from `F × (Fin m → F)` to `F × TowerInput k₀ T T`
  let eAll : F × (Fin m → F) ≃ F × TowerInput k₀ T T := Equiv.prodCongr (Equiv.refl F) eY
  let ρ'' : FinDist (F × TowerInput k₀ T T) := ρ'.map eAll
  have hρ''_prob : ∀ p, ρ''.prob p = ρ'.prob (eAll.symm p) := by
    intro p
    unfold ρ'' FinDist.map; dsimp only
    have hfilt : Finset.univ.filter (fun q => eAll q = p) = {eAll.symm p} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, eAll.symm_apply_apply], fun h => by rw [h, eAll.apply_symm_apply]⟩
    rw [hfilt, Finset.sum_singleton]
  have hρ''_max : ∀ p, ρ''.prob p ≤ (1 : ℝ) / ((D * h ^ m : ℕ) : ℝ) := by
    intro p; rw [hρ''_prob]; exact hρ'_max _
  have hmap_pv : (((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
      (fun p => pvEval E h m (toPoly p.2) p.1)).map eAll =
      strongExtDist (FinDist.uniform B hB) pvMap := by
    have hprob : ∀ q : F × TowerInput k₀ T T,
        ((((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
          (fun p => pvEval E h m (toPoly p.2) p.1)).map eAll).prob q =
        (strongExtDist (FinDist.uniform B hB) pvMap).prob q := by
      rintro ⟨s₁, y⟩
      unfold FinDist.map; dsimp only
      have hfilt : Finset.univ.filter (fun p => eAll p = (s₁, y)) = {(s₁, eY.symm y)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by
            have := congrArg eAll.symm h
            rw [eAll.symm_apply_apply] at this
            exact this,
          fun h => by rw [h]; simp [eAll]⟩
      rw [hfilt, Finset.sum_singleton, strongExtDist_prob]
      unfold FinDist.prod FinDist.univUniform; dsimp only
      have hfilt2 : Finset.univ.filter (fun p : F × (Fin n₀ → F) =>
          pvEval E h m (toPoly p.2) p.1 = (s₁, eY.symm y)) =
          (Finset.univ.filter (fun x : Fin n₀ → F => pvMap s₁ x = y)).image (fun x => (s₁, x)) := by
        ext ⟨s₁', x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro heq
          have h1 : s₁' = s₁ := congrArg Prod.fst heq
          subst h1
          refine ⟨x, ?_, rfl, rfl⟩
          have h2 : (pvEval E h m (toPoly x) s₁').2 = eY.symm y := congrArg Prod.snd heq
          dsimp only [pvMap]; rw [h2, eY.apply_symm_apply]
        · rintro ⟨x', hx', rfl, rfl⟩
          refine Prod.ext rfl ?_
          dsimp only [pvMap] at hx'
          rw [← hx', eY.symm_apply_apply]
      rw [hfilt2, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), ← Finset.mul_sum]
    cases h1 : (((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
      (fun p => pvEval E h m (toPoly p.2) p.1)).map eAll
    cases h2 : strongExtDist (FinDist.uniform B hB) pvMap
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  have hcond_tvd : FinDist.tvd (strongExtDist (FinDist.uniform B hB) pvMap) ρ'' ≤
      ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
    rw [← hmap_pv]
    exact (tvd_map_le _ _ eAll).trans hρ'_tvd
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let θ_pv : ℝ := δ_pv / (Fintype.card F : ℝ)
  have hθpv_pos : 0 < θ_pv := div_pos hδpv_pos hF_pos
  have hε2_nn : 0 ≤ (T : ℝ) * δ_split + (18 * (T + 1) : ℝ) * (δ_step + ε_blk) := by positivity
  have hcomp := condenser_compose_strongExt_tvd (FinDist.uniform B hB) pvMap (guvTowerExt k₀ T T)
    ρ'' ((1 : ℝ) / ((D * h ^ m : ℕ) : ℝ)) θ_pv
    (((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ))
    ((T : ℝ) * δ_split + (18 * (T + 1) : ℝ) * (δ_step + ε_blk))
    hθpv_pos hε2_nn hρ''_max hcond_tvd
    (fun ν hν => by
      have hDh_pos : (0 : ℝ) < ((D * h ^ m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hD (Nat.pow_pos hh))
      have hY_pos : (0 : ℝ) < (Fintype.card (TowerInput k₀ T T) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hDdef_pos : 0 < (Fintype.card (F × (Fin m → F)) : ℝ) /
          (((D * h ^ m : ℕ) : ℝ) * δ_pv) := by positivity
      have hν' : ∀ w, ν.prob w ≤
          ((Fintype.card (F × (Fin m → F)) : ℝ) / (((D * h ^ m : ℕ) : ℝ) * δ_pv)) /
            (Fintype.card (TowerInput k₀ T T) : ℝ) := by
        intro w
        refine (hν w).trans (le_of_eq ?_)
        unfold θ_pv
        rw [Fintype.card_prod, Fintype.card_congr eY]
        push_cast
        field_simp [hF_pos.ne', hY_pos.ne', hDh_pos.ne', hδpv_pos.ne']
      exact guvTowerExt_strongExt k₀ T T (le_refl T) ν
        ((Fintype.card (F × (Fin m → F)) : ℝ) / (((D * h ^ m : ℕ) : ℝ) * δ_pv))
        δ_split δ_step ε_blk hDdef_pos hδs_pos hδs_le hδst_pos hε hν' hblk)
  have hθ_mul : (Fintype.card F : ℝ) * θ_pv = δ_pv := by
    unfold θ_pv; field_simp [hF_pos.ne']
  rwa [hθ_mul] at hcomp

end ConcreteOuterExtractor

end Erdos78CZ16

end

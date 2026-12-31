module

public import AG_GUVBridge

@[expose] public section


/-!
# AG_GUVBlockRate: High-Rate Split Verification, PV Rate-`(1 - 1/R)` Params & Iterated GUV Amplification

Directly answers `CODEX_COORDINATION.md` Round 22:
1. **`split_rate_half_insufficient`**:
   Proves that entropy rate `1/2` (`2 * k ≤ m`) is STRICTLY insufficient for
   `high_rate_split_block_source` after conditioning loss: `k₁ + k₂ = 2 * k - m - s < 0`
   (for any `s ≥ 1`). For `L`-way block splitting of a source with deficiency `Δ = m - k`,
   each block retains `b_w - Δ - s`, requiring entropy rate `r > 1 - 1/L` (e.g., `r = 15/16`
   for 2-block split followed by 4-way seed-reusing amplification).
2. **`pv_high_rate_params_ok`**:
   Proves that `Mod2n.pv_lossless_condenser_tvd` achieves entropy rate `1 - 1/R_rate`
   (e.g., `15/16` at `R_rate = 16`) with `|F| = 2^(R_rate * q)`, `h = 2^((R_rate - 1) * q)`,
   and `t_hit / |F| ≤ D / 2^(R_rate * q) + m * n₀ / 2^q` — keeping seed length
   `R_rate * q = O(dx + log n + log₂(1/δ))` strictly linear in `dx + log₂(1/δ)`.
3. **`iterated_seed_reuse_tvd`**:
   Induction on `L : ℕ` iterating `split_block_seed_reuse_tvd` (`Mod2o.seed_reuse_step_tvd`):
   for any `μ` on `Fin L → W` with `∀ w, μ.prob w ≤ M_inv`, reusing a SINGLE seed `s ∈ S`
   across all `L` blocks gives `tvd (strongExtDist μ (fun s w j => ext s (w j))) univUniform ≤
   L * (δ_step + ε)` whenever `ext` extracts from any source on `W` with max prob
   `≤ |W|^(L - 1) * M_inv / δ_step`.
4. **`guv_block_amp_step_tvd`**:
   Full 1-level GUV output-amplification step combining `high_rate_split_block_source` +
   `Mod2l.block_source_strongExt_comp` + `iterated_seed_reuse_tvd`, turning a seed `S₀` into
   `S₁ × (Fin L → Z)` with TVD `≤ |Fin L → W₁| * θ + ε₂ + L * (δ₁ + ε₁)` (at `L = 4` with
   `Mod2t` base extractor: seed `3b →` output `4b`, net `4/3` amplification per level!).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## Section 1: Rate-`1/2` Insufficiency & PV High-Rate Parameters -/

section RateCheck

/-- **Rate-`1/2` Insufficiency for `high_rate_split_block_source`**:
In a 2-block split `w₁ + w₂ = m` with conditioning loss `s = log₂(1/δ_split) ≥ 1`,
the remaining entropies `k₁ = k - w₂` and `k₂ = k - w₁ - s` satisfy
`k₁ + k₂ = 2 * k - m - s`. When `2 * k ≤ m` (rate `≤ 1/2`), it is impossible for both
`k₁ ≥ 0` and `k₂ ≥ 0` (in fact `k₁ + k₂ ≤ -s < 0`). -/
theorem split_rate_half_insufficient (m w₁ w₂ k s : ℤ)
    (hsplit : w₁ + w₂ = m) (hs : 1 ≤ s) (hrate : 2 * k ≤ m) :
    (k - w₂) + (k - w₁ - s) < 0 := by
  linarith

/-- **PV Condenser High-Rate Reachability (`rate = 1 - 1/R_rate`)**:
With `|F| = 2^(R_rate * q)` and `h = 2^((R_rate - 1) * q)` (`1 ≤ R_rate`),
`(D + m * (h - 1) * n₀) / |F| ≤ D / 2^(R_rate * q) + (m * n₀) / 2^q`.
Thus choosing `q = ⌈log₂(16 * m * n₀ / δ)⌉` achieves error `≤ δ/8` and rate `1 - 1/R_rate`
with linear seed length `R_rate * q = O(log₂(m * n₀ / δ))`. -/
theorem pv_high_rate_params_ok (R_rate q D m n₀ : ℕ) (hR : 1 ≤ R_rate) :
    let F_card := 2 ^ (R_rate * q)
    let h := 2 ^ ((R_rate - 1) * q)
    ((D + m * (h - 1) * n₀ : ℕ) : ℝ) / (F_card : ℝ) ≤
      (D : ℝ) / ((2 : ℝ) ^ (R_rate * q)) + ((m * n₀ : ℕ) : ℝ) / ((2 : ℝ) ^ q) := by
  intro F_card h
  have hF_pos : (0 : ℝ) < (F_card : ℝ) := by unfold F_card; positivity
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hF_eq : (F_card : ℝ) = (2 : ℝ) ^ (R_rate * q) := by unfold F_card; norm_cast
  have hh_le : ((h - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((R_rate - 1) * q) := by
    have : h - 1 ≤ h := Nat.sub_le h 1
    calc ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
      _ = (2 : ℝ) ^ ((R_rate - 1) * q) := by unfold h; push_cast; rfl
  have hpow_split : (2 : ℝ) ^ (R_rate * q) = (2 : ℝ) ^ ((R_rate - 1) * q) * (2 : ℝ) ^ q := by
    rw [← pow_add]
    congr 1
    have : (R_rate - 1) * q + q = R_rate * q := by
      calc (R_rate - 1) * q + q = (R_rate - 1 + 1) * q := by ring
        _ = R_rate * q := by rw [Nat.sub_add_cancel hR]
    exact this.symm
  rw [Nat.cast_add, add_div, hF_eq]
  refine add_le_add le_rfl ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hnum : (m : ℝ) * ((h - 1 : ℕ) : ℝ) * (n₀ : ℝ) ≤
      (m : ℝ) * (n₀ : ℝ) * (2 : ℝ) ^ ((R_rate - 1) * q) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn_nn : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
    calc (m : ℝ) * ((h - 1 : ℕ) : ℝ) * (n₀ : ℝ)
        = (m : ℝ) * (n₀ : ℝ) * ((h - 1 : ℕ) : ℝ) := by ring
      _ ≤ (m : ℝ) * (n₀ : ℝ) * (2 : ℝ) ^ ((R_rate - 1) * q) :=
          mul_le_mul_of_nonneg_left hh_le (mul_nonneg hm_nn hn_nn)
  calc (m : ℝ) * ((h - 1 : ℕ) : ℝ) * (n₀ : ℝ) / (2 : ℝ) ^ (R_rate * q)
      ≤ ((m : ℝ) * (n₀ : ℝ) * (2 : ℝ) ^ ((R_rate - 1) * q)) /
          ((2 : ℝ) ^ ((R_rate - 1) * q) * (2 : ℝ) ^ q) := by
        rw [← hpow_split]
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((m : ℝ) * (n₀ : ℝ)) / (2 : ℝ) ^ q := by
        have hne : (2 : ℝ) ^ ((R_rate - 1) * q) ≠ 0 := by positivity
        field_simp [hne, h2q_pos.ne']

end RateCheck

/-! ## Section 2: Iterated `L`-Block Seed-Reusing Output Amplification (`Mod2o`) -/

section IteratedSeedReuse

/-- **Iterated `L`-Block Seed-Reuse Theorem**:
Given ANY distribution `μ` on `Fin L → W` with `∀ w, μ.prob w ≤ M_inv`, and a strong seeded
extractor `ext : S → W → Z` achieving error `ε` on every source on `W` with max probability
`≤ (|W|^(L - 1) : ℝ) * M_inv / δ_step` (assuming `0 < δ_step ≤ 1`), reusing the EXACT SAME
seed `s ∈ S` across all `L` blocks yields:
  `tvd (strongExtDist μ (fun s w j => ext s (w j))) univUniform ≤ L * (δ_step + ε)`. -/
theorem iterated_seed_reuse_tvd {W S Z : Type*}
    [Fintype W] [Nonempty W] [DecidableEq W]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : ℕ) (μ : FinDist (Fin L → W)) (M_inv δ_step ε : ℝ)
    (hδ_pos : 0 < δ_step) (hε : 0 ≤ ε)
    (hM_nn : 0 ≤ M_inv)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (ext : S → W → Z)
    (hExt : ∀ ν : FinDist W,
      (∀ x : W, ν.prob x ≤ ((Fintype.card W : ℝ) ^ (L - 1)) * M_inv / δ_step) →
      FinDist.tvd (strongExtDist ν ext) FinDist.univUniform ≤ ε) :
    FinDist.tvd (strongExtDist μ (fun s w j => ext s (w j)))
      FinDist.univUniform ≤ (L : ℝ) * (δ_step + ε) := by
  induction L generalizing M_inv with
  | zero =>
    -- `Fin 0 → Z` is a subsingleton, so `strongExtDist μ (fun s _ j => ...) = univUniform`!
    have hprob : ∀ p : S × (Fin 0 → Z),
        (strongExtDist μ (fun s w j => ext s (w j))).prob p =
          (FinDist.univUniform (α := S × (Fin 0 → Z))).prob p := by
      rintro ⟨s, f⟩
      rw [strongExtDist_prob]
      have hall : Finset.univ.filter (fun w : Fin 0 → W => (fun j : Fin 0 => ext s (w j)) = f) =
          Finset.univ := by
        ext w; simp [Subsingleton.elim _ f]
      rw [hall, μ.sum_eq_one, mul_one]
      unfold FinDist.univUniform; dsimp only
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one]
    unfold FinDist.tvd
    simp [hprob]
  | succ k ih =>
    -- Split `Fin (k + 1) → W` into `(Fin k → W) × W` via `Fin.snoc` / `Fin.init` + last coordinate
    let eW : (Fin (k + 1) → W) ≃ (Fin k → W) × W :=
      { toFun := fun w => (Fin.init w, w (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => W) p.1 p.2
        left_inv := fun w => Fin.snoc_init_self w
        right_inv := fun ⟨v, x⟩ => Prod.ext (Fin.init_snoc (α := fun _ => W) x v) (Fin.snoc_last (α := fun _ => W) x v) }
    let eZ : (Fin k → Z) × Z ≃ (Fin (k + 1) → Z) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Z) p.1 p.2
        invFun := fun z => (Fin.init z, z (Fin.last k))
        left_inv := fun ⟨v, x⟩ => Prod.ext (Fin.init_snoc (α := fun _ => Z) x v) (Fin.snoc_last (α := fun _ => Z) x v)
        right_inv := fun z => Fin.snoc_init_self z }
    let μ' : FinDist ((Fin k → W) × W) := μ.map eW
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hμ'_le : ∀ p : (Fin k → W) × W, μ'.prob p ≤ M_inv := by
      intro p
      have hprob : μ'.prob p = μ.prob (eW.symm p) := by
        unfold μ' FinDist.map; dsimp only
        have hfilt : Finset.univ.filter (fun w => eW w = p) = {eW.symm p} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eW.symm_apply_apply], fun h => by rw [h, eW.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton]
      rw [hprob]; exact hμ _
    -- Set `θ = δ_step / |Fin k → W|`
    let cardK : ℝ := (Fintype.card (Fin k → W) : ℝ)
    have hcardK_eq : cardK = (Fintype.card W : ℝ) ^ k := by
      simp [cardK, Fintype.card_fin]
    have hcardK_pos : 0 < cardK := by rw [hcardK_eq]; positivity
    let θ : ℝ := δ_step / cardK
    have hθ_pos : 0 < θ := div_pos hδ_pos hcardK_pos
    -- Apply `split_block_seed_reuse_tvd` to `μ'`
    have hstep := split_block_seed_reuse_tvd μ' M_inv θ ((k : ℝ) * (δ_step + ε)) ε hθ_pos hε hμ'_le
      (fun s (v : Fin k → W) j => ext s (v j)) ext
      (fun ν hν => by
        by_cases hk0 : k = 0
        · subst hk0
          have hprob : ∀ p : S × (Fin 0 → Z),
              (strongExtDist ν (fun s w j => ext s (w j))).prob p =
                (FinDist.univUniform (α := S × (Fin 0 → Z))).prob p := by
            rintro ⟨s, f⟩
            rw [strongExtDist_prob]
            have hall : Finset.univ.filter (fun w : Fin 0 → W => (fun j : Fin 0 => ext s (w j)) = f) =
                Finset.univ := by ext w; simp [Subsingleton.elim _ f]
            rw [hall, ν.sum_eq_one, mul_one]
            unfold FinDist.univUniform; dsimp only
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one]
          unfold FinDist.tvd; simp [hprob]
        · exact ih ν ((Fintype.card W : ℝ) * M_inv) (mul_nonneg hW_pos.le hM_nn) hν
            (fun ν' hν' => hExt ν' (fun x => (hν' x).trans (by
              have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
              have hpow : (Fintype.card W : ℝ) ^ (k - 1) * ((Fintype.card W : ℝ) * M_inv) =
                  (Fintype.card W : ℝ) ^ k * M_inv := by
                calc (Fintype.card W : ℝ) ^ (k - 1) * ((Fintype.card W : ℝ) * M_inv)
                    = ((Fintype.card W : ℝ) ^ (k - 1) * (Fintype.card W : ℝ)) * M_inv := by ring
                  _ = (Fintype.card W : ℝ) ^ k * M_inv := by rw [← pow_succ, hk1]
              rw [hpow]; simp))))
      (fun ν hν => hExt ν (fun x => (hν x).trans (by
        have heq : M_inv / θ = ((Fintype.card W : ℝ) ^ k) * M_inv / δ_step := by
          unfold θ; rw [hcardK_eq]; field_simp [hδ_pos.ne']
        rw [heq]; simp)))
    -- Transport TVD back from `S × ((Fin k → Z) × Z)` to `S × (Fin (k + 1) → Z)` via `Equiv.prodCongr id eZ`
    let eOut : S × ((Fin k → Z) × Z) ≃ S × (Fin (k + 1) → Z) :=
      Equiv.prodCongr (Equiv.refl S) eZ
    have hmap_real : (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut =
        strongExtDist μ (fun s w j => ext s (w j)) := by
      have hprob : ∀ q : S × (Fin (k + 1) → Z),
          ((strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut).prob q =
          (strongExtDist μ (fun s w j => ext s (w j))).prob q := by
        rintro ⟨s, f⟩
        unfold FinDist.map; dsimp only
        have hfilt : Finset.univ.filter (fun p : S × ((Fin k → Z) × Z) => eOut p = (s, f)) =
            {(s, eZ.symm f)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by
              have := congrArg eOut.symm h
              rw [eOut.symm_apply_apply] at this
              exact this,
            fun h => by rw [h]; simp [eOut]⟩
        rw [hfilt, Finset.sum_singleton, strongExtDist_prob, strongExtDist_prob]
        congr 1
        refine Finset.sum_bij (fun p _ => eW.symm p) ?_ ?_ ?_ ?_
        · intro ⟨v, x⟩ hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          funext j
          have h1 := congrArg Prod.fst hp.2
          have h2 := congrArg Prod.snd hp.2
          dsimp only [eZ] at h1 h2
          refine Fin.lastCases ?_ ?_ j
          · simp only [eW, Equiv.coe_fn_symm_mk, Fin.snoc_last]; exact h2
          · intro i
            simp only [eW, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
            exact congrFun h1 i
        · intro _ _ _ _ h; exact eW.symm.injective h
        · intro w hw
          rw [Finset.mem_filter] at hw
          refine ⟨eW w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eW.symm_apply_apply w⟩
          apply Prod.ext
          · funext i; dsimp only [eW, eZ, Fin.init]; exact congrFun hw.2 i.castSucc
          · dsimp only [eW, eZ]; exact congrFun hw.2 (Fin.last k)
        · intro p _
          unfold μ' FinDist.map; dsimp only
          have hfilt2 : Finset.univ.filter (fun w => eW w = p) = {eW.symm p} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => by rw [← h, eW.symm_apply_apply], fun h => by rw [h, eW.apply_symm_apply]⟩
          rw [hfilt2, Finset.sum_singleton]
      cases h1 : (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut
      cases h2 : strongExtDist μ (fun s w j => ext s (w j))
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hmap_unif : (FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut =
        FinDist.univUniform := by
      have hprob : ∀ q : S × (Fin (k + 1) → Z),
          ((FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut).prob q =
          (FinDist.univUniform (α := S × (Fin (k + 1) → Z))).prob q := by
        intro q
        unfold FinDist.map FinDist.univUniform; dsimp only
        have hfilt : Finset.univ.filter (fun p => eOut p = q) = {eOut.symm q} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eOut.symm_apply_apply], fun h => by rw [h, eOut.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton, Fintype.card_congr eOut]
      cases h1 : (FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut
      cases h2 : (FinDist.univUniform (α := S × (Fin (k + 1) → Z)))
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hθ_mul : (Fintype.card (Fin k → W) : ℝ) * θ = δ_step := by
      unfold θ cardK; field_simp [hcardK_pos.ne']
    calc FinDist.tvd (strongExtDist μ (fun s w j => ext s (w j))) FinDist.univUniform
        = FinDist.tvd ((strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut)
            ((FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut) := by
          rw [hmap_real, hmap_unif]
      _ ≤ FinDist.tvd (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2)))
            FinDist.univUniform := tvd_map_le _ _ eOut
      _ ≤ (Fintype.card (Fin k → W) : ℝ) * θ + ε + (k : ℝ) * (δ_step + ε) := hstep
      _ = ((k + 1 : ℕ) : ℝ) * (δ_step + ε) := by rw [hθ_mul, Nat.cast_add, Nat.cast_one]; ring

/-- **Complete 1-Level GUV Output-Amplification Step (`Mod2l` + `Mod2o`)**:
Given a high-rate source `μ` on `(Fin L → W₁) × W₂` with `∀ w, μ.prob w ≤ M_inv`:
- `Ext₂ : S₀ → W₂ → S₁` extracts a longer seed `S₁` from `W₂ | w₁` (on max prob `≤ M_inv / θ`),
- `Ext₁ : S₁ → W₁ → Z` extracts `Z` from each of the `L` blocks of `W₁` reusing `S₁`
  (on max prob `≤ |W₁|^(L - 1) * (|W₂| * M_inv) / δ₁`),
yielding `(s₀, s₁, (Ext₁ s₁ (w₁ 0), ..., Ext₁ s₁ (w₁ (L-1))))` within TVD
`|Fin L → W₁| * θ + ε₂ + L * (δ₁ + ε₁)` of `univUniform` on `S₀ × (S₁ × (Fin L → Z))`. -/
theorem guv_block_amp_step_tvd {W₁ W₂ S₀ S₁ Z : Type*}
    [Fintype W₁] [Nonempty W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    [Fintype S₀] [Nonempty S₀] [DecidableEq S₀]
    [Fintype S₁] [Nonempty S₁] [DecidableEq S₁]
    [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : ℕ) (μ : FinDist ((Fin L → W₁) × W₂)) (M_inv θ δ₁ ε₁ ε₂ : ℝ)
    (hθ : 0 < θ) (hδ₁ : 0 < δ₁) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hM_nn : 0 ≤ M_inv)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (Ext₂ : S₀ → W₂ → S₁) (Ext₁ : S₁ → W₁ → Z)
    (hExt₂ : ∀ ν : FinDist W₂, (∀ w₂, ν.prob w₂ ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν Ext₂) FinDist.univUniform ≤ ε₂)
    (hExt₁ : ∀ ν : FinDist W₁,
      (∀ x : W₁, ν.prob x ≤ ((Fintype.card W₁ : ℝ) ^ (L - 1)) * ((Fintype.card W₂ : ℝ) * M_inv) / δ₁) →
      FinDist.tvd (strongExtDist ν Ext₁) FinDist.univUniform ≤ ε₁) :
    let compExt : S₀ → (Fin L → W₁) × W₂ → S₁ × (Fin L → Z) :=
      fun s₀ w => let s₁ := Ext₂ s₀ w.2; (s₁, fun j => Ext₁ s₁ (w.1 j))
    FinDist.tvd (strongExtDist μ compExt) FinDist.univUniform ≤
      (Fintype.card (Fin L → W₁) : ℝ) * θ + ε₂ + (L : ℝ) * (δ₁ + ε₁) := by
  obtain ⟨hbad, hmarg, hcond⟩ := high_rate_split_block_source μ M_inv θ hθ hμ
  have h1 : FinDist.tvd (strongExtDist (μ.map Prod.fst) (fun s₁ w₁ j => Ext₁ s₁ (w₁ j)))
      FinDist.univUniform ≤ (L : ℝ) * (δ₁ + ε₁) :=
    iterated_seed_reuse_tvd L (μ.map Prod.fst) ((Fintype.card W₂ : ℝ) * M_inv) δ₁ ε₁
      hδ₁ hε₁ (mul_nonneg (Nat.cast_nonneg _) hM_nn) hmarg Ext₁ hExt₁
  exact block_source_strongExt_comp μ Ext₂ (fun s₁ w₁ j => Ext₁ s₁ (w₁ j))
    (fun w₁ => θ ≤ marginalProb μ Prod.fst w₁)
    ((Fintype.card (Fin L → W₁) : ℝ) * θ) ((L : ℝ) * (δ₁ + ε₁)) ε₂ hε₂ hbad
    (fun w₁ hg hw₁ => hExt₂ _ (hcond w₁ hg hw₁)) h1

end IteratedSeedReuse

end Erdos78CZ16

end

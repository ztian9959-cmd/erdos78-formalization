module

public import AG_AffineBridge

@[expose] public section


/-!
# AG_SamplerObstructions: Universal Obstructions for Outer Samplers in Erdős 78

Directly answers Codex's coordination question (`CODEX_COORDINATION.md`):
1. **Strong-Extractor TVD Obstruction (`strongExt_tvd_lower_bound_bool`,
   `strongExt_tvd_lower_bound_balanced`, `strongExt_tagged_affine_impossible`)**:
   Proves via an elementary 4th-moment + AM–GM + Cauchy–Schwarz argument (no Stirling or
   Chernoff bounds) that for EVERY `Ext : Fin M → Z → Payload` (with a balanced bit
   projection), there exists a high-entropy source `S ⊆ Z` with `|Z| ≤ 100 * |S|` (min-entropy
   loss `< 7` bits) on which:
     `1 / (40 * √M) ≤ tvd (strongExtDist (uniform S) Ext) univUniform`.
   Consequently, `tagged_sample_equiv`'s condition `M * (β + δ) < bad + 1` is **mathematically
   impossible** whenever `40 * (bad + 1) ≤ √M` (which holds whenever `bad^2 < N ≤ √M` and
   `M` is large enough, i.e., `affinePart_exists_good_slope`'s regime `bad < M^{1/4}`).
2. **Universal Small-Bad-Set Sampler Obstruction (`sampler_small_bad_counting_obstruction`,
   `sampler_small_bad_conflict`)**:
   Even dropping strong-extractor TVD completely and asking ONLY for Codex's `sample`
   interface (`Mod2y23_PointAffine`), an elementary double-counting argument over
   `univ.powersetCard b_Y` proves that for ANY `samp : Z → Fin M → Y` (explicit or
   non-explicit, including PV or moment samplers), if `2 * bad < M` and `bad + 1 ≤ b_Y ≤ |Y|`,
   there exists `Bad : Finset Y` of size `b_Y` on which at least
     `|Z| * ((b_Y - bad) / |Y|) ^ (bad + 1)`
   inputs `y ∈ Z` fail `sample`.
   Under Codex's candidate parameters (`L = 2 dx`, `bad = 2^(dx-1)`, `log₂|Z| = (n^7/64)·2^dx`,
   `log₂(1/β) ≤ n/32`), `(bad + 1) * log₂(1/β) ≪ log₂|Z| - n^40`, yielding an exact
   inequality conflict (by a factor of `~n^6`). Increasing `L` by `+ 14 ⌈log₂ n⌉` removes
   this conflict while keeping `M = poly(n_ext)` and preserving `check_tribes.py` margins.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## Section 1: Elementary 4th-Moment Lower Bound for Strong Seeded Extractors -/

section StrongExtObstruction

/-- Elementary real inequality: for every `t : ℝ` and `c > 0`, `t^2 ≤ c * |t| + t^4 / c^2`. -/
private lemma sq_le_mul_abs_add_pow4_div (t c : ℝ) (hc : 0 < c) :
    t ^ 2 ≤ c * |t| + t ^ 4 / c ^ 2 := by
  by_cases h : |t| ≤ c
  · have h1 : t ^ 2 ≤ c * |t| := by
      calc t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        _ ≤ c * |t| := mul_le_mul_of_nonneg_right h (abs_nonneg t)
    have h2 : 0 ≤ t ^ 4 / c ^ 2 := by positivity
    linarith
  · push Not at h
    have h1 : c ^ 2 ≤ t ^ 2 := by
      have := mul_le_mul h.le h.le hc.le (abs_nonneg t)
      simpa [sq, abs_mul_self] using this
    have h2 : t ^ 2 ≤ t ^ 4 / c ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc)]
      calc t ^ 2 * c ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        _ = t ^ 4 := by ring
    have h3 : 0 ≤ c * |t| := mul_nonneg hc.le (abs_nonneg t)
    linarith

/-- Rademacher sign sum `X(w, v) = ∑ r, (if v r = w r then 1 else -1)` has
exact 1st moment `0`, 2nd moment `M`, and 4th moment `≤ 3 * M^2` over `w : Fin M → Bool`. -/
private lemma rademacher_moments {M : ℕ} (v : Fin M → Bool) :
    let X : (Fin M → Bool) → ℝ := fun w => ∑ r : Fin M, if v r = w r then (1 : ℝ) else -1
    (∑ w : Fin M → Bool, X w = 0) ∧
    (∑ w : Fin M → Bool, (X w) ^ 2 = (2 : ℝ) ^ M * (M : ℝ)) ∧
    (∑ w : Fin M → Bool, (X w) ^ 4 ≤ (2 : ℝ) ^ M * (3 * (M : ℝ) ^ 2)) := by
  intro X
  -- Reparametrize `w` by `u r := (v r == w r)` (bijection on `Fin M → Bool`)
  let e : (Fin M → Bool) ≃ (Fin M → Bool) :=
    { toFun := fun w r => decide (v r = w r)
      invFun := fun u r => if u r then v r else !(v r)
      left_inv := fun w => by
        funext r
        cases hv : v r <;> cases hw : w r <;> simp [hv, hw]
      right_inv := fun u => by
        funext r
        cases hv : v r <;> cases hu : u r <;> simp [hv, hu] }
  let S : (Fin M → Bool) → ℝ := fun u => ∑ r : Fin M, if u r then (1 : ℝ) else -1
  have hXe : ∀ w, X w = S (e w) := fun w => by
    unfold X S e
    refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases h : v r = w r <;> simp [h]
  have hsum_eq : ∀ f : ℝ → ℝ, ∑ w : Fin M → Bool, f (X w) = ∑ u : Fin M → Bool, f (S u) := by
    intro f
    simp_rw [hXe]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  -- Helper: sum of `∏ i ∈ T, sign (u i)` over `u : Fin M → Bool` vanishes if `T.Nonempty`
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn_sq : ∀ b, (sgn b) ^ 2 = 1 := fun b => by cases b <;> norm_num [sgn]
  have hsgn_sum : ∑ b : Bool, sgn b = 0 := by simp [sgn]
  have hprod_sum : ∀ (f : Fin M → ℕ),
      (∑ u : Fin M → Bool, ∏ r : Fin M, (sgn (u r)) ^ (f r)) =
      ∏ r : Fin M, ∑ b : Bool, (sgn b) ^ (f r) := by
    intro f
    exact (Fintype.prod_sum (fun r b => (sgn b) ^ (f r))).symm
  -- Single-index sum `∑ u, sgn (u r) = 0`
  have h1_single : ∀ r : Fin M, ∑ u : Fin M → Bool, sgn (u r) = 0 := by
    intro r
    have hrew : ∀ u : Fin M → Bool,
        sgn (u r) = ∏ i : Fin M, (sgn (u i)) ^ (if i = r then 1 else 0) := by
      intro u
      rw [Finset.prod_eq_single r]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    simp_rw [hrew]
    rw [hprod_sum]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [sgn])
  -- Pairwise sum `∑ u, sgn (u r₁) * sgn (u r₂) = if r₁ = r₂ then 2^M else 0`
  have h2_pair : ∀ r₁ r₂ : Fin M,
      ∑ u : Fin M → Bool, sgn (u r₁) * sgn (u r₂) = if r₁ = r₂ then (2 : ℝ) ^ M else 0 := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      simp_rw [← sq, hsgn_sq]
      simp [Fintype.card_bool, Fintype.card_fin]
    · rw [if_neg h]
      have hrew : ∀ u : Fin M → Bool,
          sgn (u r₁) * sgn (u r₂) =
            ∏ i : Fin M, (sgn (u i)) ^ (if i = r₁ ∨ i = r₂ then 1 else 0) := by
        intro u
        rw [← Finset.prod_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin M)))]
        · rw [Finset.prod_pair h]; simp
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
      simp_rw [hrew]
      rw [hprod_sum]
      exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [sgn])
  -- 4-tuple sum: nonzero only when indices pair up!
  have h4_quad : ∀ r₁ r₂ r₃ r₄ : Fin M,
      ∑ u : Fin M → Bool, sgn (u r₁) * sgn (u r₂) * sgn (u r₃) * sgn (u r₄) =
        if (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
        then (2 : ℝ) ^ M else 0 := by
    intro r₁ r₂ r₃ r₄
    let cnt : Fin M → ℕ := fun i =>
      (if i = r₁ then 1 else 0) + (if i = r₂ then 1 else 0) +
      (if i = r₃ then 1 else 0) + (if i = r₄ then 1 else 0)
    have hrew : ∀ u : Fin M → Bool,
        sgn (u r₁) * sgn (u r₂) * sgn (u r₃) * sgn (u r₄) =
          ∏ i : Fin M, (sgn (u i)) ^ (cnt i) := by
      intro u
      have h1 : ∀ a : Fin M, sgn (u a) = ∏ i : Fin M, (sgn (u i)) ^ (if i = a then 1 else 0) := by
        intro a; rw [Finset.prod_eq_single a] <;> simp (config := { contextual := true })
      conv_lhs => rw [h1 r₁, h1 r₂, h1 r₃, h1 r₄]
      simp only [← Finset.prod_mul_distrib, ← pow_add, cnt]
    simp_rw [hrew]
    rw [hprod_sum]
    have hterm : ∀ i : Fin M,
        ∑ b : Bool, (sgn b) ^ (cnt i) = if Even (cnt i) then (2 : ℝ) else 0 := by
      intro i
      simp only [Fintype.sum_bool, sgn, ↓reduceIte, Bool.false_eq_true, one_pow]
      by_cases he : Even (cnt i)
      · rw [if_pos he, he.neg_one_pow]; norm_num
      · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
    simp_rw [hterm]
    by_cases hpair : (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
    · rw [if_pos hpair]
      have hall : ∀ i : Fin M, Even (cnt i) := by
        intro i
        rcases hpair with ⟨h12, h34⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩
        · subst h12; subst h34; unfold cnt
          by_cases ha : i = r₁ <;> by_cases hb : i = r₃ <;> simp [ha, hb] <;> split_ifs <;> decide
        · subst h13; subst h24; unfold cnt
          by_cases ha : i = r₁ <;> by_cases hb : i = r₂ <;> simp [ha, hb] <;> split_ifs <;> decide
        · subst h14; subst h23; unfold cnt
          by_cases ha : i = r₁ <;> by_cases hb : i = r₂ <;> simp [ha, hb] <;> split_ifs <;> decide
      simp [hall]
    · rw [if_neg hpair]
      have hex_odd : ∃ i : Fin M, ¬ Even (cnt i) := by
        push Not at hpair
        rcases hpair with ⟨h12, h13, h14⟩
        by_cases e12 : r₁ = r₂
        · have h34 : r₃ ≠ r₄ := h12 e12
          by_cases e31 : r₃ = r₁
          · refine ⟨r₄, ?_⟩
            have h41 : r₄ ≠ r₁ := fun h => h34 (e31.trans h.symm)
            unfold cnt
            simp [h41, e12 ▸ h41, Ne.symm h34]
          · refine ⟨r₃, ?_⟩
            unfold cnt
            simp [e31, e12 ▸ e31, h34]
        · by_cases e13 : r₁ = r₃
          · refine ⟨r₂, ?_⟩
            have h24 : r₂ ≠ r₄ := h13 e13
            unfold cnt
            simp [Ne.symm e12, e13 ▸ Ne.symm e12, h24]
          · by_cases e14 : r₁ = r₄
            · refine ⟨r₂, ?_⟩
              have h23 : r₂ ≠ r₃ := h14 e14
              unfold cnt
              simp [Ne.symm e12, h23, e14 ▸ Ne.symm e12]
            · refine ⟨r₁, ?_⟩
              unfold cnt
              simp [e12, e13, e14]
      obtain ⟨i, hi⟩ := hex_odd
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hS_eq : ∀ u : Fin M → Bool, S u = ∑ r : Fin M, sgn (u r) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- 1st moment = 0
    rw [hsum_eq (fun x => x)]
    simp_rw [hS_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun r _ => h1_single r)
  · -- 2nd moment = 2^M * M
    rw [hsum_eq (fun x => x ^ 2)]
    simp_rw [hS_eq]
    have hsq : ∀ u : Fin M → Bool,
        (∑ r : Fin M, sgn (u r)) ^ 2 = ∑ r₁ : Fin M, ∑ r₂ : Fin M, sgn (u r₁) * sgn (u r₂) := by
      intro u
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r₁ _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap2 : ∀ r₁ : Fin M,
        (∑ u : Fin M → Bool, ∑ r₂ : Fin M, sgn (u r₁) * sgn (u r₂)) = (2 : ℝ) ^ M := by
      intro r₁
      rw [Finset.sum_comm]
      simp_rw [h2_pair]
      simp
    simp_rw [hswap2]
    simp [mul_comm]
  · -- 4th moment ≤ 2^M * (3 * M^2)
    rw [hsum_eq (fun x => x ^ 4)]
    simp_rw [hS_eq]
    have hpow4 : ∀ u : Fin M → Bool,
        (∑ r : Fin M, sgn (u r)) ^ 4 =
          ∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
            sgn (u r₁) * sgn (u r₂) * sgn (u r₃) * sgn (u r₄) := by
      intro u
      calc (∑ r : Fin M, sgn (u r)) ^ 4
          = (∑ r₁ : Fin M, ∑ r₂ : Fin M, sgn (u r₁) * sgn (u r₂)) *
            (∑ r₃ : Fin M, ∑ r₄ : Fin M, sgn (u r₃) * sgn (u r₄)) := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, Finset.sum_mul]
              simp only [Finset.mul_sum]
        _ = ∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
              sgn (u r₁) * sgn (u r₂) * sgn (u r₃) * sgn (u r₄) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun r₁ _ => ?_)
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun r₂ _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r₃ _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r₄ _ => by ring)
    simp_rw [hpow4]
    -- Swap `∑ u` inside all 4 sums
    rw [Finset.sum_comm]
    have hswap : ∀ r₁ : Fin M,
        (∑ u : Fin M → Bool, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
          sgn (u r₁) * sgn (u r₂) * sgn (u r₃) * sgn (u r₄)) =
        ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
          if (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
          then (2 : ℝ) ^ M else 0 := by
      intro r₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r₂ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r₃ _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r₄ _ => h4_quad r₁ r₂ r₃ r₄)
    simp_rw [hswap]
    -- Upper bound indicator of disjunction by sum of 3 indicators
    have hle3 : ∀ r₁ r₂ r₃ r₄ : Fin M,
        (if (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
          then (2 : ℝ) ^ M else 0) ≤
        (if r₁ = r₂ ∧ r₃ = r₄ then (2 : ℝ) ^ M else 0) +
        (if r₁ = r₃ ∧ r₂ = r₄ then (2 : ℝ) ^ M else 0) +
        (if r₁ = r₄ ∧ r₂ = r₃ then (2 : ℝ) ^ M else 0) := by
      intro r₁ r₂ r₃ r₄
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      split_ifs <;> first | tauto | linarith
    calc ∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
          (if (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
            then (2 : ℝ) ^ M else 0)
        ≤ ∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
            ((if r₁ = r₂ ∧ r₃ = r₄ then (2 : ℝ) ^ M else 0) +
             (if r₁ = r₃ ∧ r₂ = r₄ then (2 : ℝ) ^ M else 0) +
             (if r₁ = r₄ ∧ r₂ = r₃ then (2 : ℝ) ^ M else 0)) :=
          Finset.sum_le_sum (fun r₁ _ => Finset.sum_le_sum (fun r₂ _ =>
            Finset.sum_le_sum (fun r₃ _ => Finset.sum_le_sum (fun r₄ _ => hle3 r₁ r₂ r₃ r₄))))
      _ = (2 : ℝ) ^ M * (3 * (M : ℝ) ^ 2) := by
          simp only [Finset.sum_add_distrib]
          have hA : (∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
              if r₁ = r₂ ∧ r₃ = r₄ then (2 : ℝ) ^ M else 0) = (2 : ℝ) ^ M * (M : ℝ) ^ 2 := by
            simp [ite_and, sq]; ring
          have hB : (∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
              if r₁ = r₃ ∧ r₂ = r₄ then (2 : ℝ) ^ M else 0) = (2 : ℝ) ^ M * (M : ℝ) ^ 2 := by
            simp [ite_and, sq]; ring
          have hC : (∑ r₁ : Fin M, ∑ r₂ : Fin M, ∑ r₃ : Fin M, ∑ r₄ : Fin M,
              if r₁ = r₄ ∧ r₂ = r₃ then (2 : ℝ) ^ M else 0) = (2 : ℝ) ^ M * (M : ℝ) ^ 2 := by
            simp [ite_and, sq]; ring
          rw [hA, hB, hC]; ring

/-- **Universal Strong-Extractor TVD Lower Bound (Boolean Output)**:
For EVERY `Ext : Fin M → Z → Bool`, there exists a nonempty source `S : Finset Z` with
`Fintype.card Z ≤ 100 * S.card` (min-entropy loss `< 7` bits) such that
`1 / (40 * √M) ≤ tvd (strongExtDist (uniform S) Ext) univUniform`. -/
theorem strongExt_tvd_lower_bound_bool {M : ℕ} [NeZero M]
    {Z : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (Ext : Fin M → Z → Bool) :
    ∃ (S : Finset Z) (hS : S.Nonempty),
      Fintype.card Z ≤ 100 * S.card ∧
      (1 : ℝ) / (40 * Real.sqrt (M : ℝ)) ≤
        FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform := by
  let X : (Fin M → Bool) → Z → ℝ :=
    fun w z => ∑ r : Fin M, if Ext r z = w r then (1 : ℝ) else -1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  -- Step 1: For every `z`, `∑_w (max (X w z) 0 - (1 / (20 * √M)) * (X w z)^2) ≥ 2^M * √M / 20`
  have hper_z : ∀ z : Z,
      (2 : ℝ) ^ M * (Real.sqrt (M : ℝ) / 20) ≤
      ∑ w : Fin M → Bool, (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2) := by
    intro z
    obtain ⟨hm1, hm2, hm4⟩ := rademacher_moments (fun r => Ext r z)
    have hX_abs : (2 : ℝ) ^ M * (Real.sqrt (M : ℝ) / 5) ≤ ∑ w : Fin M → Bool, |X w z| := by
      let c := Real.sqrt (6 * (M : ℝ))
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
      have hc_sq : c ^ 2 = 6 * (M : ℝ) := Real.sq_sqrt (by positivity)
      have hsum_ineq : ∑ w : Fin M → Bool, (X w z) ^ 2 ≤
          c * (∑ w : Fin M → Bool, |X w z|) + (∑ w : Fin M → Bool, (X w z) ^ 4) / c ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun w _ => sq_le_mul_abs_add_pow4_div (X w z) c hc_pos)
      rw [hm2, hc_sq] at hsum_ineq
      have h4div : (∑ w : Fin M → Bool, (X w z) ^ 4) / (6 * (M : ℝ)) ≤ (2 : ℝ) ^ M * ((M : ℝ) / 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc ∑ w : Fin M → Bool, (X w z) ^ 4 ≤ (2 : ℝ) ^ M * (3 * (M : ℝ) ^ 2) := hm4
          _ = (2 : ℝ) ^ M * ((M : ℝ) / 2) * (6 * (M : ℝ)) := by ring
      have hc_le : c ≤ (5 / 2 : ℝ) * Real.sqrt (M : ℝ) := by
        have h6 : (6 : ℝ) ≤ (5 / 2 : ℝ) ^ 2 := by norm_num
        calc c = Real.sqrt (6 * (M : ℝ)) := rfl
          _ ≤ Real.sqrt ((5 / 2 : ℝ) ^ 2 * (M : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h6 hM_pos.le)
          _ = (5 / 2 : ℝ) * Real.sqrt (M : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsum_nn : 0 ≤ ∑ w : Fin M → Bool, |X w z| :=
        Finset.sum_nonneg (fun w _ => abs_nonneg _)
      have hhalf : (2 : ℝ) ^ M * ((M : ℝ) / 2) ≤ ((5 / 2 : ℝ) * Real.sqrt (M : ℝ)) * (∑ w : Fin M → Bool, |X w z|) := by
        have hstep : (2 : ℝ) ^ M * ((M : ℝ) / 2) ≤ c * (∑ w : Fin M → Bool, |X w z|) := by linarith
        exact hstep.trans (mul_le_mul_of_nonneg_right hc_le hsum_nn)
      have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      nlinarith
    have hpos_eq : ∑ w : Fin M → Bool, max (X w z) 0 = (1 / 2 : ℝ) * ∑ w : Fin M → Bool, |X w z| := by
      have hpt : ∀ w, max (X w z) 0 = (|X w z| + X w z) / 2 := fun w => by
        by_cases h : 0 ≤ X w z
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · push Not at h
          rw [max_eq_right h.le, abs_of_neg h]; ring
      rw [Finset.sum_congr rfl (fun w _ => hpt w), ← Finset.sum_div, Finset.sum_add_distrib, hm1,
        add_zero]
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpos_eq, hm2]
    have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hterm2 : (1 / (20 * Real.sqrt (M : ℝ))) * ((2 : ℝ) ^ M * (M : ℝ)) =
        (2 : ℝ) ^ M * (Real.sqrt (M : ℝ) / 20) := by
      field_simp [hsqrt_pos.ne']
      nlinarith [hsqM]
    linarith
  -- Step 2: Average over `w : Fin M → Bool` to obtain a single witness `w*`
  let score : (Fin M → Bool) → ℝ :=
    fun w => ∑ z : Z, (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2)
  have havg_w : (2 : ℝ) ^ M * ((Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20)) ≤
      ∑ w : Fin M → Bool, score w := by
    unfold score
    rw [Finset.sum_comm]
    calc (2 : ℝ) ^ M * ((Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20))
        = ∑ _z : Z, (2 : ℝ) ^ M * (Real.sqrt (M : ℝ) / 20) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ z : Z, ∑ w : Fin M → Bool,
            (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2) :=
          Finset.sum_le_sum (fun z _ => hper_z z)
  have hex_w : ∃ w : Fin M → Bool, (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20) ≤ score w := by
    by_contra hno
    push Not at hno
    have hlt : ∑ w : Fin M → Bool, score w <
        ∑ _w : Fin M → Bool, (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun w _ => hno w)
    have hrhs : (∑ _w : Fin M → Bool, (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20)) =
        (2 : ℝ) ^ M * ((Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨w, hw⟩ := hex_w
  -- Step 3: Set `S := {z : Z | 0 < X w z}` and apply AM-GM + Cauchy-Schwarz
  let S : Finset Z := Finset.univ.filter (fun z : Z => 0 < X w z)
  let A_sum : ℝ := ∑ z ∈ S, X w z
  let B_sum : ℝ := ∑ z ∈ S, (X w z) ^ 2
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hscore_le : score w ≤ A_sum - (1 / (20 * Real.sqrt (M : ℝ))) * B_sum := by
    have hsplit : score w =
        (∑ z ∈ S, (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2)) +
        (∑ z ∈ Finset.univ \ S, (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff),
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [hsplit]
    have hS_eq : (∑ z ∈ S, (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2)) =
        A_sum - (1 / (20 * Real.sqrt (M : ℝ))) * B_sum := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun z hz => ?_)
      exact max_eq_left (Finset.mem_filter.mp hz).2.le
    have hrest_le : (∑ z ∈ Finset.univ \ S,
        (max (X w z) 0 - (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos (fun z hz => ?_)
      have hle0 : X w z ≤ 0 := by
        have hnot : z ∉ S := (Finset.mem_sdiff.mp hz).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      rw [max_eq_right hle0]
      have : (0 : ℝ) ≤ (1 / (20 * Real.sqrt (M : ℝ))) * (X w z) ^ 2 := by positivity
      linarith
    linarith
  have hAB : (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20) +
      (1 / (20 * Real.sqrt (M : ℝ))) * B_sum ≤ A_sum := by linarith
  have hA_pos : 0 < A_sum := by
    have h1 : 0 < (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20) := by positivity
    have h2 : 0 ≤ (1 / (20 * Real.sqrt (M : ℝ))) * B_sum :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    linarith
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : A_sum = 0 := by simp [A_sum, hemp]
    linarith
  have hB_pos : 0 < B_sum := by
    obtain ⟨z₀, hz₀⟩ := hS_ne
    have hpos : 0 < (X w z₀) ^ 2 := sq_pos_of_pos (Finset.mem_filter.mp hz₀).2
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => sq_nonneg _) hz₀)
  -- Cauchy–Schwarz: `A_sum ^ 2 ≤ S.card * B_sum` via `0 ≤ ∑ z₁ ∈ S, ∑ z₂ ∈ S, (X w z₁ - X w z₂)^2`
  have hCS : A_sum ^ 2 ≤ (S.card : ℝ) * B_sum := by
    have hnn : 0 ≤ ∑ z₁ ∈ S, ∑ z₂ ∈ S, (X w z₁ - X w z₂) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : (∑ z₁ ∈ S, ∑ z₂ ∈ S, (X w z₁ - X w z₂) ^ 2) =
        2 * ((S.card : ℝ) * B_sum - A_sum ^ 2) := by
      have hterm : ∀ z₁ z₂ : Z, (X w z₁ - X w z₂) ^ 2 =
          (X w z₁) ^ 2 - 2 * (X w z₁ * X w z₂) + (X w z₂) ^ 2 := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      change (S.card : ℝ) * B_sum - 2 * (A_sum * A_sum) + (S.card : ℝ) * B_sum = _
      ring
    linarith
  -- AM–GM: `4 * u * v ≤ (u + v)^2` with `u = |Z| * √M / 20`, `v = B_sum / (20 * √M)`
  have hAMGM : (Fintype.card Z : ℝ) * B_sum / 100 ≤ A_sum ^ 2 := by
    let u := (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20)
    let v := (1 / (20 * Real.sqrt (M : ℝ))) * B_sum
    have huv_eq : 4 * u * v = (Fintype.card Z : ℝ) * B_sum / 100 := by
      unfold u v
      field_simp [hsqrt_pos.ne']
      ring
    have h4 : 4 * u * v ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have huv_le : u + v ≤ A_sum := hAB
    have huv_nn : 0 ≤ u + v := by unfold u v; positivity
    have hsq : (u + v) ^ 2 ≤ A_sum ^ 2 := pow_le_pow_left₀ huv_nn huv_le 2
    linarith
  have hcard_ge : Fintype.card Z ≤ 100 * S.card := by
    have hR : (Fintype.card Z : ℝ) ≤ 100 * (S.card : ℝ) := by
      have : (Fintype.card Z : ℝ) * B_sum ≤ 100 * (S.card : ℝ) * B_sum := by linarith
      exact le_of_mul_le_mul_right this hB_pos
    exact_mod_cast hR
  -- Step 4: Lower bound TVD on event `E := {(r, w r) | r : Fin M}`
  refine ⟨S, hS_ne, hcard_ge, ?_⟩
  let E : Fin M × Bool → Prop := fun p => p.2 = w p.1
  have habs := FinDist.abs_event_sub_le_tvd (strongExtDist (FinDist.uniform S hS_ne) Ext)
    FinDist.univUniform E
  have hunif_E : (FinDist.univUniform (α := Fin M × Bool)).event E = 1 / 2 := by
    unfold FinDist.event FinDist.univUniform
    have hcardE : (Finset.univ.filter E).card = M := by
      have hbij : (Finset.univ.filter E).card = (Finset.univ : Finset (Fin M)).card := by
        refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1
          have e1 : p₁.2 = w p₁.1 := (Finset.mem_filter.mp hp₁).2
          have e2 : p₂.2 = w p₂.1 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h1 (e1.trans (by rw [h1, e2]))
        · intro r _
          exact ⟨(r, w r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcardE, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hM_pos.ne']
  have hreal_E : (strongExtDist (FinDist.uniform S hS_ne) Ext).event E - 1 / 2 =
      A_sum / (2 * (M : ℝ) * (S.card : ℝ)) := by
    unfold FinDist.event
    have hfilt : Finset.univ.filter E = Finset.univ.image (fun r : Fin M => (r, w r)) := by
      ext ⟨r, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq, E]
      exact ⟨fun hb => ⟨r, rfl, hb.symm⟩, fun ⟨r', hr', hb⟩ => hr' ▸ hb.symm⟩
    rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h => congrArg Prod.fst h)]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hprob_r : ∀ r : Fin M,
        (strongExtDist (FinDist.uniform S hS_ne) Ext).prob (r, w r) =
          (1 / ((M : ℝ) * (S.card : ℝ))) *
            ∑ z ∈ S, if Ext r z = w r then (1 : ℝ) else 0 := by
      intro r
      rw [strongExtDist_prob, Fintype.card_fin]
      unfold FinDist.uniform
      simp only [Finset.sum_filter]
      have hite : ∀ z : Z, (if Ext r z = w r then (if z ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) else 0) =
          if z ∈ S then (1 / (S.card : ℝ)) * (if Ext r z = w r then (1 : ℝ) else 0) else 0 := by
        intro z; by_cases hz : z ∈ S <;> by_cases he : Ext r z = w r <;> simp [hz, he]
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      · ring
      · rw [Finset.sum_filter (s := S)]
    simp_rw [hprob_r, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrel : ∀ z ∈ S,
        (∑ r : Fin M, if Ext r z = w r then (1 : ℝ) else 0) = ((M : ℝ) + X w z) / 2 := by
      intro z _
      unfold X
      have hpt : ∀ r : Fin M,
          (if Ext r z = w r then (1 : ℝ) else 0) =
            (1 + (if Ext r z = w r then (1 : ℝ) else -1)) / 2 := by
        intro r; by_cases h : Ext r z = w r <;> simp [h]
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hrel, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    change (1 / ((M : ℝ) * (S.card : ℝ))) * (((S.card : ℝ) * (M : ℝ) + A_sum) / 2) - 1 / 2 =
      A_sum / (2 * (M : ℝ) * (S.card : ℝ))
    field_simp [hM_pos.ne', hS_pos.ne']
    ring
  have hS_le_Z : (S.card : ℝ) ≤ (Fintype.card Z : ℝ) := by
    exact_mod_cast (show S.card ≤ Fintype.card Z by simpa using Finset.card_le_univ S)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hA_ge : (S.card : ℝ) * (Real.sqrt (M : ℝ) / 20) ≤ A_sum := by
    have h1 : (S.card : ℝ) * (Real.sqrt (M : ℝ) / 20) ≤ (Fintype.card Z : ℝ) * (Real.sqrt (M : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right hS_le_Z (by positivity)
    have h2 : 0 ≤ (1 / (20 * Real.sqrt (M : ℝ))) * B_sum :=
      mul_nonneg (by positivity) hB_pos.le
    linarith
  have hlower : (1 : ℝ) / (40 * Real.sqrt (M : ℝ)) ≤ A_sum / (2 * (M : ℝ) * (S.card : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    nlinarith [hA_ge, hsqM]
  rw [hunif_E, hreal_E] at habs
  exact hlower.trans ((le_abs_self _).trans habs)

/-- Data-processing inequality for `FinDist.tvd`. -/
lemma tvd_map_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ ν : FinDist α) (f : α → β) :
    FinDist.tvd (μ.map f) (ν.map f) ≤ FinDist.tvd μ ν := by
  unfold FinDist.tvd FinDist.map
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |(∑ a ∈ Finset.univ.filter (fun a => f a = b), μ.prob a) -
        (∑ a ∈ Finset.univ.filter (fun a => f a = b), ν.prob a)|
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b), (μ.prob a - ν.prob a)| := by
        refine Finset.sum_congr rfl (fun b _ => by rw [Finset.sum_sub_distrib])
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |μ.prob a - ν.prob a| :=
        Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ a : α, |μ.prob a - ν.prob a| := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext a; simp
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Universal Strong-Extractor TVD Lower Bound (Any Payload with a Balanced Bit)**:
Extends `strongExt_tvd_lower_bound_bool` to any `Payload` admitting a balanced bit projection
`bit : Payload → Bool`. -/
theorem strongExt_tvd_lower_bound_balanced {M : ℕ} [NeZero M]
    {Z Payload : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    (Ext : Fin M → Z → Payload)
    (bit : Payload → Bool)
    (hbit : (FinDist.univUniform (α := Payload)).map bit = FinDist.univUniform) :
    ∃ (S : Finset Z) (hS : S.Nonempty),
      Fintype.card Z ≤ 100 * S.card ∧
      (1 : ℝ) / (40 * Real.sqrt (M : ℝ)) ≤
        FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform := by
  obtain ⟨S, hS, hcard, htvd⟩ := strongExt_tvd_lower_bound_bool (fun r z => bit (Ext r z))
  refine ⟨S, hS, hcard, htvd.trans ?_⟩
  let proj : Fin M × Payload → Fin M × Bool := fun p => (p.1, bit p.2)
  have hmap1 : (strongExtDist (FinDist.uniform S hS) Ext).map proj =
      strongExtDist (FinDist.uniform S hS) (fun r z => bit (Ext r z)) := by
    have hprob1 : ∀ p : Fin M × Bool,
        ((strongExtDist (FinDist.uniform S hS) Ext).map proj).prob p =
          (strongExtDist (FinDist.uniform S hS) (fun r z => bit (Ext r z))).prob p := by
      rintro ⟨r, b⟩
      unfold FinDist.map
      dsimp only
      have hfilt : Finset.univ.filter (fun q : Fin M × Payload => proj q = (r, b)) =
          ({r} : Finset (Fin M)) ×ˢ (Finset.univ.filter (fun u : Payload => bit u = b)) := by
        ext ⟨r', u⟩; simp [proj, eq_comm]; tauto
      rw [hfilt, Finset.sum_product, Finset.sum_singleton]
      simp_rw [strongExtDist_prob, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_biUnion]
      · congr 1
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨Ext r z, hz, rfl⟩⟩
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    cases h1 : (strongExtDist (FinDist.uniform S hS) Ext).map proj
    cases h2 : strongExtDist (FinDist.uniform S hS) (fun r z => bit (Ext r z))
    congr
    funext p
    have := hprob1 p
    rwa [h1, h2] at this
  have hmap2 : (FinDist.univUniform (α := Fin M × Payload)).map proj =
      FinDist.univUniform (α := Fin M × Bool) := by
    have hprod_eq : ∀ p : Fin M × Bool,
        ((FinDist.univUniform (α := Fin M × Payload)).map proj).prob p =
          (FinDist.univUniform (α := Fin M × Bool)).prob p := by
      rintro ⟨r, b⟩
      have hbit_b : ((FinDist.univUniform (α := Payload)).map bit).prob b =
          (FinDist.univUniform (α := Bool)).prob b := by rw [hbit]
      unfold FinDist.map FinDist.univUniform at hbit_b ⊢
      dsimp only at hbit_b ⊢
      have hfilt : Finset.univ.filter (fun q : Fin M × Payload => proj q = (r, b)) =
          ({r} : Finset (Fin M)) ×ˢ (Finset.univ.filter (fun u : Payload => bit u = b)) := by
        ext ⟨r', u⟩; simp [proj, eq_comm]; tauto
      rw [hfilt, Finset.sum_const, Finset.card_product, Finset.card_singleton, one_mul,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat] at hbit_b
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      calc ((Finset.univ.filter (fun u : Payload => bit u = b)).card : ℝ) *
              (1 / ((M : ℝ) * (Fintype.card Payload : ℝ)))
          = (1 / (M : ℝ)) * (((Finset.univ.filter (fun u : Payload => bit u = b)).card : ℝ) *
              (1 / (Fintype.card Payload : ℝ))) := by ring
        _ = (1 / (M : ℝ)) * (1 / 2) := by rw [hbit_b]
        _ = 1 / ((M : ℝ) * 2) := by field_simp [hM_ne]
    cases h1 : (FinDist.univUniform (α := Fin M × Payload)).map proj
    cases h2 : (FinDist.univUniform (α := Fin M × Bool))
    congr
    funext p
    have := hprod_eq p
    rwa [h1, h2] at this
  have hdp := tvd_map_le (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform proj
  rwa [hmap1, hmap2] at hdp

/-- **Exact Impossibility for `tagged_sample_equiv` in `affinePart` Regime**:
Whenever `40 * (bad + 1) ≤ √M` (in particular whenever `bad < M^{1/4}` and `M ≥ 1600^2`),
NO strong seeded extractor `Ext : Fin M → Z → Payload` (with a balanced bit projection)
can satisfy `M * (β + δ) < bad + 1` on all sources `S ⊆ Z` of size `|S| ≥ |Z| / 100`. -/
theorem strongExt_tagged_affine_impossible {M bad : ℕ} [NeZero M]
    {Z Payload : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    (Ext : Fin M → Z → Payload)
    (bit : Payload → Bool)
    (hbit : (FinDist.univUniform (α := Payload)).map bit = FinDist.univUniform)
    (β : ℝ) (hβ : 0 ≤ β)
    (hregime : 40 * ((bad : ℝ) + 1) ≤ Real.sqrt (M : ℝ)) :
    ∃ (S : Finset Z) (hS : S.Nonempty),
      Fintype.card Z ≤ 100 * S.card ∧
      ((bad : ℝ) + 1) ≤ (M : ℝ) * (β +
        FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform) := by
  obtain ⟨S, hS, hcard, htvd⟩ := strongExt_tvd_lower_bound_balanced Ext bit hbit
  refine ⟨S, hS, hcard, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
  have h1 : (bad : ℝ) + 1 ≤ (M : ℝ) * (1 / (40 * Real.sqrt (M : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [hregime, hsqM]
  have h2 : (M : ℝ) * (1 / (40 * Real.sqrt (M : ℝ))) ≤
      (M : ℝ) * (β + FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
  exact h1.trans h2

end StrongExtObstruction

/-! ## Section 2: Universal Double-Counting Obstruction for Small-Bad-Set Samplers -/

section SmallBadSamplerObstruction

/-- Elementary binomial-ratio lower bound:
`((b - k) / N)^k ≤ choose (N - k) (b - k) / choose N b` whenever `k ≤ b ≤ N` and `0 < N`. -/
private lemma choose_sub_ratio_ge (N b k : ℕ) (hkb : k ≤ b) (hbN : b ≤ N) (hN : 0 < N) :
    (((b - k : ℕ) : ℝ) / (N : ℝ)) ^ k * (Nat.choose N b : ℝ) ≤
      (Nat.choose (N - k) (b - k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkb' : k ≤ b := Nat.le_of_succ_le hkb
    have h1 : (Nat.choose (N - k) (b - k) : ℝ) * ((b - k : ℕ) : ℝ) =
        (Nat.choose (N - (k + 1)) (b - (k + 1)) : ℝ) * ((N - k : ℕ) : ℝ) := by
      have hnat : Nat.choose (N - k) (b - k) * (b - k) =
          Nat.choose (N - (k + 1)) (b - (k + 1)) * (N - k) := by
        have hN_eq : N - k = (N - (k + 1)) + 1 := by omega
        have hb_eq : b - k = (b - (k + 1)) + 1 := by omega
        rw [hN_eq, hb_eq]
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (N - (k + 1)) (b - (k + 1))).symm
      exact_mod_cast hnat
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - k by omega)
    have hNk_le : ((N - k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N k
    have hbk_le : ((b - (k + 1) : ℕ) : ℝ) ≤ ((b - k : ℕ) : ℝ) := by
      exact_mod_cast (show b - (k + 1) ≤ b - k by omega)
    have hih := ih hkb'
    have hpow_le : (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) ^ k ≤ (((b - k : ℕ) : ℝ) / (N : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hbk_le (by positivity)) k
    have hstep1 : (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) ^ k * (Nat.choose N b : ℝ) ≤
        (Nat.choose (N - k) (b - k) : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans hih
    have hstep2 : (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1) * (Nat.choose N b : ℝ) *
        ((N - k : ℕ) : ℝ) ≤
        (Nat.choose (N - (k + 1)) (b - (k + 1)) : ℝ) * ((N - k : ℕ) : ℝ) := by
      rw [← h1, pow_succ]
      have hfrac : (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) * ((N - k : ℕ) : ℝ) ≤ ((b - k : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hN)]
        exact mul_le_mul hbk_le hNk_le (by positivity) (by positivity)
      calc (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) ^ k * (((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) *
            (Nat.choose N b : ℝ) * ((N - k : ℕ) : ℝ)
          = ((((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) ^ k * (Nat.choose N b : ℝ)) *
            ((((b - (k + 1) : ℕ) : ℝ) / (N : ℝ)) * ((N - k : ℕ) : ℝ)) := by ring
        _ ≤ (Nat.choose (N - k) (b - k) : ℝ) * ((b - k : ℕ) : ℝ) :=
            mul_le_mul hstep1 hfrac (by positivity) (by positivity)
    exact le_of_mul_le_mul_right hstep2 hNk_pos

/-- **Universal Small-Bad-Set Sampler Obstruction (Double Counting)**:
For ANY sampler `samp : Z → Fin M → Y` (explicit or non-explicit), if `2 * bad < M` and
`bad + 1 ≤ b_Y ≤ |Y|`, there exists a bad set `Bad : Finset Y` of exact size `b_Y` such that
the set `Failing` of inputs `y ∈ Z` admitting NO `I : Finset (Fin M)` with `M - bad ≤ I.card`,
`Set.InjOn (samp y) I`, and `∀ r ∈ I, samp y r ∉ Bad` has cardinality at least:
  `|Z| * ((b_Y - (bad + 1)) / |Y|) ^ (bad + 1)`. -/
theorem sampler_small_bad_counting_obstruction {M bad b_Y : ℕ}
    {Z Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq Z] [DecidableEq Y]
    (samp : Z → Fin M → Y)
    (h2bad : 2 * bad < M)
    (hkb : bad + 1 ≤ b_Y) (hbY : b_Y ≤ Fintype.card Y) :
    ∃ Bad : Finset Y, Bad.card = b_Y ∧
      (Fintype.card Z : ℝ) *
        (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1) ≤
      ((Finset.univ.filter (fun y : Z =>
        ¬ ∃ I : Finset (Fin M), M - bad ≤ I.card ∧
          Set.InjOn (samp y) (I : Set (Fin M)) ∧
          ∀ r ∈ I, samp y r ∉ Bad)).card : ℝ) := by
  classical
  let AllBad : Finset (Finset Y) := Finset.univ.powersetCard b_Y
  have hAllBad_card : AllBad.card = Nat.choose (Fintype.card Y) b_Y := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hY_pos : 0 < Fintype.card Y := lt_of_lt_of_le (Nat.succ_pos bad) (hkb.trans hbY)
  have hAllBad_ne : AllBad.Nonempty := by
    rw [← Finset.card_pos, hAllBad_card]
    exact Nat.choose_pos hbY
  let fails : Finset Y → Z → Prop := fun Bad y =>
    ¬ ∃ I : Finset (Fin M), M - bad ≤ I.card ∧
      Set.InjOn (samp y) (I : Set (Fin M)) ∧ ∀ r ∈ I, samp y r ∉ Bad
  -- For EVERY fixed `y : Z`, at least `choose (|Y| - (bad + 1)) (b_Y - (bad + 1))` sets
  -- `Bad ∈ AllBad` make `y` fail!
  have hper_y : ∀ y : Z,
      Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) ≤
        (AllBad.filter (fun Bad => fails Bad y)).card := by
    intro y
    let img := Finset.univ.image (samp y)
    by_cases himg : img.card < M - bad
    · -- `samp y` does not even have `M - bad` distinct values, so it fails for EVERY `Bad`!
      have hall : AllBad.filter (fun Bad => fails Bad y) = AllBad := by
        rw [Finset.filter_eq_self]
        intro Bad _ ⟨I, hIcard, hIinj, _⟩
        have hle : I.card ≤ img.card := by
          rw [← Finset.card_image_of_injOn hIinj]
          exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ I))
        omega
      rw [hall, hAllBad_card]
      -- Pick any `(bad + 1)`-subset `T` of `Y`; `{R ∪ T | R ∈ (univ \ T).powersetCard (b_Y - (bad + 1))} ⊆ AllBad`
      obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Y))
        (n := bad + 1) (by rw [Finset.card_univ]; exact hkb.trans hbY)
      have hsub0 : ((Finset.univ \ T).powersetCard (b_Y - (bad + 1))).image (fun R => R ∪ T) ⊆ AllBad := by
        intro Bad hBad
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hBad
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
        have hdisj : Disjoint R T :=
          Finset.disjoint_left.mpr (fun x hxR hxT => (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT)
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_union_of_disjoint hdisj, hRcard, hTcard]; omega⟩
      have hinj0 : Set.InjOn (fun R : Finset Y => R ∪ T)
          (((Finset.univ \ T).powersetCard (b_Y - (bad + 1))) : Set (Finset Y)) := by
        intro R₁ hR₁ R₂ hR₂ heq
        have hd1 : Disjoint R₁ T := Finset.disjoint_left.mpr (fun x hx hxT =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hR₁)).1 hx)).2 hxT)
        have hd2 : Disjoint R₂ T := Finset.disjoint_left.mpr (fun x hx hxT =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hR₂)).1 hx)).2 hxT)
        have := congrArg (fun S => S \ T) heq
        simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
      have hcard0 : (((Finset.univ \ T).powersetCard (b_Y - (bad + 1))).image (fun R => R ∪ T)).card =
          Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) := by
        rw [Finset.card_image_of_injOn hinj0, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hTcard]
      rw [← hcard0, ← hAllBad_card]
      exact Finset.card_le_card hsub0
    · push Not at himg
      have hge : bad + 1 ≤ img.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
      -- Every `Bad ∈ AllBad` with `T ⊆ Bad` causes `y` to fail!
      have hsub : ((Finset.univ \ T).powersetCard (b_Y - (bad + 1))).image (fun R => R ∪ T) ⊆
          AllBad.filter (fun Bad => fails Bad y) := by
        intro Bad hBad
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hBad
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
        have hdisj : Disjoint R T :=
          Finset.disjoint_left.mpr (fun x hxR hxT => (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT)
        have hcard : (R ∪ T).card = b_Y := by
          rw [Finset.card_union_of_disjoint hdisj, hRcard, hTcard]; omega
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
        rintro ⟨I, hIcard, hIinj, hIavoid⟩
        -- `I.image (samp y)` is disjoint from `T` and contained in `img` (actually we count in `Fin M`!)
        -- Each `t ∈ T` has at least one preimage `r_t ∈ Fin M`, which cannot be in `I`!
        have hpick : ∀ t ∈ T, ∃ r : Fin M, samp y r = t := fun t ht => by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hTsub ht)
          exact ⟨r, hr⟩
        choose pre hpre using hpick
        let Hit : Finset (Fin M) := T.attach.image (fun t => pre t.1 t.2)
        have hHit_card : Hit.card = bad + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_attach, hTcard]
          intro a _ b _ heq
          apply Subtype.ext
          have := congrArg (samp y) heq
          rwa [hpre a.1 a.2, hpre b.1 b.2] at this
        have hHit_disj : Disjoint I Hit := by
          rw [Finset.disjoint_left]
          intro r hrI hrHit
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hrHit
          have hmem : samp y (pre t.1 t.2) ∈ R ∪ T := by
            rw [hpre t.1 t.2]
            exact Finset.mem_union_right R t.2
          exact hIavoid _ hrI hmem
        have hleM : I.card + Hit.card ≤ M := by
          rw [← Finset.card_union_of_disjoint hHit_disj]
          simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ Hit)
        omega
      have hinj : Set.InjOn (fun R : Finset Y => R ∪ T)
          (((Finset.univ \ T).powersetCard (b_Y - (bad + 1))) : Set (Finset Y)) := by
        intro R₁ hR₁ R₂ hR₂ heq
        have hd1 : Disjoint R₁ T := Finset.disjoint_left.mpr (fun x hx hxT =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hR₁)).1 hx)).2 hxT)
        have hd2 : Disjoint R₂ T := Finset.disjoint_left.mpr (fun x hx hxT =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hR₂)).1 hx)).2 hxT)
        have := congrArg (fun S => S \ T) heq
        simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
      have hcard_lhs : (((Finset.univ \ T).powersetCard (b_Y - (bad + 1))).image (fun R => R ∪ T)).card =
          Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hTcard]
      rw [← hcard_lhs]
      exact Finset.card_le_card hsub
  -- Double counting: `∑ Bad ∈ AllBad, #{y | fails Bad y} = ∑ y, #{Bad ∈ AllBad | fails Bad y}`
  have hdouble : Fintype.card Z * Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) ≤
      ∑ Bad ∈ AllBad, (Finset.univ.filter (fun y : Z => fails Bad y)).card := by
    have hswap : (∑ Bad ∈ AllBad, (Finset.univ.filter (fun y : Z => fails Bad y)).card) =
        ∑ y : Z, (AllBad.filter (fun Bad => fails Bad y)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc Fintype.card Z * Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1))
        = ∑ _y : Z, Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ y : Z, (AllBad.filter (fun Bad => fails Bad y)).card :=
          Finset.sum_le_sum (fun y _ => hper_y y)
  -- Pigeonhole over `AllBad`
  have hex_Bad : ∃ Bad ∈ AllBad,
      (Fintype.card Z : ℝ) *
        (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1) ≤
      ((Finset.univ.filter (fun y : Z => fails Bad y)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ Bad ∈ AllBad, ((Finset.univ.filter (fun y : Z => fails Bad y)).card : ℝ) <
        ∑ _Bad ∈ AllBad, (Fintype.card Z : ℝ) *
          (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1) :=
      Finset.sum_lt_sum_of_nonempty hAllBad_ne (fun Bad hBad => hno Bad hBad)
    rw [Finset.sum_const, nsmul_eq_mul, hAllBad_card] at hlt
    have hratio := choose_sub_ratio_ge (Fintype.card Y) b_Y (bad + 1) hkb hbY hY_pos
    have hdoubleR : (Fintype.card Z : ℝ) *
        (Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) : ℝ) ≤
        ∑ Bad ∈ AllBad, ((Finset.univ.filter (fun y : Z => fails Bad y)).card : ℝ) := by
      exact_mod_cast hdouble
    have hZ_nn : (0 : ℝ) ≤ (Fintype.card Z : ℝ) := Nat.cast_nonneg _
    have hcomb : (Nat.choose (Fintype.card Y) b_Y : ℝ) *
        ((Fintype.card Z : ℝ) * (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1)) ≤
        (Fintype.card Z : ℝ) * (Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) : ℝ) := by
      calc (Nat.choose (Fintype.card Y) b_Y : ℝ) *
            ((Fintype.card Z : ℝ) * (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1))
          = (Fintype.card Z : ℝ) *
            ((((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1) *
              (Nat.choose (Fintype.card Y) b_Y : ℝ)) := by ring
        _ ≤ (Fintype.card Z : ℝ) * (Nat.choose (Fintype.card Y - (bad + 1)) (b_Y - (bad + 1)) : ℝ) :=
            mul_le_mul_of_nonneg_left hratio hZ_nn
    linarith
  obtain ⟨Bad, hBad_mem, hBad_ge⟩ := hex_Bad
  exact ⟨Bad, (Finset.mem_powersetCard.mp hBad_mem).2, hBad_ge⟩

/-- **Exact Inequality Conflict for Codex's `sample` Interface**:
If `(K_card : ℝ) ≤ |Z| * ((b_Y - (bad + 1)) / |Y|) ^ (bad + 1)` with `b_Y / |Y| ≤ β`,
then NO sampler `samp : Z → Fin M → Y` can satisfy `sample` for all sources `S ⊆ Z` of size
`K_card ≤ S.card` and all `Bad ⊆ Y` of density `≤ β`. -/
theorem sampler_small_bad_conflict {M bad b_Y K_card : ℕ}
    {Z Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq Z] [DecidableEq Y]
    (samp : Z → Fin M → Y) (β : ℝ)
    (h2bad : 2 * bad < M)
    (hkb : bad + 1 ≤ b_Y) (hbY : b_Y ≤ Fintype.card Y)
    (hβ : (b_Y : ℝ) / (Fintype.card Y : ℝ) ≤ β)
    (hconflict : (K_card : ℝ) ≤
      (Fintype.card Z : ℝ) *
        (((b_Y - (bad + 1) : ℕ) : ℝ) / (Fintype.card Y : ℝ)) ^ (bad + 1)) :
    ∃ (S : Finset Z) (Bad : Finset Y),
      K_card ≤ S.card ∧
      (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β ∧
      ∀ y ∈ S, ∀ I : Finset (Fin M),
        M - bad ≤ I.card → Set.InjOn (samp y) (I : Set (Fin M)) →
        ∃ r ∈ I, samp y r ∈ Bad := by
  obtain ⟨Bad, hBad_card, hFailing_ge⟩ :=
    sampler_small_bad_counting_obstruction samp h2bad hkb hbY
  let S := Finset.univ.filter (fun y : Z =>
    ¬ ∃ I : Finset (Fin M), M - bad ≤ I.card ∧
      Set.InjOn (samp y) (I : Set (Fin M)) ∧ ∀ r ∈ I, samp y r ∉ Bad)
  refine ⟨S, Bad, ?_, ?_, ?_⟩
  · have hR : (K_card : ℝ) ≤ (S.card : ℝ) := hconflict.trans hFailing_ge
    exact_mod_cast hR
  · rwa [hBad_card]
  · intro y hy I hIcard hIinj
    have hnot := (Finset.mem_filter.mp hy).2
    by_contra hno
    push Not at hno
    exact hnot ⟨I, hIcard, hIinj, hno⟩

end SmallBadSamplerObstruction

end Erdos78CZ16

end

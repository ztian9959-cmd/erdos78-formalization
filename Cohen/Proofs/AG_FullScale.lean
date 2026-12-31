module

public import AG_FullRectangle
public import Mod2y36_Graph

@[expose] public section


/-!
# AG_FullScale: Full-Scale `∀ᶠ N in atTop` Interpolation (`C = 140`)

For every sufficiently large `N : ℕ` (`68 ≤ scaleM N`, which holds `∀ᶠ N in atTop`), explicitly
defines `scaleK N := 3 * scaleM N + 7` where `scaleM N := Nat.clog 3 (Nat.clog 2 (Nat.clog 2 N))`,
and proves:
1. `eventually_scaleM_ge_68`: `∀ᶠ N in atTop, 68 ≤ scaleM N`.
2. `scaleK_ge_210`: `68 ≤ scaleM N → 210 ≤ scaleK N` (discharging `full_explicit_rectangle`).
3. `scale_left_cap`: `N ≤ 2 ^ (wideField (scaleK N) * 2 ^ (outerDx (scaleK N)))`.
4. `scale_ramsey_size`: `2 ^ (n ^ 40) + 2 ^ (n ^ 42) ≤ ⌈(2 : ℝ) ^ (Real.log (Real.log N)) ^ (140 : ℝ)⌉₊`.
-/

open scoped BigOperators
open Finset Filter Real

namespace Erdos78CZ16

section FullScaleInterpolation

/-- Explicit scale index `k(N) = 3 * clog₃(clog₂(clog₂ N)) + 7`. -/
def scaleM (N : ℕ) : ℕ := Nat.clog 3 (Nat.clog 2 (Nat.clog 2 N))
def scaleK (N : ℕ) : ℕ := 3 * scaleM N + 7

/-- General version: for ANY `M : ℕ`, eventually `M ≤ scaleM N`. -/
theorem eventually_scaleM_ge (M : ℕ) : ∀ᶠ N : ℕ in atTop, M ≤ scaleM N := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (2 ^ (3 ^ M)) + 1, fun N hN => ?_⟩
  unfold scaleM
  by_contra hlt
  push Not at hlt
  have h1 : Nat.clog 2 (Nat.clog 2 N) ≤ 3 ^ M :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mp (Nat.le_of_lt hlt)
  have h2 : Nat.clog 2 N ≤ 2 ^ (3 ^ M) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h1
  have h3 : N ≤ 2 ^ (2 ^ (3 ^ M)) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h2
  exact Nat.not_succ_le_self _ (hN.trans h3)

/-- Eventually `68 ≤ scaleM N` (hence `210 ≤ scaleK N`). -/
theorem eventually_scaleM_ge_68 : ∀ᶠ N : ℕ in atTop, 68 ≤ scaleM N :=
  eventually_scaleM_ge 68

lemma scaleK_ge_210 {N : ℕ} (hm : 68 ≤ scaleM N) : 210 ≤ scaleK N := by
  unfold scaleK; omega

lemma scale_outerDx_eq (N : ℕ) : outerDx (scaleK N) = 3 ^ scaleM N := by
  unfold outerDx scaleK
  congr 1; omega

/-- Left capacity: `N ≤ 2 ^ (wideField (scaleK N) * 2 ^ (outerDx (scaleK N)))`. -/
theorem scale_left_cap (N : ℕ) :
    N ≤ 2 ^ (wideField (scaleK N) * 2 ^ (outerDx (scaleK N))) := by
  have h1 : N ≤ 2 ^ (Nat.clog 2 N) := Nat.le_pow_clog (by decide : 1 < 2) N
  have h2 : Nat.clog 2 N ≤ 2 ^ (Nat.clog 2 (Nat.clog 2 N)) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have h3 : Nat.clog 2 (Nat.clog 2 N) ≤ 3 ^ scaleM N :=
    Nat.le_pow_clog (by decide : 1 < 3) _
  have h4 : Nat.clog 2 N ≤ 2 ^ (outerDx (scaleK N)) := by
    rw [scale_outerDx_eq]
    exact h2.trans (Nat.pow_le_pow_right (by decide) h3)
  have hwf : 1 ≤ wideField (scaleK N) := by
    unfold wideField
    have : 1 ≤ 3 ^ (7 * scaleK N) := Nat.one_le_pow _ 3 (by decide)
    omega
  have h5 : Nat.clog 2 N ≤ wideField (scaleK N) * 2 ^ (outerDx (scaleK N)) :=
    h4.trans (Nat.le_mul_of_pos_left _ hwf)
  exact h1.trans (Nat.pow_le_pow_right (by decide) h5)

/-- Lower bound `L_N ≤ 3 * Real.log (Real.log N)` whenever `68 ≤ scaleM N`. -/
private lemma clog2_clog2_le_three_log_log {N : ℕ} (hm : 68 ≤ scaleM N) :
    (Nat.clog 2 (Nat.clog 2 N) : ℝ) ≤ 3 * Real.log (Real.log (N : ℝ)) := by
  let L := Nat.clog 2 (Nat.clog 2 N)
  have hL_ge : 3 ^ 67 < L := by
    by_contra hle
    push Not at hle
    have : scaleM N ≤ 67 := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hle
    omega
  have hL_ge_10 : 10 ≤ L := by
    have : 10 ≤ 3 ^ 67 := by norm_num
    exact le_trans this (Nat.le_of_lt hL_ge)
  -- `2 ^ (2 ^ (L - 2)) < N`
  have hB_gt : 2 ^ (L - 1) < Nat.clog 2 N := by
    by_contra hle
    push Not at hle
    have : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  have hB_sub : 2 ^ (L - 2) ≤ Nat.clog 2 N - 1 := by
    have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
      have : L - 1 = (L - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (L - 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hN_gt : 2 ^ (2 ^ (L - 2)) < N := by
    have hB_pos : 1 ≤ Nat.clog 2 N := by
      have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hN_gt_B : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hle
      push Not at hle
      have : Nat.clog 2 N ≤ Nat.clog 2 N - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hB_sub) hN_gt_B
  -- Take `Real.log` twice
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN_gt)
  have hlogN_ge : ((2 ^ (L - 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have hpow_le : ((2 : ℝ) ^ (2 ^ (L - 2))) ≤ (N : ℝ) := by
      exact_mod_cast hN_gt.le
    have hlog_mono := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_mono
    have h1 : ((2 ^ (L - 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((2 ^ (L - 2) : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity)
    exact h1.trans hlog_mono
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((2 ^ (L - 2) : ℕ) : ℝ) * (1 / 2 : ℝ) := by positivity
    linarith
  have hloglogN_ge : ((L - 2 : ℕ) : ℝ) * Real.log 2 - Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := by
    have hlog2_mono := Real.log_le_log (by positivity) hlogN_ge
    rw [Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog2_mono
    linarith
  have hL_sub : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    have : 2 ≤ L := by omega
    exact Nat.cast_sub this
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hL_cast : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_10
  rw [hL_sub] at hloglogN_ge
  nlinarith

/-- **Full-Scale Ramsey Size Bound (`C = 140`)**:
For every `N` with `68 ≤ scaleM N` and `n = outerN (scaleK N)`,
  `2 ^ (n ^ 40) + 2 ^ (n ^ 42) ≤ ⌈(2 : ℝ) ^ (Real.log (Real.log N)) ^ (140 : ℝ)⌉₊`. -/
theorem scale_ramsey_size {N : ℕ} (hm : 68 ≤ scaleM N) :
    let n := outerN (scaleK N)
    2 ^ (n ^ 40) + 2 ^ (n ^ 42) ≤ ⌈(2 : ℝ) ^ (Real.log (Real.log (N : ℝ))) ^ (140 : ℝ)⌉₊ := by
  intro n
  let L := Nat.clog 2 (Nat.clog 2 N)
  have hL_gt : 3 ^ 67 < L := by
    by_contra hle
    push Not at hle
    have : scaleM N ≤ 67 := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hle
    omega
  have h3m_le : 3 ^ scaleM N ≤ 3 * L := pow_clog_three_le L (by
    have : 1 ≤ 3 ^ 67 := Nat.one_le_pow _ 3 (by decide)
    exact le_trans this (Nat.le_of_lt hL_gt))
  -- `n = 2 * 3^(3 * m + 7) ≤ 2 * 3^10 * L^3`
  have hn_le : n ≤ 2 * 3 ^ 10 * L ^ 3 := by
    have hn_eq : n = 2 * 3 ^ 7 * (3 ^ scaleM N) ^ 3 := by
      dsimp only [n, outerN, scaleK]
      rw [pow_add, mul_comm 3 (scaleM N), pow_mul]; ring
    rw [hn_eq]
    have hcube : (3 ^ scaleM N) ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left h3m_le 3
    calc 2 * 3 ^ 7 * (3 ^ scaleM N) ^ 3 ≤ 2 * 3 ^ 7 * (3 * L) ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = 2 * 3 ^ 10 * L ^ 3 := by ring
  -- `L ≤ 3 * log(log N)`
  have hLL := clog2_clog2_le_three_log_log hm
  set x : ℝ := Real.log (Real.log (N : ℝ))
  have hx_ge : (3 : ℝ) ^ 66 ≤ x := by
    have hL_real : (3 : ℝ) ^ 67 ≤ (L : ℝ) := by exact_mod_cast hL_gt.le
    have h367 : (3 : ℝ) ^ 67 = 3 * (3 : ℝ) ^ 66 := by rw [pow_succ']
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  -- `n ≤ 2 * 3^13 * x^3`
  have hn_real : (n : ℝ) ≤ (2 * 3 ^ 13 : ℝ) * x ^ 3 := by
    have h1 : (n : ℝ) ≤ (2 * 3 ^ 10 : ℝ) * (L : ℝ) ^ 3 := by exact_mod_cast hn_le
    have h2 : (L : ℝ) ^ 3 ≤ (3 * x) ^ 3 := pow_le_pow_left₀ (by positivity) hLL 3
    calc (n : ℝ) ≤ (2 * 3 ^ 10 : ℝ) * (L : ℝ) ^ 3 := h1
      _ ≤ (2 * 3 ^ 10 : ℝ) * (3 * x) ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * 3 ^ 13 : ℝ) * x ^ 3 := by ring
  -- `n^42 + 1 ≤ x^140`
  have hexp_le : ((n ^ 42 + 1 : ℕ) : ℝ) ≤ x ^ (140 : ℝ) := by
    have hpow42 : (n : ℝ) ^ 42 ≤ ((2 * 3 ^ 13 : ℝ) ^ 42) * x ^ 126 := by
      calc (n : ℝ) ^ 42 ≤ ((2 * 3 ^ 13 : ℝ) * x ^ 3) ^ 42 :=
            pow_le_pow_left₀ (by positivity) hn_real 42
        _ = ((2 * 3 ^ 13 : ℝ) ^ 42) * x ^ 126 := by ring
    have hconst_le : (2 * 3 ^ 13 : ℝ) ^ 42 + 1 ≤ x ^ 14 := by
      have h0 : (2 * 3 ^ 13 : ℝ) ≤ (3 : ℝ) ^ 14 := by norm_num
      have h0p : (2 * 3 ^ 13 : ℝ) ^ 42 ≤ (3 : ℝ) ^ 588 := by
        calc (2 * 3 ^ 13 : ℝ) ^ 42 ≤ ((3 : ℝ) ^ 14) ^ 42 := pow_le_pow_left₀ (by positivity) h0 42
          _ = (3 : ℝ) ^ 588 := by rw [← pow_mul]
      have h1 : (2 * 3 ^ 13 : ℝ) ^ 42 + 1 ≤ (3 : ℝ) ^ 589 := by
        have h3_1 : (1 : ℝ) ≤ (3 : ℝ) ^ 588 := one_le_pow₀ (by norm_num)
        have h3_eq : (3 : ℝ) ^ 589 = 3 * (3 : ℝ) ^ 588 := by rw [pow_succ']
        have h23 : (3 : ℝ) ^ 588 + (3 : ℝ) ^ 588 ≤ 3 * (3 : ℝ) ^ 588 := by
          have : (3 : ℝ) ^ 588 + (3 : ℝ) ^ 588 = 2 * (3 : ℝ) ^ 588 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one h3_1)
        calc (2 * 3 ^ 13 : ℝ) ^ 42 + 1 ≤ (3 : ℝ) ^ 588 + (3 : ℝ) ^ 588 := add_le_add h0p h3_1
          _ ≤ 3 * (3 : ℝ) ^ 588 := h23
          _ = (3 : ℝ) ^ 589 := h3_eq.symm
      have h2 : (3 : ℝ) ^ 589 ≤ ((3 : ℝ) ^ 66) ^ 14 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have h3 : ((3 : ℝ) ^ 66) ^ 14 ≤ x ^ 14 := pow_le_pow_left₀ (by positivity) hx_ge 14
      linarith
    have hx126_ge : (1 : ℝ) ≤ x ^ 126 := one_le_pow₀ (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ 66 := one_le_pow₀ (by norm_num)
      linarith)
    have hrpow : x ^ (140 : ℝ) = x ^ 14 * x ^ 126 := by
      rw [show (140 : ℝ) = ((140 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hrpow]
    push_cast
    calc (n : ℝ) ^ 42 + 1 ≤ ((2 * 3 ^ 13 : ℝ) ^ 42) * x ^ 126 + 1 * x ^ 126 := by linarith
      _ = ((2 * 3 ^ 13 : ℝ) ^ 42 + 1) * x ^ 126 := by ring
      _ ≤ x ^ 14 * x ^ 126 := mul_le_mul_of_nonneg_right hconst_le (by positivity)
  -- `2^(n^40) + 2^(n^42) ≤ 2^(n^42 + 1) ≤ 2^(x^140) ≤ ⌈2^(x^140)⌉₊`
  have hsum_nat : 2 ^ (n ^ 40) + 2 ^ (n ^ 42) ≤ 2 ^ (n ^ 42 + 1) := by
    have hn1 : 1 ≤ n := by
      dsimp only [n, outerN]
      have : 1 ≤ 3 ^ scaleK N := Nat.one_le_pow _ 3 (by decide)
      omega
    have h40_42 : n ^ 40 ≤ n ^ 42 := Nat.pow_le_pow_right hn1 (by decide)
    have h2_le : 2 ^ (n ^ 40) ≤ 2 ^ (n ^ 42) := Nat.pow_le_pow_right (by decide) h40_42
    rw [pow_succ 2 (n ^ 42)]; linarith
  have hreal_le : ((2 ^ (n ^ 40) + 2 ^ (n ^ 42) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x ^ (140 : ℝ)) := by
    have h1 : ((2 ^ (n ^ 40) + 2 ^ (n ^ 42) : ℕ) : ℝ) ≤ ((2 ^ (n ^ 42 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ((2 ^ (n ^ 42 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n ^ 42 + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    have h3 : (2 : ℝ) ^ ((n ^ 42 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x ^ (140 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    linarith
  have hceil : ((2 ^ (n ^ 40) + 2 ^ (n ^ 42) : ℕ) : ℝ) ≤
      (⌈(2 : ℝ) ^ (x ^ (140 : ℝ))⌉₊ : ℝ) :=
    hreal_le.trans (Nat.le_ceil _)
  exact_mod_cast hceil

end FullScaleInterpolation

end Erdos78CZ16

end

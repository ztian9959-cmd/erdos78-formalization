module

public import AG_GUVConcrete

@[expose] public section


/-!
# AG_GUVParams: Explicit Parameter Selector & Single-Term `1 / 2^e_δ` Binary Outer Extractor

Given ONLY three target natural numbers `(n_min, W_out, e_δ)` (minimum input bit-width, exact
output bit-width, target error exponent), explicitly defines all 10 parameters of
`AG_GUVConcrete.guvConcreteBinaryExt_clean` in strictly non-circular order and proves:
1. `guvTargetExt_input_ge`: `n_min ≤ guvInputBits n_min W_out e_δ`.
2. `guvSeedBits_le`: closed-form upper bound on the exact binary seed bit-width
   `guvSeedBits n_min W_out e_δ ≤ 216 * (T + 1) * gap + 6 + 18 * (2 * T + 2 * e_blk)`.
3. `guvEntropyReq_le`: closed-form upper bound on the source min-entropy threshold
   `guvEntropyReq n_min W_out e_δ ≤ 36 * (T + 1) * 3^(k₀ + T) + e_δ + 4`.
4. `guvTargetExt_strongExt`: **single-term TVD bound `≤ 1 / 2^e_δ`** under a single slack
   inequality `h_slack` (automatically discharging all 5 `ℕ` conditions of
   `guvConcreteBinaryExt_clean` and summing all 7 error terms to `228/512 < 1`).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section TargetParameters

/-- Tower height `T := Nat.clog 3 W_out`. -/
def guvT (W_out : ℕ) : ℕ := Nat.clog 3 W_out

/-- Error exponents for collision, PV split, tower split, step, and block extraction. -/
def guvEColl (e_δ : ℕ) : ℕ := e_δ + 4
def guvEPv (e_δ : ℕ) : ℕ := e_δ + 4
def guvESplit (W_out e_δ : ℕ) : ℕ := e_δ + 4 + Nat.clog 2 (guvT W_out + 1)
def guvEStep (W_out e_δ : ℕ) : ℕ := e_δ + 9 + Nat.clog 2 (guvT W_out + 1)
def guvEBlk (W_out e_δ : ℕ) : ℕ := e_δ + 9 + Nat.clog 2 (guvT W_out + 1)

/-- Base binary-field index `k₀ := Nat.clog 3 (2 * T + 2 * e_blk)`. -/
def guvK0 (W_out e_δ : ℕ) : ℕ := Nat.clog 3 (2 * guvT W_out + 2 * guvEBlk W_out e_δ)

/-- Irreducible binomial degree exponent `r := Nat.clog 3 n_min`. -/
def guvR (n_min : ℕ) : ℕ := Nat.clog 3 n_min

/-- PV symbol gap `gap := e_δ + 5 + Nat.clog 2 (18 * (T + 1) * 3^(k₀ + T + r))`. -/
def guvGap (n_min W_out e_δ : ℕ) : ℕ :=
  e_δ + 5 + Nat.clog 2 (18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min))

/-- PV base field index `k_F := Nat.clog 3 (36 * (T + 1) * gap + 1)`. -/
def guvKF (n_min W_out e_δ : ℕ) : ℕ :=
  Nat.clog 3 (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1)

/-- Exact binary seed bit-width `2 * 3^k_F + 6 * 3^k₀`. -/
def guvSeedBits (n_min W_out e_δ : ℕ) : ℕ :=
  2 * 3 ^ guvKF n_min W_out e_δ + 6 * 3 ^ guvK0 W_out e_δ

/-- Exact binary input bit-width `2 * 3^(k_F + r)`. -/
def guvInputBits (n_min W_out e_δ : ℕ) : ℕ :=
  2 * 3 ^ (guvKF n_min W_out e_δ + guvR n_min)

/-- Exact PV block count `m = 18 * (T + 1) * 3^(k₀ + T - k_F)`. -/
def guvM (n_min W_out e_δ : ℕ) : ℕ :=
  18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ)

/-- Exact source min-entropy threshold `m * (2 * 3^k_F - gap) + e_coll`. -/
def guvEntropyReq (n_min W_out e_δ : ℕ) : ℕ :=
  guvM n_min W_out e_δ * (2 * 3 ^ guvKF n_min W_out e_δ - guvGap n_min W_out e_δ) + guvEColl e_δ

/-- Single slack inequality implying `k_F ≤ k₀ + T` and the full entropy-margin condition `h_ent`. -/
def guvSlackCond (n_min W_out e_δ : ℕ) : Prop :=
  2 * 3 ^ guvKF n_min W_out e_δ + guvEPv e_δ +
    guvT W_out * guvESplit W_out e_δ + guvEStep W_out e_δ + 2 * guvEBlk W_out e_δ ≤
  3 ^ (guvK0 W_out e_δ + guvT W_out) / 2

lemma pow_clog_three_le (x : ℕ) (hx : 1 ≤ x) : 3 ^ Nat.clog 3 x ≤ 3 * x := by
  by_cases hx1 : x ≤ 1
  · have h1 : x = 1 := by omega
    subst h1; simp
  · have hpos : 0 < Nat.clog 3 x := Nat.clog_pos (by decide : 1 < 3) (by omega)
    have hlt : 3 ^ (Nat.clog 3 x - 1) < x := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hge
      omega
    have hpow : 3 ^ Nat.clog 3 x = 3 * 3 ^ (Nat.clog 3 x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- The binary input bit-width always covers `n_min`. -/
theorem guvTargetExt_input_ge (n_min W_out e_δ : ℕ) :
    n_min ≤ guvInputBits n_min W_out e_δ := by
  unfold guvInputBits guvR
  have h1 : n_min ≤ 3 ^ Nat.clog 3 n_min := Nat.le_pow_clog (by decide : 1 < 3) n_min
  have h2 : 3 ^ Nat.clog 3 n_min ≤ 3 ^ (guvKF n_min W_out e_δ + Nat.clog 3 n_min) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  omega

/-- Closed-form upper bound on the exact binary seed bit-width. -/
theorem guvSeedBits_le (n_min W_out e_δ : ℕ) :
    guvSeedBits n_min W_out e_δ ≤
      216 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 6 +
        18 * (2 * guvT W_out + 2 * guvEBlk W_out e_δ) := by
  unfold guvSeedBits guvKF guvK0
  have h1 : 3 ^ Nat.clog 3 (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1) ≤
      3 * (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1) :=
    pow_clog_three_le _ (by omega)
  have h2_pos : 1 ≤ 2 * guvT W_out + 2 * guvEBlk W_out e_δ := by
    unfold guvEBlk; omega
  have h2 : 3 ^ Nat.clog 3 (2 * guvT W_out + 2 * guvEBlk W_out e_δ) ≤
      3 * (2 * guvT W_out + 2 * guvEBlk W_out e_δ) :=
    pow_clog_three_le _ h2_pos
  have hmul_eq : 2 * (3 * (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1)) =
      216 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 6 := by ring
  omega

/-- Closed-form upper bound on the source min-entropy threshold `guvEntropyReq`. -/
theorem guvEntropyReq_le (n_min W_out e_δ : ℕ) (hkF : guvKF n_min W_out e_δ ≤ guvK0 W_out e_δ + guvT W_out) :
    guvEntropyReq n_min W_out e_δ ≤
      36 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out) + e_δ + 4 := by
  unfold guvEntropyReq guvM guvEColl
  have hsub : 2 * 3 ^ guvKF n_min W_out e_δ - guvGap n_min W_out e_δ ≤ 2 * 3 ^ guvKF n_min W_out e_δ :=
    Nat.sub_le _ _
  have hpow : 3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ) *
      3 ^ guvKF n_min W_out e_δ = 3 ^ (guvK0 W_out e_δ + guvT W_out) := by
    rw [← pow_add, Nat.sub_add_cancel hkF]
  have hmul : 18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ) *
      (2 * 3 ^ guvKF n_min W_out e_δ - guvGap n_min W_out e_δ) ≤
      36 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out) := by
    calc 18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ) *
          (2 * 3 ^ guvKF n_min W_out e_δ - guvGap n_min W_out e_δ)
        ≤ 18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ) *
          (2 * 3 ^ guvKF n_min W_out e_δ) := Nat.mul_le_mul_left _ hsub
      _ = 36 * (guvT W_out + 1) *
          (3 ^ (guvK0 W_out e_δ + guvT W_out - guvKF n_min W_out e_δ) *
            3 ^ guvKF n_min W_out e_δ) := by ring
      _ = 36 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out) := by rw [hpow]
  omega

/-- `guvSlackCond` implies `k_F ≤ k₀ + T`. -/
lemma guvKF_le_of_slack (n_min W_out e_δ : ℕ) (hsl : guvSlackCond n_min W_out e_δ) :
    guvKF n_min W_out e_δ ≤ guvK0 W_out e_δ + guvT W_out := by
  have hpow : 3 ^ guvKF n_min W_out e_δ ≤ 3 ^ (guvK0 W_out e_δ + guvT W_out) := by
    unfold guvSlackCond at hsl
    omega
  by_contra hgt
  push Not at hgt
  have hlt : 3 ^ (guvK0 W_out e_δ + guvT W_out) < 3 ^ guvKF n_min W_out e_δ :=
    Nat.pow_lt_pow_right (by decide : 1 < 3) hgt
  omega

/-- Concrete binary-seed strong extractor parameterized directly by `(n_min, W_out, e_δ)`. -/
noncomputable def guvTargetExt (n_min W_out e_δ : ℕ) (hsl : guvSlackCond n_min W_out e_δ) :
    Fin (2 ^ guvSeedBits n_min W_out e_δ) →
    Fin (2 ^ guvInputBits n_min W_out e_δ) →
    Fin (2 ^ W_out) :=
  guvConcreteBinaryExt (guvKF n_min W_out e_δ) (guvR n_min) (guvK0 W_out e_δ)
    (guvT W_out) (guvGap n_min W_out e_δ) W_out (guvKF_le_of_slack n_min W_out e_δ hsl)

/-- **Single-Term `1 / 2^e_δ` Binary-Seed Concrete Outer Strong Extractor**:
Under the single slack condition `guvSlackCond n_min W_out e_δ`, for EVERY nonempty subset
`B : Finset (Fin (2 ^ guvInputBits n_min W_out e_δ))` with `2 ^ guvEntropyReq n_min W_out e_δ ≤ B.card`:
  `tvd (strongExtDist (FinDist.uniform B hB) (guvTargetExt n_min W_out e_δ hsl)) univUniform ≤ 1 / 2^e_δ`. -/
theorem guvTargetExt_strongExt (n_min W_out e_δ : ℕ) (hsl : guvSlackCond n_min W_out e_δ)
    (B : Finset (Fin (2 ^ guvInputBits n_min W_out e_δ))) (hB : B.Nonempty)
    (hB_card : 2 ^ guvEntropyReq n_min W_out e_δ ≤ B.card) :
    FinDist.tvd
      (strongExtDist (FinDist.uniform B hB) (guvTargetExt n_min W_out e_δ hsl))
      FinDist.univUniform ≤
      (1 : ℝ) / (2 : ℝ) ^ e_δ := by
  let k_F := guvKF n_min W_out e_δ
  let r := guvR n_min
  let k₀ := guvK0 W_out e_δ
  let T := guvT W_out
  let gap := guvGap n_min W_out e_δ
  let m := guvM n_min W_out e_δ
  have hkF : k_F ≤ k₀ + T := guvKF_le_of_slack n_min W_out e_δ hsl
  have hkF_ge : 36 * (T + 1) * gap + 1 ≤ 3 ^ k_F :=
    Nat.le_pow_clog (by decide : 1 < 3) _
  have hgap : gap ≤ 2 * 3 ^ k_F := by
    have h1 : gap ≤ 36 * (T + 1) * gap := by
      calc gap = 1 * gap := (one_mul gap).symm
        _ ≤ 36 * (T + 1) * gap := Nat.mul_le_mul_right gap (by omega)
    omega
  have hW : W_out ≤ 18 * 3 ^ (k₀ + T) := by
    have h1 : W_out ≤ 3 ^ T := Nat.le_pow_clog (by decide : 1 < 3) W_out
    have h2 : 3 ^ T ≤ 3 ^ (k₀ + T) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left T k₀)
    omega
  have h_deg : 2 * T + 2 * guvEBlk W_out e_δ ≤ 3 ^ k₀ :=
    Nat.le_pow_clog (by decide : 1 < 3) _
  have hm_gap : m * gap ≤ 3 ^ (k₀ + T) / 2 := by
    have hpow : 3 ^ (k₀ + T - k_F) * 3 ^ k_F = 3 ^ (k₀ + T) := by
      rw [← pow_add, Nat.sub_add_cancel hkF]
    have hmul : 2 * (m * gap) * 3 ^ k_F ≤ 3 ^ (k₀ + T) * 3 ^ k_F := by
      have h1 : 36 * (T + 1) * gap ≤ 3 ^ k_F := by omega
      calc 2 * (m * gap) * 3 ^ k_F
          = (36 * (T + 1) * gap) * (3 ^ (k₀ + T - k_F) * 3 ^ k_F) := by
            dsimp only [m, guvM, k₀, T, k_F]; ring
        _ = (36 * (T + 1) * gap) * 3 ^ (k₀ + T) := by rw [hpow]
        _ ≤ 3 ^ k_F * 3 ^ (k₀ + T) := Nat.mul_le_mul_right _ h1
        _ = 3 ^ (k₀ + T) * 3 ^ k_F := by ring
    have hpos : 0 < 3 ^ k_F := by positivity
    have h2 : 2 * (m * gap) ≤ 3 ^ (k₀ + T) := Nat.le_of_mul_le_mul_right hmul hpos
    omega
  have h_ent : 2 * 3 ^ k_F + m * gap + guvEPv e_δ + T * guvESplit W_out e_δ +
      guvEStep W_out e_δ + 2 * guvEBlk W_out e_δ ≤ 3 ^ (k₀ + T) := by
    unfold guvSlackCond at hsl
    change 2 * 3 ^ k_F + guvEPv e_δ + T * guvESplit W_out e_δ +
      guvEStep W_out e_δ + 2 * guvEBlk W_out e_δ ≤ 3 ^ (k₀ + T) / 2 at hsl
    omega
  have hclean := guvConcreteBinaryExt_clean k_F r k₀ T gap W_out
    (guvEColl e_δ) (guvEPv e_δ) (guvESplit W_out e_δ) (guvEStep W_out e_δ) (guvEBlk W_out e_δ)
    hkF hgap hW h_ent h_deg B hB hB_card
  -- Bound each of the 7 error terms as a rational multiple of `1 / 2^e_δ`
  have h2d : (0 : ℝ) < (2 : ℝ) ^ e_δ := by positivity
  have ht1 : (1 : ℝ) / (2 : ℝ) ^ guvEColl e_δ = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    unfold guvEColl; rw [pow_add]; ring
  have ht2 : (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) ≤ (1 / 32 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have he : e_δ + 5 ≤ 2 * 3 ^ k_F := by
      have : e_δ + 5 ≤ gap := by dsimp only [gap, guvGap]; omega
      omega
    calc (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F)
        ≤ (1 : ℝ) / (2 : ℝ) ^ (e_δ + 5) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
      _ = (1 / 32 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by rw [pow_add]; ring
  have ht3 : ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap ≤
      (1 / 32 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have hm_le : m * 3 ^ r ≤ 18 * (T + 1) * 3 ^ (k₀ + T + r) := by
      dsimp only [m, guvM, k₀, T, k_F]
      have hsub : 3 ^ (k₀ + T - k_F) ≤ 3 ^ (k₀ + T) :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      calc 18 * (T + 1) * 3 ^ (k₀ + T - k_F) * 3 ^ r
          ≤ 18 * (T + 1) * 3 ^ (k₀ + T) * 3 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsub)
        _ = 18 * (T + 1) * (3 ^ (k₀ + T) * 3 ^ r) := by ring
        _ = 18 * (T + 1) * 3 ^ (k₀ + T + r) := by rw [← pow_add]
    have hclog : 18 * (T + 1) * 3 ^ (k₀ + T + r) ≤
        2 ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)) :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have hnum_le : ((m * 3 ^ r : ℕ) : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)) := by
      exact_mod_cast hm_le.trans hclog
    have hgap_eq : (2 : ℝ) ^ gap =
        (2 : ℝ) ^ e_δ * 32 * (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)) := by
      dsimp only [gap, guvGap, T, k₀, r]
      rw [pow_add, pow_add]; norm_num
    rw [hgap_eq]
    have hclog_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)) := by positivity
    calc ((m * 3 ^ r : ℕ) : ℝ) /
          ((2 : ℝ) ^ e_δ * 32 * (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)))
        ≤ (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r)) /
          ((2 : ℝ) ^ e_δ * 32 * (2 : ℝ) ^ Nat.clog 2 (18 * (T + 1) * 3 ^ (k₀ + T + r))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (1 / 32 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
          field_simp [h2d.ne', hclog_pos.ne']
  have ht4 : (1 : ℝ) / (2 : ℝ) ^ guvEPv e_δ = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    unfold guvEPv; rw [pow_add]; ring
  have hT_clog : ((T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
  have hT_clog_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (T + 1) := by positivity
  have ht5 : (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ guvESplit W_out e_δ) ≤
      (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have hTeq : (2 : ℝ) ^ guvESplit W_out e_δ = (2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      unfold guvESplit; dsimp only [T]; rw [pow_add, pow_add]; norm_num
    rw [hTeq]
    have hT_le : (T : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      have : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T
      exact this.trans hT_clog
    calc (T : ℝ) * (1 / ((2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1)))
        ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) * (1 / ((2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1))) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
          field_simp [h2d.ne', hT_clog_pos.ne']
  have ht6 : (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ guvEStep W_out e_δ +
      (1 : ℝ) / (2 : ℝ) ^ guvEBlk W_out e_δ) ≤
      (36 / 512 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have hEq1 : guvEBlk W_out e_δ = guvEStep W_out e_δ := rfl
    have hStepEq : (2 : ℝ) ^ guvEStep W_out e_δ =
        (2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      unfold guvEStep; dsimp only [T]; rw [pow_add, pow_add]; norm_num
    rw [hEq1, hStepEq]
    have hT1 : (T : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hT_clog
    calc (18 * ((T : ℝ) + 1)) *
          (1 / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) +
           1 / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)))
        = 36 * ((T : ℝ) + 1) / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) := by ring
      _ ≤ 36 * (2 : ℝ) ^ Nat.clog 2 (T + 1) /
          ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) := by
          gcongr
      _ = (36 / 512 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
          field_simp [h2d.ne', hT_clog_pos.ne']
  have hsum : 2 * ((1 : ℝ) / (2 : ℝ) ^ guvEColl e_δ + (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) +
        ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap) +
      (1 : ℝ) / (2 : ℝ) ^ guvEPv e_δ + (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ guvESplit W_out e_δ) +
      (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ guvEStep W_out e_δ +
        (1 : ℝ) / (2 : ℝ) ^ guvEBlk W_out e_δ) ≤
      (1 : ℝ) / (2 : ℝ) ^ e_δ := by
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ e_δ := by positivity
    linarith
  exact hclean.trans hsum

end TargetParameters

end Erdos78CZ16

end

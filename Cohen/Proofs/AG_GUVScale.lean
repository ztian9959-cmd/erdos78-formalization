module

public import AG_GUVParams

@[expose] public section


/-!
# AG_GUVScale: Explicit Binary Tower Parameter Family for `Mod2y42_Binary.binary_rectangle42`

Directly addresses `CODEX_COORDINATION.md` Round 25: eliminates ALL tower hypotheses
(`hkF`, `hgap`, `hout`, `h_ent`, `h_deg`, `hK`, `herr`) of `Mod2y42_Binary.binary_rectangle42`
and gives explicit closed-form bounds on:
1. Binary seed bit-width `2 * 3^k_F + 6 * 3^k₀ = O(k * (e_δ + dx + k))` (sharp!),
2. Right-side input bit-width `n_min ≤ 2 * 3^(k_F + r)`,
3. Right-side entropy threshold `K ≤ n^42`,
4. Error bound `≤ 1 / 2^e_δ` for ANY `k ≥ 46` and ANY `e_δ ≤ n = 2 * 3^k`!

Note on `Mod4e.progDepth3Full`: as noted in Round 25, when `d` grows with `n` (`d = Θ(log n)`),
the final RAM evaluator must use a variable-degree Horner loop (reading `d` from a register)
rather than fixed-`d` `progDepth3Full d`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section GeneralBounds

lemma clog_two_add_one_le (x : ℕ) : Nat.clog 2 (x + 1) ≤ x := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega

lemma guvGap_le (n_min W_out e_δ : ℕ) :
    guvGap n_min W_out e_δ ≤
      e_δ + 11 + 3 * guvT W_out + 2 * guvK0 W_out e_δ + 2 * guvR n_min := by
  unfold guvGap
  have hbound : 18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min) ≤
      2 ^ (6 + guvT W_out + 2 * (guvK0 W_out e_δ + guvT W_out + guvR n_min)) := by
    have h18 : 18 ≤ 2 ^ 5 := by decide
    have hT : guvT W_out + 1 ≤ 2 ^ (guvT W_out + 1) := by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (clog_two_add_one_le (guvT W_out))
      calc guvT W_out + 1 ≤ 2 ^ guvT W_out := this
        _ ≤ 2 ^ (guvT W_out + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have h3 : 3 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min) ≤
        2 ^ (2 * (guvK0 W_out e_δ + guvT W_out + guvR n_min)) := by
      calc 3 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min)
          ≤ 4 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (2 * (guvK0 W_out e_δ + guvT W_out + guvR n_min)) := by
            rw [pow_mul]; norm_num
    calc 18 * (guvT W_out + 1) * 3 ^ (guvK0 W_out e_δ + guvT W_out + guvR n_min)
        ≤ 2 ^ 5 * 2 ^ (guvT W_out + 1) * 2 ^ (2 * (guvK0 W_out e_δ + guvT W_out + guvR n_min)) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul h18 hT) h3
      _ = 2 ^ (6 + guvT W_out + 2 * (guvK0 W_out e_δ + guvT W_out + guvR n_min)) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hbound
  omega

/-- Elementary sufficient condition for `guvSlackCond n_min W_out e_δ`. -/
theorem guvSlackCond_of_simple (n_min W_out e_δ : ℕ)
    (hW : 216 * (guvT W_out + 1) *
            (e_δ + 11 + 3 * guvT W_out + 2 * guvK0 W_out e_δ + 2 * guvR n_min) +
          6 + (e_δ + 4) + guvT W_out * (e_δ + 4 + guvT W_out) +
          3 * (e_δ + 9 + guvT W_out) ≤ W_out / 2) :
    guvSlackCond n_min W_out e_δ := by
  unfold guvSlackCond
  have hkf : 2 * 3 ^ guvKF n_min W_out e_δ ≤
      216 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 6 := by
    unfold guvKF
    have h1 := pow_clog_three_le (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1) (by omega)
    have hmul : 2 * (3 * (36 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 1)) =
        216 * (guvT W_out + 1) * guvGap n_min W_out e_δ + 6 := by ring
    omega
  have hkf_bound : 2 * 3 ^ guvKF n_min W_out e_δ ≤
      216 * (guvT W_out + 1) *
        (e_δ + 11 + 3 * guvT W_out + 2 * guvK0 W_out e_δ + 2 * guvR n_min) + 6 := by
    have hg := guvGap_le n_min W_out e_δ
    have hm := Nat.mul_le_mul_left (216 * (guvT W_out + 1)) hg
    omega
  have hclogT : Nat.clog 2 (guvT W_out + 1) ≤ guvT W_out := clog_two_add_one_le _
  have hsplit : guvT W_out * guvESplit W_out e_δ ≤ guvT W_out * (e_δ + 4 + guvT W_out) := by
    apply Nat.mul_le_mul_left
    unfold guvESplit; omega
  have hstep : guvEStep W_out e_δ ≤ e_δ + 9 + guvT W_out := by unfold guvEStep; omega
  have hblk : guvEBlk W_out e_δ ≤ e_δ + 9 + guvT W_out := by unfold guvEBlk; omega
  have hpv : guvEPv e_δ = e_δ + 4 := rfl
  have hW_le : W_out ≤ 3 ^ (guvK0 W_out e_δ + guvT W_out) := by
    calc W_out ≤ 3 ^ guvT W_out := Nat.le_pow_clog (by decide : 1 < 3) W_out
      _ ≤ 3 ^ (guvK0 W_out e_δ + guvT W_out) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hdiv : W_out / 2 ≤ 3 ^ (guvK0 W_out e_δ + guvT W_out) / 2 := Nat.div_le_div_right hW_le
  omega

/-- Bundled binary-tower parameter family eliminating ALL tower hypotheses of
`Mod2y42_Binary.binary_rectangle42` (`hkF`, `hgap`, `hout`, `h_ent`, `h_deg`, `hK`, `herr`)
from a single `guvSlackCond`. -/
theorem guvBinaryFamily_of_slack (n_min W_out W_req e_δ : ℕ)
    (hW_req : W_req ≤ W_out) (hsl : guvSlackCond n_min W_out e_δ) :
    let k_F := guvKF n_min W_out e_δ
    let r := guvR n_min
    let k₀ := guvK0 W_out e_δ
    let T := guvT W_out
    let gap := guvGap n_min W_out e_δ
    let e_coll := guvEColl e_δ
    let e_pv := guvEPv e_δ
    let e_split := guvESplit W_out e_δ
    let e_step := guvEStep W_out e_δ
    let e_blk := guvEBlk W_out e_δ
    let m := 18 * (T + 1) * 3 ^ (k₀ + T - k_F)
    k_F ≤ k₀ + T ∧
    gap ≤ 2 * 3 ^ k_F ∧
    W_req ≤ 18 * 3 ^ (k₀ + T) ∧
    2 * 3 ^ k_F + m * gap + e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T) ∧
    2 * T + 2 * e_blk ≤ 3 ^ k₀ ∧
    n_min ≤ 2 * 3 ^ (k_F + r) ∧
    m * (2 * 3 ^ k_F - gap) + e_coll ≤ 36 * (T + 1) * 3 ^ (k₀ + T) + e_δ + 4 ∧
    (2 * ((1 : ℝ) / (2 : ℝ) ^ e_coll + (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) +
          ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap) +
      (1 : ℝ) / (2 : ℝ) ^ e_pv + (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) +
      (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk) ≤
      (1 : ℝ) / (2 : ℝ) ^ e_δ) := by
  intro k_F r k₀ T gap e_coll e_pv e_split e_step e_blk m
  have hkF : k_F ≤ k₀ + T := guvKF_le_of_slack n_min W_out e_δ hsl
  have hkF_ge : 36 * (T + 1) * gap + 1 ≤ 3 ^ k_F := Nat.le_pow_clog (by decide : 1 < 3) _
  have hgap : gap ≤ 2 * 3 ^ k_F := by
    have h1 : gap ≤ 36 * (T + 1) * gap := by
      calc gap = 1 * gap := (one_mul gap).symm
        _ ≤ 36 * (T + 1) * gap := Nat.mul_le_mul_right gap (by omega)
    omega
  have hout : W_req ≤ 18 * 3 ^ (k₀ + T) := by
    have h1 : W_out ≤ 3 ^ T := Nat.le_pow_clog (by decide : 1 < 3) W_out
    have h2 : 3 ^ T ≤ 3 ^ (k₀ + T) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left T k₀)
    omega
  have hm_gap : m * gap ≤ 3 ^ (k₀ + T) / 2 := by
    have hpow : 3 ^ (k₀ + T - k_F) * 3 ^ k_F = 3 ^ (k₀ + T) := by
      rw [← pow_add, Nat.sub_add_cancel hkF]
    have hmul : 2 * (m * gap) * 3 ^ k_F ≤ 3 ^ (k₀ + T) * 3 ^ k_F := by
      have h1 : 36 * (T + 1) * gap ≤ 3 ^ k_F := by omega
      calc 2 * (m * gap) * 3 ^ k_F
          = (36 * (T + 1) * gap) * (3 ^ (k₀ + T - k_F) * 3 ^ k_F) := by dsimp only [m]; ring
        _ = (36 * (T + 1) * gap) * 3 ^ (k₀ + T) := by rw [hpow]
        _ ≤ 3 ^ k_F * 3 ^ (k₀ + T) := Nat.mul_le_mul_right _ h1
        _ = 3 ^ (k₀ + T) * 3 ^ k_F := by ring
    have h2 : 2 * (m * gap) ≤ 3 ^ (k₀ + T) := Nat.le_of_mul_le_mul_right hmul (by positivity)
    omega
  have h_ent : 2 * 3 ^ k_F + m * gap + e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T) := by
    unfold guvSlackCond at hsl
    change 2 * 3 ^ k_F + e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T) / 2 at hsl
    omega
  have h_deg : 2 * T + 2 * e_blk ≤ 3 ^ k₀ := Nat.le_pow_clog (by decide : 1 < 3) _
  have hin : n_min ≤ 2 * 3 ^ (k_F + r) := guvTargetExt_input_ge n_min W_out e_δ
  have hK : m * (2 * 3 ^ k_F - gap) + e_coll ≤ 36 * (T + 1) * 3 ^ (k₀ + T) + e_δ + 4 :=
    guvEntropyReq_le n_min W_out e_δ hkF
  -- Error bound `≤ 1 / 2^e_δ`
  have h2d : (0 : ℝ) < (2 : ℝ) ^ e_δ := by positivity
  have ht1 : (1 : ℝ) / (2 : ℝ) ^ e_coll = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    dsimp only [e_coll, guvEColl]; rw [pow_add]; ring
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
      dsimp only [m]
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
  have ht4 : (1 : ℝ) / (2 : ℝ) ^ e_pv = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    dsimp only [e_pv, guvEPv]; rw [pow_add]; ring
  have hT_clog : ((T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
  have hT_clog_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (T + 1) := by positivity
  have ht5 : (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) ≤
      (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have hTeq : (2 : ℝ) ^ e_split = (2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      dsimp only [e_split, guvESplit, T]; rw [pow_add, pow_add]; norm_num
    rw [hTeq]
    have hT_le : (T : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      have : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T
      exact this.trans hT_clog
    calc (T : ℝ) * (1 / ((2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1)))
        ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) * (1 / ((2 : ℝ) ^ e_δ * 16 * (2 : ℝ) ^ Nat.clog 2 (T + 1))) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
          field_simp [h2d.ne', hT_clog_pos.ne']
  have ht6 : (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk) ≤
      (36 / 512 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
    have hEq1 : e_blk = e_step := rfl
    have hStepEq : (2 : ℝ) ^ e_step = (2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      dsimp only [e_step, guvEStep, T]; rw [pow_add, pow_add]; norm_num
    rw [hEq1, hStepEq]
    have hT1 : (T : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (T + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hT_clog
    calc (18 * ((T : ℝ) + 1)) *
          (1 / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) +
           1 / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)))
        = 36 * ((T : ℝ) + 1) / ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) := by ring
      _ ≤ 36 * (2 : ℝ) ^ Nat.clog 2 (T + 1) /
          ((2 : ℝ) ^ e_δ * 512 * (2 : ℝ) ^ Nat.clog 2 (T + 1)) := by gcongr
      _ = (36 / 512 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_δ) := by
          field_simp [h2d.ne', hT_clog_pos.ne']
  have herr : 2 * ((1 : ℝ) / (2 : ℝ) ^ e_coll + (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) +
        ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap) +
      (1 : ℝ) / (2 : ℝ) ^ e_pv + (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) +
      (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk) ≤
      (1 : ℝ) / (2 : ℝ) ^ e_δ := by
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ e_δ := by positivity
    linarith
  exact ⟨hkF, hgap, hout, h_ent, h_deg, hin, hK, herr⟩

end GeneralBounds

section CohenScale

/-- **Complete Scale-`n = 2 * 3^k` Parameter Family (`k ≥ 46`, ANY `e_δ ≤ n`)**:
For `n = 2 * 3^k`, `dx = 3 ^ ((k - 7) / 3)`, `n_min = n ^ 7 * 2 ^ dx`, `W_out = n ^ 40`, and ANY
`e_δ ≤ n`, AUTOMATICALLY proves:
1. `guvSlackCond n_min (n ^ 40) e_δ` (zero remaining tower slack hypothesis!),
2. Sharp binary seed bit-width bound:
   `guvSeedBits n_min (n ^ 40) e_δ ≤ 216 * (40 * k + 41) * (e_δ + 2 * dx + 136 * k + 150) + 6 + 36 * (e_δ + 80 * k + 89)`,
3. Right-side entropy threshold `guvEntropyReq n_min (n ^ 40) e_δ ≤ n ^ 42`! -/
theorem guvCohenScale_bounds (k e_δ : ℕ) (hk : 46 ≤ k) (he : e_δ ≤ 2 * 3 ^ k) :
    let n := 2 * 3 ^ k
    let dx := 3 ^ ((k - 7) / 3)
    let n_min := n ^ 7 * 2 ^ dx
    guvSlackCond n_min (n ^ 40) e_δ ∧
    guvSeedBits n_min (n ^ 40) e_δ ≤
      216 * (40 * k + 41) * (e_δ + 2 * dx + 136 * k + 150) + 6 + 36 * (e_δ + 80 * k + 89) ∧
    guvEntropyReq n_min (n ^ 40) e_δ ≤ n ^ 42 := by
  intro n dx n_min
  -- Elementary size bounds for `n = 2 * 3^k` when `k ≥ 46`
  have h3k_ge : 3 ^ 46 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hn_ge : 2 * 3 ^ 46 ≤ n := by dsimp only [n]; omega
  have hk_le_3k : k ≤ 3 ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    omega
  have hk_le_n : k ≤ n := by dsimp only [n]; omega
  have hdx_le_n : dx ≤ n := by
    have h1 : (k - 7) / 3 ≤ k := by omega
    have h2 : 3 ^ ((k - 7) / 3) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) h1
    dsimp only [dx, n]; omega
  -- Bound `T = guvT (n^40) ≤ 40 * (k + 1)`
  have hT_le : guvT (n ^ 40) ≤ 40 * k + 40 := by
    unfold guvT
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    calc n ^ 40 = (2 * 3 ^ k) ^ 40 := rfl
      _ ≤ (3 * 3 ^ k) ^ 40 := Nat.pow_le_pow_left (by omega) 40
      _ = (3 ^ (k + 1)) ^ 40 := by rw [← pow_succ']
      _ = 3 ^ (40 * k + 40) := by rw [← pow_mul]; congr 1; ring
  -- Bound `r = guvR n_min ≤ dx + 7 * k + 7`
  have hr_le : guvR n_min ≤ dx + 7 * k + 7 := by
    unfold guvR
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    have hn7 : n ^ 7 ≤ 3 ^ (7 * k + 7) := by
      calc n ^ 7 = (2 * 3 ^ k) ^ 7 := rfl
        _ ≤ (3 * 3 ^ k) ^ 7 := Nat.pow_le_pow_left (by omega) 7
        _ = (3 ^ (k + 1)) ^ 7 := by rw [← pow_succ']
        _ = 3 ^ (7 * k + 7) := by rw [← pow_mul]; congr 1; ring
    have h2dx : 2 ^ dx ≤ 3 ^ dx := Nat.pow_le_pow_left (by decide) dx
    calc n_min = n ^ 7 * 2 ^ dx := rfl
      _ ≤ 3 ^ (7 * k + 7) * 3 ^ dx := Nat.mul_le_mul hn7 h2dx
      _ = 3 ^ (dx + 7 * k + 7) := by rw [← pow_add]; congr 1; ring
  -- Bound `e_blk ≤ e_δ + 9 + 40 * k + 40` and `k₀ ≤ k + 2`
  have hblk_le : guvEBlk (n ^ 40) e_δ ≤ e_δ + 40 * k + 49 := by
    unfold guvEBlk
    have hc := clog_two_add_one_le (guvT (n ^ 40))
    omega
  have hk0_le : guvK0 (n ^ 40) e_δ ≤ k + 2 := by
    unfold guvK0
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    have h1 : 2 * guvT (n ^ 40) + 2 * guvEBlk (n ^ 40) e_δ ≤ 2 * e_δ + 160 * k + 178 := by omega
    have h2 : 160 * k + 178 ≤ 5 * 3 ^ k := by
      have hk_sq : 160 * k + 178 ≤ 5 * 3 ^ k := by
        -- For `k ≥ 46`, `k ≤ 3^k` isn't tight enough for `160*k`, use `k * 160 ≤ 3^46 * (k / 3^46)`? No, `2^k ≤ 3^k` and `k ≤ 2^k`
        -- Even simpler: `k ≤ 2^k` and `2^46 * 2^(k-46) ≤ 3^46 * 3^(k-46)`!
        have hpow : 2 ^ k * 3 ^ 46 ≤ 3 ^ k * 2 ^ 46 := by
          have hksub : k = 46 + (k - 46) := (Nat.add_sub_of_le hk).symm
          conv_lhs => rw [hksub, pow_add]
          conv_rhs => rw [hksub, pow_add]
          have h23 : 2 ^ (k - 46) ≤ 3 ^ (k - 46) := Nat.pow_le_pow_left (by decide) _
          calc 2 ^ 46 * 2 ^ (k - 46) * 3 ^ 46
              = 2 ^ 46 * 3 ^ 46 * 2 ^ (k - 46) := by ring
            _ ≤ 2 ^ 46 * 3 ^ 46 * 3 ^ (k - 46) := Nat.mul_le_mul_left _ h23
            _ = 3 ^ 46 * 3 ^ (k - 46) * 2 ^ 46 := by ring
        have h160 : 160 * 2 ^ 46 ≤ 3 ^ 46 := by norm_num
        have hk2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have hmul : 160 * k * 2 ^ 46 ≤ 3 ^ k * 2 ^ 46 := by
          calc 160 * k * 2 ^ 46 ≤ 160 * 2 ^ k * 2 ^ 46 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 160 hk2)
            _ = 2 ^ k * (160 * 2 ^ 46) := by ring
            _ ≤ 2 ^ k * 3 ^ 46 := Nat.mul_le_mul_left _ h160
            _ ≤ 3 ^ k * 2 ^ 46 := hpow
        have h160k : 160 * k ≤ 3 ^ k := Nat.le_of_mul_le_mul_right hmul (by positivity)
        have h178 : 178 ≤ 3 ^ 46 := by norm_num
        omega
      exact hk_sq
    have h3 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
    omega
  -- Sharp `gap` bound: `gap ≤ e_δ + 2 * dx + 136 * k + 150`
  have hgap_le : guvGap n_min (n ^ 40) e_δ ≤ e_δ + 2 * dx + 136 * k + 150 := by
    have hg := guvGap_le n_min (n ^ 40) e_δ
    omega
  -- 1. Prove `guvSlackCond n_min (n ^ 40) e_δ` via `guvSlackCond_of_simple`
  have hsl : guvSlackCond n_min (n ^ 40) e_δ := by
    apply guvSlackCond_of_simple
    have hT1 : guvT (n ^ 40) + 1 ≤ 41 * n := by omega
    have hg_crude : e_δ + 11 + 3 * guvT (n ^ 40) + 2 * guvK0 (n ^ 40) e_δ + 2 * guvR n_min ≤
        300 * n := by omega
    have hterm1 : 216 * (guvT (n ^ 40) + 1) *
        (e_δ + 11 + 3 * guvT (n ^ 40) + 2 * guvK0 (n ^ 40) e_δ + 2 * guvR n_min) ≤
        216 * (41 * n) * (300 * n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 216 hT1) hg_crude
    have hterm2 : guvT (n ^ 40) * (e_δ + 4 + guvT (n ^ 40)) ≤ (41 * n) * (43 * n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hn_big : 10 ^ 10 ≤ n := by
      have : 10 ^ 10 ≤ 2 * 3 ^ 46 := by norm_num
      omega
    have hnn : 3000000 * n ^ 2 ≤ n ^ 40 / 2 := by
      have h1 : 6000000 * n ^ 2 ≤ n ^ 3 := by
        calc 6000000 * n ^ 2 ≤ 10 ^ 10 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn_big
          _ = n ^ 3 := by ring
      have h2 : n ^ 3 ≤ n ^ 40 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hlin : 216 * (41 * n) * (300 * n) + 6 + (e_δ + 4) + (41 * n) * (43 * n) +
        3 * (e_δ + 9 + (40 * k + 40)) ≤ 3000000 * n ^ 2 := by
      have hn1 : 1 ≤ n := by omega
      have hn2 : n ≤ n ^ 2 := by
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n := Nat.mul_le_mul_left n hn1
          _ = n ^ 2 := (sq n).symm
      nlinarith
    have h3 : 3 * (e_δ + 9 + guvT (n ^ 40)) ≤ 3 * (e_δ + 9 + (40 * k + 40)) := by omega
    omega
  -- 2. Sharp seed bit-width bound
  have hseed : guvSeedBits n_min (n ^ 40) e_δ ≤
      216 * (40 * k + 41) * (e_δ + 2 * dx + 136 * k + 150) + 6 + 36 * (e_δ + 80 * k + 89) := by
    have hs := guvSeedBits_le n_min (n ^ 40) e_δ
    have hm : 216 * (guvT (n ^ 40) + 1) * guvGap n_min (n ^ 40) e_δ ≤
        216 * (40 * k + 41) * (e_δ + 2 * dx + 136 * k + 150) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 216 (by omega)) hgap_le
    have h18 : 18 * (2 * guvT (n ^ 40) + 2 * guvEBlk (n ^ 40) e_δ) ≤
        36 * (e_δ + 80 * k + 89) := by omega
    omega
  -- 3. Entropy threshold `guvEntropyReq ≤ n ^ 42`
  have hK : guvEntropyReq n_min (n ^ 40) e_δ ≤ n ^ 42 := by
    have hkF := guvKF_le_of_slack n_min (n ^ 40) e_δ hsl
    have hreq := guvEntropyReq_le n_min (n ^ 40) e_δ hkF
    have h3k0 : 3 ^ guvK0 (n ^ 40) e_δ ≤ 9 * n := by
      calc 3 ^ guvK0 (n ^ 40) e_δ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) hk0_le
        _ = 9 * 3 ^ k := by rw [pow_add]; ring
        _ ≤ 9 * n := by dsimp only [n]; omega
    have h3T : 3 ^ guvT (n ^ 40) ≤ 3 * n ^ 40 := by
      unfold guvT
      have hn40_pos : 1 ≤ n ^ 40 := Nat.one_le_pow 40 n (by omega)
      exact pow_clog_three_le (n ^ 40) hn40_pos
    have h3kT : 3 ^ (guvK0 (n ^ 40) e_δ + guvT (n ^ 40)) ≤ 27 * n ^ 41 := by
      rw [pow_add]
      calc 3 ^ guvK0 (n ^ 40) e_δ * 3 ^ guvT (n ^ 40)
          ≤ (9 * n) * (3 * n ^ 40) := Nat.mul_le_mul h3k0 h3T
        _ = 27 * n ^ 41 := by ring
    have hT1 : 36 * (guvT (n ^ 40) + 1) ≤ 1500 * k + 1500 := by omega
    have h1500 : (1500 * k + 1500) * 27 + 2 ≤ n := by
      -- Reuse `160 * k ≤ 3^k` style: `k ≤ 3^k / 160`, even simpler `1500 * 27 = 40500`, `40500 * 2^46 ≤ 3^46`?
      -- Check: `(3/2)^46 > 1.2 * 10^8 > 40500`!
      have hpow : 2 ^ k * 3 ^ 46 ≤ 3 ^ k * 2 ^ 46 := by
        have hksub : k = 46 + (k - 46) := (Nat.add_sub_of_le hk).symm
        conv_lhs => rw [hksub, pow_add]
        conv_rhs => rw [hksub, pow_add]
        have h23 : 2 ^ (k - 46) ≤ 3 ^ (k - 46) := Nat.pow_le_pow_left (by decide) _
        calc 2 ^ 46 * 2 ^ (k - 46) * 3 ^ 46
            = 2 ^ 46 * 3 ^ 46 * 2 ^ (k - 46) := by ring
          _ ≤ 2 ^ 46 * 3 ^ 46 * 3 ^ (k - 46) := Nat.mul_le_mul_left _ h23
          _ = 3 ^ 46 * 3 ^ (k - 46) * 2 ^ 46 := by ring
      have h40500 : 40500 * 2 ^ 46 ≤ 3 ^ 46 := by norm_num
      have hk2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      have hmul : 40500 * k * 2 ^ 46 ≤ 3 ^ k * 2 ^ 46 := by
        calc 40500 * k * 2 ^ 46 ≤ 40500 * 2 ^ k * 2 ^ 46 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40500 hk2)
          _ = 2 ^ k * (40500 * 2 ^ 46) := by ring
          _ ≤ 2 ^ k * 3 ^ 46 := Nat.mul_le_mul_left _ h40500
          _ ≤ 3 ^ k * 2 ^ 46 := hpow
      have h40500k : 40500 * k ≤ 3 ^ k := Nat.le_of_mul_le_mul_right hmul (by positivity)
      have hconst : 40502 ≤ 3 ^ k := (by norm_num : 40502 ≤ 3 ^ 46).trans h3k_ge
      dsimp only [n]
      linarith [h40500k, hconst]
    have hmul_all : 36 * (guvT (n ^ 40) + 1) * 3 ^ (guvK0 (n ^ 40) e_δ + guvT (n ^ 40)) ≤
        (1500 * k + 1500) * (27 * n ^ 41) :=
      Nat.mul_le_mul hT1 h3kT
    have he4 : e_δ + 4 ≤ 2 * n ^ 41 := by
      have hn41 : n ≤ n ^ 41 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 41 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    calc guvEntropyReq n_min (n ^ 40) e_δ
        ≤ 36 * (guvT (n ^ 40) + 1) * 3 ^ (guvK0 (n ^ 40) e_δ + guvT (n ^ 40)) + e_δ + 4 := hreq
      _ ≤ (1500 * k + 1500) * (27 * n ^ 41) + 2 * n ^ 41 := by omega
      _ = ((1500 * k + 1500) * 27 + 2) * n ^ 41 := by ring
      _ ≤ n * n ^ 41 := Nat.mul_le_mul_right _ h1500
      _ = n ^ 42 := by ring
  exact ⟨hsl, hseed, hK⟩

end CohenScale

end Erdos78CZ16

end

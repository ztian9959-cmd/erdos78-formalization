module

public import Mod2y132_PVCollect
public import AG_RAMInput

@[expose] public section

/-! Unified memory and fuel upper bounds for the full GUV extractor RAM pipeline
under `68 ≤ scaleM N`: every GUV buffer size, total GUV working memory, and total
GUV fuel (`bits59` + `seedwrite116` + `pvCollect132` + `towerEval131` + copy) is `< N`. -/
namespace Erdos78CZ16

private lemma clog_le_self_of_gt_one {b n : ℕ} (hb : 1 < b) : Nat.clog b n ≤ n := by
  refine (Nat.clog_le_iff_le_pow hb).mpr ?_
  exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) n))

private lemma pow_two_mul_le_two_pow {a c : ℕ} (ha : 100 ≤ a) (hc : c ≤ 10 ^ 10) :
    c * a ≤ 2 ^ a := by
  have h := poly_le_two_pow_of_ge ha
  have h1 : c * a ≤ 10 ^ 12 * a ^ 3 := by
    calc c * a ≤ 10 ^ 10 * a := Nat.mul_le_mul_right a hc
      _ ≤ 10 ^ 12 * (a * 1 * 1) := by omega
      _ ≤ 10 ^ 12 * (a * a * a) := by
          gcongr <;> omega
      _ = 10 ^ 12 * a ^ 3 := by ring
  exact h1.trans h

private lemma two_pow_mul_lt_N {N c : ℕ} (hm : 68 ≤ scaleM N) (hc : c ≤ 10 ^ 10) :
    2 ^ (c * 3 ^ (scaleM N - 1)) < N := by
  set A := 3 ^ (scaleM N - 1)
  have hA100 : 100 ≤ A := (scale_params_lt_N hm).1
  have h2A : 2 ^ (2 ^ A) < N := two_pow_two_pow_lt_N hm
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (pow_two_mul_le_two_pow hA100 hc)) h2A

set_option maxHeartbeats 400000 in
theorem guvBounds133 (N : ℕ) (hm : 68 ≤ scaleM N) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let T := guvT W
    let R_pv := guvR n
    let H := 3 ^ (b + T)
    let W_in := guvInputBits n W e
    let M := guvM n W e
    let S := guvSeedBits n W e
    let d := 2 * 3 ^ F - guvGap n W e
    F ≤ b + T ∧
    42 * H + 2 * W_in + 36 * (T + 1) * H < N ∧
    7 * W_in + 1 + (7 * S + 2) + pvCollectCost132 F R_pv d M + towerEvalCost131 b T T + (7 * W + 1) < N := by
  intro k n W e F b T R_pv H W_in M S d
  have hk210 : 210 ≤ k := scaleK_ge_210 hm
  have hF_le : F ≤ b + T := guvKF_le_of_slack n W e (full_params_ok k hk210).2.1
  set m := scaleM N
  set A := 3 ^ (m - 1)
  have hA100 : 100 ≤ A := (scale_params_lt_N hm).1
  have hdx_eq : outerDx k = 3 * A := by
    rw [scale_outerDx_eq]
    change 3 ^ m = 3 * A
    rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hk_le_A : k ≤ A := by
    have hk_eq : k = 3 * m + 7 := rfl
    have hlin : ∀ t, 68 ≤ t → 3 * t + 7 ≤ 3 ^ (t - 1) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; omega
    exact hlin m hm
  have h2_pow_A_ge : 10 ^ 12 * A ^ 3 ≤ 2 ^ A := poly_le_two_pow_of_ge hA100
  have h2A_big : 1000 ≤ 2 ^ A := by
    calc 1000 ≤ 2 ^ 10 := by decide
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
  -- 1. outerN k ≤ 2^(3*A), W ≤ 2^(120*A), T ≤ 120*A, 3^T ≤ 2^(121*A)
  have houterN : outerN k ≤ 2 ^ (3 * A) := by
    calc outerN k = 2 * 3 ^ k := rfl
      _ ≤ 2 * (2 ^ 2) ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) k)
      _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ 2 ^ (3 * A) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW_le : W ≤ 2 ^ (120 * A) := by
    calc W = (outerN k) ^ 40 := rfl
      _ ≤ (2 ^ (3 * A)) ^ 40 := Nat.pow_le_pow_left houterN 40
      _ = 2 ^ (120 * A) := by rw [← pow_mul]; congr 1; ring
  have hT_le : T ≤ 120 * A := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr ?_
    exact hW_le.trans (Nat.pow_le_pow_left (by decide) _)
  have h3T_le : 3 ^ T ≤ 2 ^ (121 * A) := by
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ outerN k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      exact Nat.one_le_pow _ _ this
    calc 3 ^ T ≤ 3 * W := pow_clog_three_le W hW_pos
      _ ≤ 2 ^ A * 2 ^ (120 * A) := Nat.mul_le_mul (by omega) hW_le
      _ = 2 ^ (121 * A) := by rw [← pow_add]; congr 1; ring
  -- 2. fullE k ≤ 2^A, 3^b ≤ 2^(3*A), H = 3^(b+T) ≤ 2^(124*A)
  have hP_le : fullP k ≤ 600000 * A ^ 2 := by
    unfold fullP; rw [hdx_eq]
    calc 200000 * k * (3 * A) ≤ 200000 * A * (3 * A) := by gcongr
      _ = 600000 * A ^ 2 := by ring
  have hD_le : fullD k ≤ 40000 * A := by
    unfold fullD; gcongr
  have he_le : e ≤ 2 ^ A := by
    have hc1 : Nat.clog 2 (fullP k) ≤ fullP k := clog_le_self_of_gt_one (by decide)
    have hc2 : loss45 (fullP k) (fullD k) ≤ (fullP k + 2) * fullD k + 3 :=
      clog_le_self_of_gt_one (by decide)
    have hdiv : fullP k / (fullD k + 1) ≤ fullP k := Nat.div_le_self _ _
    have hprod : (fullP k + 2) * fullD k ≤ 3 * 10 ^ 10 * A ^ 3 := by
      have hP2 : fullP k + 2 ≤ 600002 * A ^ 2 := by
        have : 1 ≤ A ^ 2 := by nlinarith
        omega
      calc (fullP k + 2) * fullD k ≤ (600002 * A ^ 2) * (40000 * A) := Nat.mul_le_mul hP2 hD_le
        _ = 24000080000 * A ^ 3 := by ring
        _ ≤ 3 * 10 ^ 10 * A ^ 3 := by gcongr; norm_num
    have hA2_le_A3 : A ^ 2 ≤ A ^ 3 := by nlinarith
    have hA_le_A3 : A ≤ A ^ 3 := by nlinarith
    have h1_le_A3 : 1 ≤ A ^ 3 := by nlinarith
    have he_def : e = Nat.clog 2 (fullP k) + 4 + (loss45 (fullP k) (fullD k) + fullD k + 3 + fullP k / (fullD k + 1)) := rfl
    have hsum : e ≤ 10 ^ 12 * A ^ 3 := by omega
    exact hsum.trans h2_pow_A_ge
  have h3b_le : 3 ^ b ≤ 2 ^ (3 * A) := by
    have hclogT : Nat.clog 2 (T + 1) ≤ T + 1 := clog_le_self_of_gt_one (by decide)
    have harg_pos : 1 ≤ 2 * T + 2 * guvEBlk W e := by unfold guvEBlk; omega
    have harg_le : 2 * T + 2 * guvEBlk W e ≤ 2 ^ (2 * A) := by
      unfold guvEBlk
      have h4A : 4 * T + 20 ≤ 2 ^ A := by
        have : 4 * T + 20 ≤ 500 * A := by omega
        exact this.trans (pow_two_mul_le_two_pow hA100 (by norm_num))
      calc 2 * T + 2 * (e + 9 + Nat.clog 2 (T + 1))
          ≤ 2 * T + 2 * (2 ^ A + 9 + (T + 1)) := by omega
        _ = 2 * 2 ^ A + (4 * T + 20) := by ring
        _ ≤ 2 * 2 ^ A + 2 ^ A := by omega
        _ = 3 * 2 ^ A := by ring
        _ ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * A) := by rw [← pow_add]; congr 1; ring
    calc 3 ^ b ≤ 3 * (2 * T + 2 * guvEBlk W e) := pow_clog_three_le _ harg_pos
      _ ≤ 2 ^ A * 2 ^ (2 * A) := Nat.mul_le_mul (by omega) harg_le
      _ = 2 ^ (3 * A) := by rw [← pow_add]; congr 1; ring
  have hH_le : H ≤ 2 ^ (124 * A) := by
    calc H = 3 ^ b * 3 ^ T := pow_add 3 b T
      _ ≤ 2 ^ (3 * A) * 2 ^ (121 * A) := Nat.mul_le_mul h3b_le h3T_le
      _ = 2 ^ (124 * A) := by rw [← pow_add]; congr 1; ring
  have h3F_le : 3 ^ F ≤ 2 ^ (124 * A) := (Nat.pow_le_pow_right (by decide) hF_le).trans hH_le
  -- 3. fullNMin k ≤ 2^(24*A), 3^R_pv ≤ 2^(25*A), W_in ≤ 2^(150*A), M ≤ 2^(130*A), S ≤ 2^(128*A)
  have hn_le : n ≤ 2 ^ (24 * A) := by
    calc n = (outerN k) ^ 7 * 2 ^ (outerDx k) := rfl
      _ ≤ (2 ^ (3 * A)) ^ 7 * 2 ^ (3 * A) := by rw [hdx_eq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left houterN 7)
      _ = 2 ^ (24 * A) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3R_le : 3 ^ R_pv ≤ 2 ^ (25 * A) := by
    have hn_pos : 1 ≤ n := by
      have h1 : 1 ≤ outerN k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      exact Nat.mul_pos (Nat.one_le_pow _ _ h1) (Nat.pow_pos (by decide))
    calc 3 ^ R_pv ≤ 3 * n := pow_clog_three_le n hn_pos
      _ ≤ 2 ^ A * 2 ^ (24 * A) := Nat.mul_le_mul (by omega) hn_le
      _ = 2 ^ (25 * A) := by rw [← pow_add]; congr 1; ring
  have hWin_le : W_in ≤ 2 ^ (150 * A) := by
    calc W_in = 2 * (3 ^ F * 3 ^ R_pv) := by unfold W_in guvInputBits; rw [pow_add]
      _ ≤ 2 ^ A * (2 ^ (124 * A) * 2 ^ (25 * A)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul h3F_le h3R_le)
      _ = 2 ^ (150 * A) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hT1_le : T + 1 ≤ 2 ^ A := by
    have : T + 1 ≤ 121 * A := by omega
    exact this.trans (pow_two_mul_le_two_pow hA100 (by norm_num))
  have hM_le : M ≤ 2 ^ (126 * A) := by
    have hpow_le : 3 ^ (b + T - F) ≤ H := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc M = 18 * (T + 1) * 3 ^ (b + T - F) := rfl
      _ ≤ 18 * 2 ^ A * 2 ^ (124 * A) := Nat.mul_le_mul (Nat.mul_le_mul_left 18 hT1_le) (hpow_le.trans hH_le)
      _ ≤ 2 ^ A * 2 ^ A * 2 ^ (124 * A) := by
          have h18 : 18 ≤ 2 ^ A := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h18)
      _ = 2 ^ (126 * A) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hS_le : S ≤ 2 ^ (125 * A) := by
    calc S = 2 * 3 ^ F + 6 * 3 ^ b := rfl
      _ ≤ 2 * 2 ^ (124 * A) + 6 * 2 ^ (124 * A) := by
          have h3bH : 3 ^ b ≤ 2 ^ (124 * A) := h3b_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
          omega
      _ = 8 * 2 ^ (124 * A) := by ring
      _ ≤ 2 ^ A * 2 ^ (124 * A) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (125 * A) := by rw [← pow_add]; congr 1; ring
  refine ⟨hF_le, ?_, ?_⟩
  · -- Memory bound: 42*H + 2*W_in + 36*(T+1)*H < N
    have hterm3 : 36 * (T + 1) * H ≤ 2 ^ (126 * A) := by
      calc 36 * (T + 1) * H ≤ 2 ^ A * 2 ^ A * 2 ^ (124 * A) := by
            have h36 : 36 ≤ 2 ^ A := by omega
            exact Nat.mul_le_mul (Nat.mul_le_mul h36 hT1_le) hH_le
        _ = 2 ^ (126 * A) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have h150 : 2 ^ (124 * A) ≤ 2 ^ (150 * A) := Nat.pow_le_pow_right (by decide) (by omega)
    have h126 : 2 ^ (126 * A) ≤ 2 ^ (150 * A) := Nat.pow_le_pow_right (by decide) (by omega)
    have htot : 42 * H + 2 * W_in + 36 * (T + 1) * H ≤ 2 ^ (151 * A) := by
      calc 42 * H + 2 * W_in + 36 * (T + 1) * H
          ≤ 42 * 2 ^ (150 * A) + 2 * 2 ^ (150 * A) + 2 ^ (150 * A) := by omega
        _ = 45 * 2 ^ (150 * A) := by ring
        _ ≤ 2 ^ A * 2 ^ (150 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (151 * A) := by rw [← pow_add]; congr 1; ring
    exact lt_of_le_of_lt htot (two_pow_mul_lt_N hm (by norm_num))
  · -- Fuel bound: all GUV costs < N
    have hd_le : d ≤ 2 ^ (125 * A) := by
      calc d ≤ 2 * 3 ^ F := Nat.sub_le _ _
        _ ≤ 2 * 2 ^ (124 * A) := Nat.mul_le_mul_left 2 h3F_le
        _ ≤ 2 ^ A * 2 ^ (124 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (125 * A) := by rw [← pow_add]; congr 1; ring
    have hcost67 : cost67 F ≤ 2 ^ (249 * A) := by
      unfold cost67
      have hsq : 3 ^ F * 3 ^ F ≤ 2 ^ (248 * A) := by
        calc 3 ^ F * 3 ^ F ≤ 2 ^ (124 * A) * 2 ^ (124 * A) := Nat.mul_le_mul h3F_le h3F_le
          _ = 2 ^ (248 * A) := by rw [← pow_add]; congr 1; ring
      have hlin : 3 ^ F ≤ 2 ^ (248 * A) := h3F_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h1 : 1 ≤ 2 ^ (248 * A) := Nat.one_le_pow _ _ (by decide)
      calc 72 * 3 ^ F * 3 ^ F + 72 * 3 ^ F + 10 + (14 * 3 ^ F + 14)
          = 72 * (3 ^ F * 3 ^ F) + 86 * 3 ^ F + 24 := by ring
        _ ≤ 72 * 2 ^ (248 * A) + 86 * 2 ^ (248 * A) + 24 * 2 ^ (248 * A) := by omega
        _ = 182 * 2 ^ (248 * A) := by ring
        _ ≤ 2 ^ A * 2 ^ (248 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (249 * A) := by rw [← pow_add]; congr 1; ring
    have hcost72 : ∀ steps, steps ≤ 2 ^ (125 * A) → cost72 F R_pv steps ≤ 2 ^ (402 * A) := by
      intro steps hst
      unfold cost72 cost71
      have hc67_11 : cost67 F + 11 ≤ 2 ^ (250 * A) := by
        have : 11 ≤ 2 ^ (249 * A) := by
          have : 11 ≤ 2 ^ A := by omega
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc cost67 F + 11 ≤ 2 ^ (249 * A) + 2 ^ (249 * A) := by omega
          _ = 2 * 2 ^ (249 * A) := by ring
          _ ≤ 2 ^ A * 2 ^ (249 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (250 * A) := by rw [← pow_add]; congr 1; ring
      have hbody : (cost67 F + 11) * 3 ^ R_pv + 8 ≤ 2 ^ (276 * A) := by
        have hmul : (cost67 F + 11) * 3 ^ R_pv ≤ 2 ^ (275 * A) := by
          calc (cost67 F + 11) * 3 ^ R_pv ≤ 2 ^ (250 * A) * 2 ^ (25 * A) := Nat.mul_le_mul hc67_11 h3R_le
            _ = 2 ^ (275 * A) := by rw [← pow_add]; congr 1; ring
        have h8 : 8 ≤ 2 ^ (275 * A) := by
          have : 8 ≤ 2 ^ A := by omega
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc (cost67 F + 11) * 3 ^ R_pv + 8 ≤ 2 * 2 ^ (275 * A) := by omega
          _ ≤ 2 ^ A * 2 ^ (275 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (276 * A) := by rw [← pow_add]; congr 1; ring
      have h71 : ((cost67 F + 11) * 3 ^ R_pv + 8) * steps + 1 ≤ 2 ^ (401 * A) + 1 := by
        have hmul : ((cost67 F + 11) * 3 ^ R_pv + 8) * steps ≤ 2 ^ (401 * A) := by
          calc ((cost67 F + 11) * 3 ^ R_pv + 8) * steps ≤ 2 ^ (276 * A) * 2 ^ (125 * A) := Nat.mul_le_mul hbody hst
            _ = 2 ^ (401 * A) := by rw [← pow_add]; congr 1; ring
        omega
      have hhorner : 3 ^ R_pv * (72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22) + 14 * 3 ^ F + 4 ≤ 2 ^ (276 * A) := by
        have hsq : 3 ^ F * 3 ^ F ≤ 2 ^ (248 * A) := by
          calc 3 ^ F * 3 ^ F ≤ 2 ^ (124 * A) * 2 ^ (124 * A) := Nat.mul_le_mul h3F_le h3F_le
            _ = 2 ^ (248 * A) := by rw [← pow_add]; congr 1; ring
        have hlin : 3 ^ F ≤ 2 ^ (248 * A) := h3F_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h1 : 1 ≤ 2 ^ (248 * A) := Nat.one_le_pow _ _ (by decide)
        have hinner : 72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22 ≤ 2 ^ (249 * A) := by
          calc 72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22
              = 72 * (3 ^ F * 3 ^ F) + 108 * 3 ^ F + 22 := by ring
            _ ≤ 72 * 2 ^ (248 * A) + 108 * 2 ^ (248 * A) + 22 * 2 ^ (248 * A) := by omega
            _ = 202 * 2 ^ (248 * A) := by ring
            _ ≤ 2 ^ A * 2 ^ (248 * A) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (249 * A) := by rw [← pow_add]; congr 1; ring
        have hm1 : 3 ^ R_pv * (72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22) ≤ 2 ^ (274 * A) := by
          calc 3 ^ R_pv * (72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22)
              ≤ 2 ^ (25 * A) * 2 ^ (249 * A) := Nat.mul_le_mul h3R_le hinner
            _ = 2 ^ (274 * A) := by rw [← pow_add]; congr 1; ring
        have hrest : 14 * 3 ^ F + 4 ≤ 2 ^ (274 * A) := by
          have : 14 * 3 ^ F + 4 ≤ 18 * 2 ^ (124 * A) := by
            have : 1 ≤ 2 ^ (124 * A) := Nat.one_le_pow _ _ (by decide)
            omega
          calc 14 * 3 ^ F + 4 ≤ 18 * 2 ^ (124 * A) := this
            _ ≤ 2 ^ A * 2 ^ (124 * A) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (125 * A) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ (274 * A) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 3 ^ R_pv * (72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22) + 14 * 3 ^ F + 4
            ≤ 2 * 2 ^ (274 * A) := by omega
          _ ≤ 2 ^ A * 2 ^ (274 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (275 * A) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (276 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have h276 : 2 ^ (276 * A) ≤ 2 ^ (401 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1_le : 1 ≤ 2 ^ (401 * A) := Nat.one_le_pow _ _ (by decide)
      calc ((cost67 F + 11) * 3 ^ R_pv + 8) * steps + 1 +
            (3 ^ R_pv * (72 * 3 ^ F * 3 ^ F + 108 * 3 ^ F + 22) + 14 * 3 ^ F + 4)
          ≤ 3 * 2 ^ (401 * A) := by omega
        _ ≤ 2 ^ A * 2 ^ (401 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (402 * A) := by rw [← pow_add]; congr 1; ring
    have hpv_le : pvCollectCost132 F R_pv d M ≤ 2 ^ (530 * A) := by
      unfold pvCollectCost132 pvCopyCost132
      have h0 := hcost72 0 (Nat.zero_le _)
      have hd := hcost72 d hd_le
      have hcp : 7 * (2 * 3 ^ F) + 3 ≤ 2 ^ (402 * A) := by
        have h1 : 1 ≤ 2 ^ (124 * A) := Nat.one_le_pow _ _ (by decide)
        calc 7 * (2 * 3 ^ F) + 3 ≤ 17 * 2 ^ (124 * A) := by omega
          _ ≤ 2 ^ A * 2 ^ (124 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (125 * A) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (402 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2 + cost72 F R_pv d + (7 * (2 * 3 ^ F) + 3) + 3 ≤ 2 ^ (403 * A) := by
        have h5 : 5 ≤ 2 ^ (402 * A) := by
          have : 5 ≤ 2 ^ A := by omega
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc 2 + cost72 F R_pv d + (7 * (2 * 3 ^ F) + 3) + 3 ≤ 3 * 2 ^ (402 * A) := by omega
          _ ≤ 2 ^ A * 2 ^ (402 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (403 * A) := by rw [← pow_add]; congr 1; ring
      have hloop : (M - 1) * (2 + cost72 F R_pv d + (7 * (2 * 3 ^ F) + 3) + 3) ≤ 2 ^ (529 * A) := by
        calc (M - 1) * (2 + cost72 F R_pv d + (7 * (2 * 3 ^ F) + 3) + 3)
            ≤ 2 ^ (126 * A) * 2 ^ (403 * A) := Nat.mul_le_mul ((Nat.sub_le _ _).trans hM_le) hstep
          _ = 2 ^ (529 * A) := by rw [← pow_add]; congr 1; ring
      have h402 : 2 ^ (402 * A) ≤ 2 ^ (529 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 1 ≤ 2 ^ (529 * A) := Nat.one_le_pow _ _ (by decide)
      calc cost72 F R_pv 0 + (7 * (2 * 3 ^ F) + 3) +
            (M - 1) * (2 + cost72 F R_pv d + (7 * (2 * 3 ^ F) + 3) + 3) + 1
          ≤ 4 * 2 ^ (529 * A) := by omega
        _ ≤ 2 ^ A * 2 ^ (529 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (530 * A) := by rw [← pow_add]; congr 1; ring
    have htw_le : towerEvalCost131 b T T ≤ 2 ^ (530 * A) := by
      unfold towerEvalCost131 towerLevelCost130 towerBlockCost119
      have hHsq : H * H ≤ 2 ^ (248 * A) := by
        calc H * H ≤ 2 ^ (124 * A) * 2 ^ (124 * A) := Nat.mul_le_mul hH_le hH_le
          _ = 2 ^ (248 * A) := by rw [← pow_add]; congr 1; ring
      have hHlin : H ≤ 2 ^ (248 * A) := hH_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h1 : 1 ≤ 2 ^ (248 * A) := Nat.one_le_pow _ _ (by decide)
      have hblk_inner : 72 * H * H + 108 * H + 22 ≤ 2 ^ (249 * A) := by
        calc 72 * H * H + 108 * H + 22 = 72 * (H * H) + 108 * H + 22 := by ring
          _ ≤ 72 * 2 ^ (248 * A) + 108 * 2 ^ (248 * A) + 22 * 2 ^ (248 * A) := by omega
          _ = 202 * 2 ^ (248 * A) := by ring
          _ ≤ 2 ^ A * 2 ^ (248 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (249 * A) := by rw [← pow_add]; congr 1; ring
      have hblk_tail : 72 * H * H + 115 * H + 26 ≤ 2 ^ (249 * A) := by
        calc 72 * H * H + 115 * H + 26 = 72 * (H * H) + 115 * H + 26 := by ring
          _ ≤ 72 * 2 ^ (248 * A) + 115 * 2 ^ (248 * A) + 26 * 2 ^ (248 * A) := by omega
          _ = 213 * 2 ^ (248 * A) := by ring
          _ ≤ 2 ^ A * 2 ^ (248 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (249 * A) := by rw [← pow_add]; congr 1; ring
      have hblk : 3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 ≤ 2 ^ (371 * A) := by
        have hm1 : 3 ^ T * (72 * H * H + 108 * H + 22) ≤ 2 ^ (370 * A) := by
          calc 3 ^ T * (72 * H * H + 108 * H + 22) ≤ 2 ^ (121 * A) * 2 ^ (249 * A) := Nat.mul_le_mul h3T_le hblk_inner
            _ = 2 ^ (370 * A) := by rw [← pow_add]; congr 1; ring
        have h249 : 2 ^ (249 * A) ≤ 2 ^ (370 * A) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26
            ≤ 2 * 2 ^ (370 * A) := by omega
          _ ≤ 2 ^ A * 2 ^ (370 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (371 * A) := by rw [← pow_add]; congr 1; ring
      have hlvl : 18 * (3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 + 5) + 14 + 8 ≤ 2 ^ (372 * A) := by
        have h1_371 : 1 ≤ 2 ^ (371 * A) := Nat.one_le_pow _ _ (by decide)
        calc 18 * (3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 + 5) + 14 + 8
            ≤ 18 * (2 ^ (371 * A) + 5 * 2 ^ (371 * A)) + 22 * 2 ^ (371 * A) := by omega
          _ = 130 * 2 ^ (371 * A) := by ring
          _ ≤ 2 ^ A * 2 ^ (371 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (372 * A) := by rw [← pow_add]; congr 1; ring
      have htot_tw : (T + 1) * (18 * (3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 + 5) + 14 + 8) + 2 ≤ 2 ^ (374 * A) := by
        have hm1 : (T + 1) * (18 * (3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 + 5) + 14 + 8) ≤ 2 ^ (373 * A) := by
          calc _ ≤ 2 ^ A * 2 ^ (372 * A) := Nat.mul_le_mul hT1_le hlvl
            _ = 2 ^ (373 * A) := by rw [← pow_add]; congr 1; ring
        have h2_le : 2 ≤ 2 ^ (373 * A) := by
          have : 2 ≤ 2 ^ A := by omega
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h3 : (T + 1) * (18 * (3 ^ T * (72 * H * H + 108 * H + 22) + 72 * H * H + 115 * H + 26 + 5) + 14 + 8) + 2 ≤ 2 * 2 ^ (373 * A) := by
          rw [two_mul]; exact Nat.add_le_add hm1 h2_le
        calc _ ≤ 2 * 2 ^ (373 * A) := h3
          _ ≤ 2 ^ A * 2 ^ (373 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (374 * A) := by rw [← pow_add]; congr 1; ring
      exact htot_tw.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h150 : 2 ^ (150 * A) ≤ 2 ^ (530 * A) := Nat.pow_le_pow_right (by decide) (by omega)
    have h125 : 2 ^ (125 * A) ≤ 2 ^ (530 * A) := Nat.pow_le_pow_right (by decide) (by omega)
    have h120 : 2 ^ (120 * A) ≤ 2 ^ (530 * A) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1_530 : 1 ≤ 2 ^ (530 * A) := Nat.one_le_pow _ _ (by decide)
    have htot_fuel :
        7 * W_in + 1 + (7 * S + 2) + pvCollectCost132 F R_pv d M + towerEvalCost131 b T T + (7 * W + 1) ≤ 2 ^ (531 * A) := by
      calc 7 * W_in + 1 + (7 * S + 2) + pvCollectCost132 F R_pv d M + towerEvalCost131 b T T + (7 * W + 1)
          ≤ 7 * 2 ^ (530 * A) + 1 * 2 ^ (530 * A) + (7 * 2 ^ (530 * A) + 2 * 2 ^ (530 * A)) +
            2 ^ (530 * A) + 2 ^ (530 * A) + (7 * 2 ^ (530 * A) + 1 * 2 ^ (530 * A)) := by omega
        _ = 27 * 2 ^ (530 * A) := by ring
        _ ≤ 2 ^ A * 2 ^ (530 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (531 * A) := by rw [← pow_add]; congr 1; ring
    exact lt_of_le_of_lt htot_fuel (two_pow_mul_lt_N hm (by norm_num))

#print axioms guvBounds133
end Erdos78CZ16

end

module

public import Mod2y134_GUVRun
public import Mod2y129_Bridge

@[expose] public section

/-! Compute all `GUVRegs134` registers (`r52..r70`, `r21=2`, `r28=0`) and the
`readout115` scale constants (`r73..r81`) from `saved129` (`r237..r242`) and
`outer117` (`r1, r2, r15`) with `r3 = 1`.
Writes only registers `18..81`, preserves `0..17` and `82..R` (including `bank129`),
and does not touch memory. Runs in `≤ 64 * N + 250` steps under `4 * N ≤ B`. -/
namespace Erdos78CZ16

def ReadoutRegs135 (N k : ℕ) (s : List ℕ) : Prop :=
  let a := k - 8
  let J := N + wx89 k + wy89 k + outerN k / 256 + wq89 k
  s.getD 73 0 = 3 ^ a ∧
  s.getD 74 0 = 3 ^ (a + 1) ∧
  s.getD 75 0 = 3 ^ k ∧
  s.getD 76 0 = 3 ^ (7 * k) ∧
  s.getD 77 0 = wx89 k ∧
  s.getD 78 0 = wy89 k ∧
  s.getD 79 0 = wq89 k ∧
  s.getD 80 0 = J ∧
  s.getD 81 0 = Nat.clog 2 (size57 k)

def guvParams1A1_135 : RAMProg :=
  .seq (progConst 21 2)
  (.seq (progConst 28 0)
  (.seq (progConst 22 3)
  (.seq (progConst 23 8)
  (.seq (progSub 24 240 23)
  (.seq (progPow 73 22 24 3)
  (.seq (progMul 74 73 22)
  (.seq (progConst 25 7)
        (progPow 26 22 25 3))))))))

def guvParams1A2_135 : RAMProg :=
  .seq (progMul 75 74 26)
  (.seq (progMul 27 75 21)
  (.seq (progConst 25 7)
  (.seq (progPow 76 75 25 3)
  (.seq (progAdd 24 241 28)
  (.seq (progPow 29 21 24 3)
  (.seq (progMul 77 21 76)
        (progMul 77 77 29)))))))

def guvParams1A_135 : RAMProg := .seq guvParams1A1_135 guvParams1A2_135

def guvParams1B1_135 : RAMProg :=
  .seq (progMul 30 27 27)
  (.seq (progMul 31 30 30)
  (.seq (progMul 32 31 31)
  (.seq (progMul 33 32 32)
  (.seq (progMul 79 33 33)
  (.seq (progMul 78 79 32)
  (.seq (progMul 34 27 30)
  (.seq (progMul 34 34 31)
        (progMul 50 34 29))))))))

def guvParams1B2_135 : RAMProg :=
  .seq (progConst 35 256)
  (.seq (progDiv 35 27 35)
  (.seq (progAdd 80 237 77)
  (.seq (progAdd 80 80 78)
  (.seq (progAdd 80 80 35)
  (.seq (progAdd 80 80 79)
  (.seq (progMul 36 2 1)
        (progClog 81 37 21 36 38 3)))))))

def guvParams1B_135 : RAMProg := .seq guvParams1B1_135 guvParams1B2_135

def guvParams2a_135 : RAMProg :=
  .seq (progConst 24 200000)
  (.seq (progMul 24 24 240)
  (.seq (progMul 24 24 241)
  (.seq (progClog 25 26 21 24 27 3)
  (.seq (progAdd 29 24 21)
  (.seq (progMul 29 29 15)
  (.seq (progAdd 29 29 22)
        (progClog 30 31 21 29 32 3)))))))

def guvParams2b_135 : RAMProg :=
  .seq (progAdd 33 15 3)
  (.seq (progDiv 34 24 33)
  (.seq (progConst 35 7)
  (.seq (progAdd 51 25 35)
  (.seq (progAdd 51 51 30)
  (.seq (progAdd 51 51 15)
        (progAdd 51 51 34))))))

def guvParams2_135 : RAMProg := .seq guvParams2a_135 guvParams2b_135

def guvParams3A_135 : RAMProg :=
  .seq (progClog 40 67 22 78 41 3)
  (.seq (progAdd 69 40 3)
  (.seq (progClog 42 43 21 69 41 3)
  (.seq (progConst 44 9)
  (.seq (progAdd 44 51 44)
  (.seq (progAdd 44 44 42)
  (.seq (progAdd 45 40 44)
  (.seq (progMul 45 45 21)
  (.seq (progClog 46 66 22 45 41 3)
  (.seq (progClog 47 63 22 50 41 3)
        (progMul 48 66 67))))))))))

def guvParams3B1_135 : RAMProg :=
  .seq (progConst 49 18)
  (.seq (progMul 49 49 69)
  (.seq (progMul 49 49 48)
  (.seq (progMul 49 49 63)
  (.seq (progClog 42 43 21 49 41 3)
  (.seq (progConst 44 5)
        (progAdd 44 51 44))))))

def guvParams3B2_135 : RAMProg :=
  .seq (progAdd 44 44 42)
  (.seq (progConst 45 36)
  (.seq (progMul 45 45 69)
  (.seq (progMul 45 45 44)
  (.seq (progAdd 45 45 3)
        (progClog 46 62 22 45 41 3)))))

def guvParams3B_135 : RAMProg := .seq guvParams3B1_135 guvParams3B2_135

def guvParams4A1_135 : RAMProg :=
  .seq (progAdd 52 239 28)
  (.seq (progAdd 53 237 77)
  (.seq (progAdd 54 53 78)
  (.seq (progMul 68 21 48)
  (.seq (progConst 30 18)
  (.seq (progMul 30 30 48)
  (.seq (progAdd 55 54 30)
        (progAdd 56 55 30)))))))

def guvParams4A2_135 : RAMProg :=
  .seq (progMul 60 21 62)
  (.seq (progMul 60 60 63)
  (.seq (progAdd 57 56 60)
  (.seq (progAdd 58 57 60)
  (.seq (progConst 31 6)
  (.seq (progMul 31 31 48)
        (progAdd 59 58 31))))))

def guvParams4A_135 : RAMProg := .seq guvParams4A1_135 guvParams4A2_135

def guvParams4B_135 : RAMProg :=
  .seq (progMul 32 21 62)
  (.seq (progConst 33 6)
  (.seq (progMul 33 33 66)
  (.seq (progAdd 61 32 33)
  (.seq (progSub 64 32 44)
  (.seq (progDiv 34 48 62)
  (.seq (progConst 35 18)
  (.seq (progMul 35 35 69)
  (.seq (progMul 35 35 34)
  (.seq (progSub 65 35 3)
        (progSub 70 78 81))))))))))

def guvParams135 : RAMProg :=
  .seq (.seq guvParams1A_135 guvParams1B_135)
  (.seq (.seq guvParams2_135 guvParams3A_135)
        (.seq guvParams3B_135 (.seq guvParams4A_135 guvParams4B_135)))

-- Numerical helper lemmas
private lemma clog_le_self_135 {b n : ℕ} (hb : 1 < b) : Nat.clog b n ≤ n := by
  refine (Nat.clog_le_iff_le_pow hb).mpr ?_
  exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) n))

private lemma pow_clog_le_135 {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) :
    b ^ Nat.clog b n ≤ b * n := by
  cases h : Nat.clog b n with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (by omega) hn
  | succ e =>
    have hlt : b ^ e < n := by
      by_contra hge
      have hle : n ≤ b ^ e := Nat.le_of_not_lt hge
      have := (Nat.clog_le_iff_le_pow hb).mpr hle; omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left b hlt.le

private lemma two_pow_mul_lt_N_135 {N c : ℕ} (hm : 68 ≤ scaleM N) (hc : c ≤ 10 ^ 10) :
    2 ^ (c * 3 ^ (scaleM N - 1)) < N := by
  set A := 3 ^ (scaleM N - 1)
  have hA100 : 100 ≤ A := (scale_params_lt_N hm).1
  have h2A : 2 ^ (2 ^ A) < N := two_pow_two_pow_lt_N hm
  have hca : c * A ≤ 2 ^ A := by
    have h1 : c * A ≤ 10 ^ 12 * A ^ 3 := by
      calc c * A ≤ 10 ^ 10 * A := Nat.mul_le_mul_right A hc
        _ ≤ 10 ^ 12 * (A * 1 * 1) := by omega
        _ ≤ 10 ^ 12 * (A * A * A) := by gcongr <;> omega
        _ = 10 ^ 12 * A ^ 3 := by ring
    exact h1.trans (poly_le_two_pow_of_ge hA100)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hca) h2A

-- Opaque existential single-step register helpers (prevents nested List.set whnf blowup)
private lemma step_const {R B d c : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (hl : s.length = R + 1) (hb : RegsBound R B s) (hc : c ≤ B) :
    ∃ t, evalRAMB R B (progConst d c) 1 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧ t.getD d 0 = c ∧
      ∀ q, q ≠ d → t.getD q 0 = s.getD q 0 :=
  ⟨s.set d c, evalRAMB_const (f := 0) hd hb, by simp [hl], regsBound_set hb d c hc,
   getD_set_eq_of_lt _ _ _ (by omega), fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)⟩

private lemma step_add {R B d a b va vb v : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb_r : b < R + 1)
    (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hva : s.getD a 0 = va) (hvb : s.getD b 0 = vb) (hv : va + vb = v) (hcap : v ≤ B) :
    ∃ t, evalRAMB R B (progAdd d a b) 1 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧ t.getD d 0 = v ∧
      ∀ q, q ≠ d → t.getD q 0 = s.getD q 0 := by
  have e := evalRAMB_add (d := d) (a := a) (b := b) (f := 0) (i := i) (m := m) hd ha hb_r hb
  rw [hva, hvb, hv] at e
  exact ⟨s.set d v, e, by simp [hl], regsBound_set hb d v hcap,
    getD_set_eq_of_lt _ _ _ (by omega), fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)⟩

private lemma step_sub {R B d a b va vb v : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb_r : b < R + 1)
    (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hva : s.getD a 0 = va) (hvb : s.getD b 0 = vb) (hv : va - vb = v) (hcap : v ≤ B) :
    ∃ t, evalRAMB R B (progSub d a b) 1 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧ t.getD d 0 = v ∧
      ∀ q, q ≠ d → t.getD q 0 = s.getD q 0 := by
  have e := evalRAMB_sub (d := d) (a := a) (b := b) (f := 0) (i := i) (m := m) hd ha hb_r hb
  rw [hva, hvb, hv] at e
  exact ⟨s.set d v, e, by simp [hl], regsBound_set hb d v hcap,
    getD_set_eq_of_lt _ _ _ (by omega), fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)⟩

private lemma step_mul {R B d a b va vb v : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb_r : b < R + 1)
    (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hva : s.getD a 0 = va) (hvb : s.getD b 0 = vb) (hv : va * vb = v) (hcap : v ≤ B) :
    ∃ t, evalRAMB R B (progMul d a b) 1 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧ t.getD d 0 = v ∧
      ∀ q, q ≠ d → t.getD q 0 = s.getD q 0 := by
  have e := evalRAMB_mul (d := d) (a := a) (b := b) (f := 0) (i := i) (m := m) hd ha hb_r hb
  rw [hva, hvb, hv] at e
  exact ⟨s.set d v, e, by simp [hl], regsBound_set hb d v hcap,
    getD_set_eq_of_lt _ _ _ (by omega), fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)⟩

private lemma step_div {R B d a b va vb v : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb_r : b < R + 1)
    (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hva : s.getD a 0 = va) (hvb : s.getD b 0 = vb) (hv : va / vb = v) (hcap : v ≤ B) :
    ∃ t, evalRAMB R B (progDiv d a b) 1 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧ t.getD d 0 = v ∧
      ∀ q, q ≠ d → t.getD q 0 = s.getD q 0 := by
  have e := evalRAMB_div (d := d) (a := a) (b := b) (f := 0) (i := i) (m := m) hd ha hb_r hb
  rw [hva, hvb, hv] at e
  exact ⟨s.set d v, e, by simp [hl], regsBound_set hb d v hcap,
    getD_set_eq_of_lt _ _ _ (by omega), fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)⟩

-- Master numerical bounds for all intermediate values in guvParams135
private structure ParamBounds135 (N : ℕ) : Prop where
  hk210 : 210 ≤ scaleK N
  hk_lt : scaleK N < N
  hdx_lt : outerDx (scaleK N) < N
  h3k_lt : 3 ^ scaleK N < N
  houterN_lt : outerN (scaleK N) < N
  h37k_lt : 3 ^ (7 * scaleK N) < N
  h2dx_lt : 2 ^ outerDx (scaleK N) < N
  hwx_lt : wx89 (scaleK N) < N
  hwy_lt : wy89 (scaleK N) < N
  hwq_lt : wq89 (scaleK N) < N
  hn_lt : fullNMin (scaleK N) < N
  hsz_lt : size57 (scaleK N) < N
  hsz_pos : 1 ≤ size57 (scaleK N)
  hP_lt : fullP (scaleK N) < N
  hP_pos : 1 ≤ fullP (scaleK N)
  hD_lt : fullD (scaleK N) < N
  hloss_arg_lt : (fullP (scaleK N) + 2) * fullD (scaleK N) + 3 < N
  hloss_pow_lt : 2 ^ loss45 (fullP (scaleK N)) (fullD (scaleK N)) < N
  he_lt : fullE (scaleK N) < N
  h3T_lt : 3 ^ guvT (wy89 (scaleK N)) < N
  hT1_pow_lt : 2 ^ Nat.clog 2 (guvT (wy89 (scaleK N)) + 1) < N
  h3b_lt : 3 ^ guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) < N
  h3R_lt : 3 ^ guvR (fullNMin (scaleK N)) < N
  hH_lt : 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))) < N
  hgap_arg_lt : 18 * (guvT (wy89 (scaleK N)) + 1) *
    3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N)) + guvR (fullNMin (scaleK N))) < N
  hgap_pow_lt : 2 ^ Nat.clog 2 (18 * (guvT (wy89 (scaleK N)) + 1) *
    3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N)) + guvR (fullNMin (scaleK N)))) < N
  hgap_lt : guvGap (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) < N
  hF_arg_lt : 36 * (guvT (wy89 (scaleK N)) + 1) *
    guvGap (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) + 1 < N
  h3F_lt : 3 ^ guvKF (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) < N
  hF_le : guvKF (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) ≤
    guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))
  hM_lt : guvM (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) < N
  hS_lt : guvSeedBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) < N
  hWin_lt : guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) < N
  hmem_lt : 42 * 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))) +
    2 * guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)) +
    36 * (guvT (wy89 (scaleK N)) + 1) * 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))) < N
  hJ_lt : N + wx89 (scaleK N) + wy89 (scaleK N) + outerN (scaleK N) / 256 + wq89 (scaleK N) < 4 * N
  hN_big : 200000 < N

set_option maxHeartbeats 800000 in
private theorem paramBounds135_of_scaleM (N : ℕ) (hm : 68 ≤ scaleM N) : ParamBounds135 N := by
  set k := scaleK N
  set m := scaleM N
  set A := 3 ^ (m - 1)
  set n := fullNMin k
  set W := wy89 k
  set e := fullE k
  set F := guvKF n W e
  set b := guvK0 W e
  set T := guvT W
  set R_pv := guvR n
  set H := 3 ^ (b + T)
  have hk210 : 210 ≤ k := scaleK_ge_210 hm
  have hsc := scale_params_lt_N hm
  have hA100 : 100 ≤ A := hsc.1
  have h2_pow_A_ge : 10 ^ 12 * A ^ 3 ≤ 2 ^ A := poly_le_two_pow_of_ge hA100
  have h2A_big : 1000 ≤ 2 ^ A :=
    le_trans (by decide : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega))
  have hdx_eq : outerDx k = 3 * A := by
    rw [scale_outerDx_eq]; change 3 ^ m = 3 * A; rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hk_le_A : k ≤ A := by
    have : ∀ t, 68 ≤ t → 3 * t + 7 ≤ 3 ^ (t - 1) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; omega
    exact this m hm
  have hN_gt : ∀ c, c ≤ 10 ^ 10 → 2 ^ (c * A) < N := fun c hc => two_pow_mul_lt_N_135 hm hc
  have houterN_le : outerN k ≤ 2 ^ (3 * A) := by
    calc outerN k = 2 * 3 ^ k := rfl
      _ ≤ 2 * (2 ^ 2) ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) k)
      _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ 2 ^ (3 * A) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW_le : W ≤ 2 ^ (120 * A) := by
    calc W = (outerN k) ^ 40 := rfl
      _ ≤ (2 ^ (3 * A)) ^ 40 := Nat.pow_le_pow_left houterN_le 40
      _ = 2 ^ (120 * A) := by rw [← pow_mul]; congr 1; ring
  have hT_le : T ≤ 120 * A :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr (hW_le.trans (Nat.pow_le_pow_left (by decide) _))
  have h3T_le : 3 ^ T ≤ 2 ^ (121 * A) := by
    have hWp : 1 ≤ W := Nat.one_le_pow _ _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    calc 3 ^ T ≤ 3 * W := pow_clog_le_135 (by decide) hWp
      _ ≤ 2 ^ A * 2 ^ (120 * A) := Nat.mul_le_mul (by omega) hW_le
      _ = 2 ^ (121 * A) := by rw [← pow_add]; congr 1; ring
  have hP_le : fullP k ≤ 600000 * A ^ 2 := by
    unfold fullP; rw [hdx_eq]
    calc 200000 * k * (3 * A) ≤ 200000 * A * (3 * A) := by gcongr
      _ = 600000 * A ^ 2 := by ring
  have hD_le : fullD k ≤ 40000 * A := by unfold fullD; gcongr
  have hA2_pos : 1 ≤ A ^ 2 := by nlinarith
  have hprod_le : (fullP k + 2) * fullD k ≤ 3 * 10 ^ 10 * A ^ 3 := by
    have hP2 : fullP k + 2 ≤ 600002 * A ^ 2 := by omega
    calc (fullP k + 2) * fullD k ≤ (600002 * A ^ 2) * (40000 * A) := Nat.mul_le_mul hP2 hD_le
      _ = 24000080000 * A ^ 3 := by ring
      _ ≤ 3 * 10 ^ 10 * A ^ 3 := by gcongr; norm_num
  have hA2_le : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hA_le : A ≤ A ^ 3 := by nlinarith
  have h1_le : 1 ≤ A ^ 3 := by nlinarith
  have hloss_arg_le : (fullP k + 2) * fullD k + 3 ≤ 2 ^ A := by
    have : (fullP k + 2) * fullD k + 3 ≤ 10 ^ 12 * A ^ 3 := by omega
    exact this.trans h2_pow_A_ge
  have he_le : e ≤ 2 ^ A := by
    have hc1 : Nat.clog 2 (fullP k) ≤ fullP k := clog_le_self_135 (by decide)
    have hc2 : loss45 (fullP k) (fullD k) ≤ (fullP k + 2) * fullD k + 3 := clog_le_self_135 (by decide)
    have hdiv : fullP k / (fullD k + 1) ≤ fullP k := Nat.div_le_self _ _
    have he_def : e = Nat.clog 2 (fullP k) + 4 + (loss45 (fullP k) (fullD k) + fullD k + 3 + fullP k / (fullD k + 1)) := rfl
    have : e ≤ 10 ^ 12 * A ^ 3 := by omega
    exact this.trans h2_pow_A_ge
  have hT1_le : T + 1 ≤ 2 ^ A := by
    have : T + 1 ≤ 10 ^ 12 * A ^ 3 := by omega
    exact this.trans h2_pow_A_ge
  have h3b_le : 3 ^ b ≤ 2 ^ (3 * A) := by
    have hcT : Nat.clog 2 (T + 1) ≤ T + 1 := clog_le_self_135 (by decide)
    have harg_pos : 1 ≤ 2 * T + 2 * guvEBlk W e := by unfold guvEBlk; omega
    have harg_le : 2 * T + 2 * guvEBlk W e ≤ 2 ^ (2 * A) := by
      have h4A : 4 * T + 20 ≤ 2 ^ A := by
        have : 4 * T + 20 ≤ 10 ^ 12 * A ^ 3 := by omega
        exact this.trans h2_pow_A_ge
      have hdef : 2 * T + 2 * guvEBlk W e = 2 * T + 2 * (e + 9 + Nat.clog 2 (T + 1)) := rfl
      rw [hdef]
      calc 2 * T + 2 * (e + 9 + Nat.clog 2 (T + 1))
          ≤ 2 * T + 2 * (2 ^ A + 9 + (T + 1)) := by omega
        _ = 2 * 2 ^ A + (4 * T + 20) := by ring
        _ ≤ 3 * 2 ^ A := by omega
        _ ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * A) := by rw [← pow_add]; exact congrArg (2 ^ ·) (by ring)
    calc 3 ^ b ≤ 3 * (2 * T + 2 * guvEBlk W e) := pow_clog_le_135 (by decide) harg_pos
      _ ≤ 2 ^ A * 2 ^ (2 * A) := Nat.mul_le_mul (by omega) harg_le
      _ = 2 ^ (3 * A) := by rw [← pow_add]; exact congrArg (2 ^ ·) (by ring)
  have hH_le : H ≤ 2 ^ (124 * A) := by
    calc H = 3 ^ b * 3 ^ T := pow_add 3 b T
      _ ≤ 2 ^ (3 * A) * 2 ^ (121 * A) := Nat.mul_le_mul h3b_le h3T_le
      _ = 2 ^ (124 * A) := by rw [← pow_add]; congr 1; ring
  have hn_le : n ≤ 2 ^ (24 * A) := by
    calc n = (outerN k) ^ 7 * 2 ^ (outerDx k) := rfl
      _ ≤ (2 ^ (3 * A)) ^ 7 * 2 ^ (3 * A) := by rw [hdx_eq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left houterN_le 7)
      _ = 2 ^ (24 * A) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3R_le : 3 ^ R_pv ≤ 2 ^ (25 * A) := by
    have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) (Nat.pow_pos (by decide))
    calc 3 ^ R_pv ≤ 3 * n := pow_clog_le_135 (by decide) hn_pos
      _ ≤ 2 ^ A * 2 ^ (24 * A) := Nat.mul_le_mul (by omega) hn_le
      _ = 2 ^ (25 * A) := by rw [← pow_add]; congr 1; ring
  have hgap_arg_le : 18 * (T + 1) * 3 ^ (b + T + R_pv) ≤ 2 ^ (151 * A) := by
    calc 18 * (T + 1) * 3 ^ (b + T + R_pv)
        = 18 * (T + 1) * (H * 3 ^ R_pv) := by rw [pow_add]
      _ ≤ 2 ^ A * 2 ^ A * (2 ^ (124 * A) * 2 ^ (25 * A)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hT1_le) (Nat.mul_le_mul hH_le h3R_le)
      _ = 2 ^ (151 * A) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hgap_le : guvGap n W e ≤ 2 * 2 ^ A := by
    have hc : Nat.clog 2 (18 * (T + 1) * 3 ^ (b + T + R_pv)) ≤ 151 * A :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hgap_arg_le
    have h151 : 151 * A + 5 ≤ 2 ^ A := by
      have : 151 * A + 5 ≤ 10 ^ 12 * A ^ 3 := by omega
      exact this.trans h2_pow_A_ge
    change e + 5 + Nat.clog 2 (18 * (T + 1) * 3 ^ (b + T + R_pv)) ≤ 2 * 2 ^ A
    omega
  have hF_arg_le : 36 * (T + 1) * guvGap n W e + 1 ≤ 2 ^ (4 * A) := by
    have hm1 : 36 * (T + 1) * guvGap n W e ≤ 2 ^ A * 2 ^ A * (2 * 2 ^ A) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hT1_le) hgap_le
    have h2 : 2 ^ A * 2 ^ A * (2 * 2 ^ A) + 1 ≤ 2 ^ (4 * A) := by
      have : 2 ^ A * 2 ^ A * (2 * 2 ^ A) = 2 * 2 ^ (3 * A) := by
        rw [show 2 ^ (3 * A) = 2 ^ A * 2 ^ A * 2 ^ A by rw [← pow_add, ← pow_add]; congr 1; ring]; ring
      rw [this]
      have h1 : 1 ≤ 2 ^ (3 * A) := Nat.one_le_pow _ _ (by decide)
      calc 2 * 2 ^ (3 * A) + 1 ≤ 3 * 2 ^ (3 * A) := by omega
        _ ≤ 2 ^ A * 2 ^ (3 * A) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (4 * A) := by rw [← pow_add]; congr 1; ring
    omega
  obtain ⟨hF_le0, hmem_lt0, _⟩ := guvBounds133 N hm
  have hF_le : F ≤ b + T := hF_le0
  have hmem_lt : 42 * H + 2 * guvInputBits n W e + 36 * (T + 1) * H < N := hmem_lt0
  have h3F_le : 3 ^ F ≤ H := Nat.pow_le_pow_right (by decide) hF_le
  have hsz_pos : 1 ≤ size57 k := by
    have hp : 1 ≤ explicitPrime (fullP k) := (explicitPrime_spec _).1.pos
    have hc : 1 ≤ count57 k := by
      have hgap : gap45 (fullP k) (fullD k) ≤ fullP k := (full_params_ok k hk210).2.2.2.2.1
      have hlt : loss45 (fullP k) (fullD k) + 3 ≤ gap45 (fullP k) (fullD k) := by
        change loss45 (fullP k) (fullD k) + 3 ≤ loss45 (fullP k) (fullD k) + fullD k + 3 + fullP k / (fullD k + 1)
        exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 3) (Nat.le_add_right _ _)
      have hle : loss45 (fullP k) (fullD k) + 3 ≤ fullP k := hlt.trans hgap
      unfold count57; omega
    exact Nat.mul_pos hc hp
  have hsz_lt : size57 k < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hsc.2.2.2.2.1
  have hP_pos : 1 ≤ fullP k := by
    unfold fullP; rw [hdx_eq]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have h1A_lt : 2 ^ A < N := by simpa using hN_gt 1 (by norm_num)
  have h2A_lt : 2 ^ (2 * A) < N := hN_gt 2 (by norm_num)
  have h3A_lt : 2 ^ (3 * A) < N := hN_gt 3 (by norm_num)
  have h4A_lt : 2 ^ (4 * A) < N := hN_gt 4 (by norm_num)
  have h3k_le_o : 3 ^ k ≤ outerN k := by change 3 ^ k ≤ 2 * 3 ^ k; omega
  have h3k_lt : 3 ^ k < N := lt_of_le_of_lt (h3k_le_o.trans houterN_le) h3A_lt
  have h37k_lt : 3 ^ (7 * k) < N := by
    have h1 : 3 ^ (7 * k) ≤ (outerN k) ^ 7 := by
      rw [show 7 * k = k * 7 by ring, pow_mul]; exact Nat.pow_le_pow_left h3k_le_o 7
    have h2 : (outerN k) ^ 7 ≤ 2 ^ (21 * A) := by
      calc (outerN k) ^ 7 ≤ (2 ^ (3 * A)) ^ 7 := Nat.pow_le_pow_left houterN_le 7
        _ = 2 ^ (21 * A) := by rw [← pow_mul]; congr 1; ring
    exact lt_of_le_of_lt (h1.trans h2) (hN_gt 21 (by norm_num))
  have h2dx_lt : 2 ^ outerDx k < N := by rw [hdx_eq]; exact h3A_lt
  have hwq_lt : wq89 k < N := by
    have : wq89 k ≤ wy89 k := Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)
    exact lt_of_le_of_lt this hsc.2.2.1
  have hWin_lt : guvInputBits n W e < N := by omega
  have hM_lt : guvM n W e < N := by
    have h1 : guvM n W e ≤ 36 * (T + 1) * H := by
      have hpow : 3 ^ (b + T - F) ≤ H := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      change 18 * (T + 1) * 3 ^ (b + T - F) ≤ 36 * (T + 1) * H
      calc 18 * (T + 1) * 3 ^ (b + T - F) ≤ 18 * (T + 1) * H := Nat.mul_le_mul_left _ hpow
        _ ≤ 36 * (T + 1) * H := Nat.mul_le_mul_right H (by omega)
    omega
  have hS_lt : guvSeedBits n W e < N := by
    have h3b_le_H : 3 ^ b ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
    change 2 * 3 ^ F + 6 * 3 ^ b < N; omega
  have hN_big : 200000 < N := lt_trans (by decide : 200000 < 2 ^ 100)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hA100) h1A_lt)
  have hJ_lt : N + wx89 k + wy89 k + outerN k / 256 + wq89 k < 4 * N := by
    have hwx_N : wx89 k < N := hsc.2.1
    have hwy_N : wy89 k < N := hsc.2.2.1
    have ho_N : outerN k / 256 < N := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt houterN_le h3A_lt)
    have htot : wx89 k + wy89 k + outerN k / 256 + wq89 k < 3 * N := by
      have hwx_le : wx89 k ≤ 2 ^ (26 * A) := by
        have h37 : 3 ^ (7 * k) ≤ 2 ^ (21 * A) := by
          calc 3 ^ (7 * k) = (3 ^ k) ^ 7 := by rw [show 7 * k = k * 7 by ring, pow_mul]
            _ ≤ (outerN k) ^ 7 := Nat.pow_le_pow_left h3k_le_o 7
            _ ≤ (2 ^ (3 * A)) ^ 7 := Nat.pow_le_pow_left houterN_le 7
            _ = 2 ^ (21 * A) := by rw [← pow_mul]; congr 1; ring
        change 2 * 3 ^ (7 * k) * 2 ^ outerDx k ≤ 2 ^ (26 * A)
        rw [hdx_eq]
        calc 2 * 3 ^ (7 * k) * 2 ^ (3 * A)
            ≤ 2 ^ A * 2 ^ (21 * A) * 2 ^ (3 * A) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) h37) le_rfl
          _ = 2 ^ (25 * A) := by rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (26 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have h26_120 : 2 ^ (26 * A) ≤ 2 ^ (120 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3_120 : 2 ^ (3 * A) ≤ 2 ^ (120 * A) := Nat.pow_le_pow_right (by decide) (by omega)
      have ho_le : outerN k / 256 ≤ 2 ^ (120 * A) := (Nat.div_le_self _ _).trans (houterN_le.trans h3_120)
      have hq_le : wq89 k ≤ 2 ^ (120 * A) :=
        (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)).trans hW_le
      have h4_le : 4 * 2 ^ (120 * A) ≤ 2 ^ (121 * A) := by
        calc 4 * 2 ^ (120 * A) ≤ 2 ^ A * 2 ^ (120 * A) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (121 * A) := by rw [← pow_add]; congr 1; ring
      have h4_lt : 4 * 2 ^ (120 * A) < N := lt_of_le_of_lt h4_le (hN_gt 121 (by norm_num))
      omega
    omega
  exact ⟨hk210, lt_of_le_of_lt (hk_le_A.trans (by omega)) h1A_lt,
    by rw [hdx_eq]; exact lt_of_le_of_lt (by omega : 3 * A ≤ 2 ^ A) h1A_lt,
    h3k_lt, lt_of_le_of_lt houterN_le h3A_lt, h37k_lt, h2dx_lt,
    hsc.2.1, hsc.2.2.1, hwq_lt,
    lt_of_le_of_lt hn_le (hN_gt 24 (by norm_num)),
    hsz_lt, hsz_pos,
    lt_of_le_of_lt (hP_le.trans (by omega : 600000 * A ^ 2 ≤ 10 ^ 12 * A ^ 3) |>.trans h2_pow_A_ge) h1A_lt,
    hP_pos,
    lt_of_le_of_lt (hD_le.trans (by omega : 40000 * A ≤ 10 ^ 12 * A ^ 3) |>.trans h2_pow_A_ge) h1A_lt,
    lt_of_le_of_lt hloss_arg_le h1A_lt,
    lt_of_le_of_lt ((pow_clog_le_135 (by decide) (by omega)).trans (by
      calc 2 * ((fullP k + 2) * fullD k + 3) ≤ 2 * 2 ^ A := Nat.mul_le_mul_left 2 hloss_arg_le
        _ ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * A) := by rw [← pow_add]; congr 1; ring)) h2A_lt,
    lt_of_le_of_lt he_le h1A_lt,
    lt_of_le_of_lt h3T_le (hN_gt 121 (by norm_num)),
    lt_of_le_of_lt ((pow_clog_le_135 (by decide) (by omega)).trans (by
      calc 2 * (T + 1) ≤ 2 * 2 ^ A := Nat.mul_le_mul_left 2 hT1_le
        _ ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * A) := by rw [← pow_add]; congr 1; ring)) h2A_lt,
    lt_of_le_of_lt h3b_le h3A_lt,
    lt_of_le_of_lt h3R_le (hN_gt 25 (by norm_num)),
    lt_of_le_of_lt hH_le (hN_gt 124 (by norm_num)),
    lt_of_le_of_lt hgap_arg_le (hN_gt 151 (by norm_num)),
    lt_of_le_of_lt ((pow_clog_le_135 (by decide) (by
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide)))).trans (by
      calc 2 * (18 * (T + 1) * 3 ^ (b + T + R_pv))
          ≤ 2 ^ A * 2 ^ (151 * A) := Nat.mul_le_mul (by omega) hgap_arg_le
        _ = 2 ^ (152 * A) := by rw [← pow_add]; congr 1; ring)) (hN_gt 152 (by norm_num)),
    lt_of_le_of_lt (hgap_le.trans (by
      calc 2 * 2 ^ A ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * A) := by rw [← pow_add]; congr 1; ring)) h2A_lt,
    lt_of_le_of_lt hF_arg_le h4A_lt,
    lt_of_le_of_lt (h3F_le.trans hH_le) (hN_gt 124 (by norm_num)),
    hF_le, hM_lt, hS_lt, hWin_lt, hmem_lt, hJ_lt, hN_big⟩

-- Stage 1A1 spec (9 steps)
private theorem guvParams1A1_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h240 : s.getD 240 0 = scaleK N) :
    let k := scaleK N
    ∃ rem t, evalRAMB R B guvParams1A1_135 (4 * N + 40) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 21 0 = 2 ∧ t.getD 22 0 = 3 ∧ t.getD 28 0 = 0 ∧
      t.getD 26 0 = 3 ^ 7 ∧ t.getD 73 0 = 3 ^ (k - 8) ∧ t.getD 74 0 = 3 ^ (k - 8 + 1) := by
  intro k
  have pb := paramBounds135_of_scaleM N hm
  have hk210 : 210 ≤ k := pb.hk210
  have hk_lt : k < N := pb.hk_lt
  have h3k_lt : 3 ^ k < N := pb.h3k_lt
  have hN_big : 200000 < N := pb.hN_big
  obtain ⟨s1, e1, l1, b1, r1_21, k1⟩ := step_const (d := 21) (c := 2) (i := i) (m := m) (by omega) hl hb (by omega)
  obtain ⟨s2, e2, l2, b2, r2_28, k2⟩ := step_const (d := 28) (c := 0) (i := i) (m := m) (by omega) l1 b1 (by omega)
  obtain ⟨s3, e3, l3, b3, r3_22, k3⟩ := step_const (d := 22) (c := 3) (i := i) (m := m) (by omega) l2 b2 (by omega)
  obtain ⟨s4, e4, l4, b4, r4_23, k4⟩ := step_const (d := 23) (c := 8) (i := i) (m := m) (by omega) l3 b3 (by omega)
  have ks4 : ∀ q, q ≠ 21 → q ≠ 28 → q ≠ 22 → q ≠ 23 → s4.getD q 0 = s.getD q 0 := fun q h1 h2 h3' h4 =>
    (k4 q h4).trans ((k3 q h3').trans ((k2 q h2).trans (k1 q h1)))
  obtain ⟨s5, e5, l5, b5, r5_24, k5⟩ := step_sub (d := 24) (a := 240) (b := 23) (va := k) (vb := 8) (v := k - 8)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    ((ks4 240 (by decide) (by decide) (by decide) (by decide)).trans h240) r4_23 rfl (by omega)
  have hs5_21 : s5.getD 21 0 = 2 := (k5 21 (by decide)).trans ((k4 21 (by decide)).trans ((k3 21 (by decide)).trans ((k2 21 (by decide)).trans r1_21)))
  have hs5_28 : s5.getD 28 0 = 0 := (k5 28 (by decide)).trans ((k4 28 (by decide)).trans ((k3 28 (by decide)).trans r2_28))
  have hs5_22 : s5.getD 22 0 = 3 := (k5 22 (by decide)).trans ((k4 22 (by decide)).trans r3_22)
  have hs5_3 : s5.getD 3 0 = 1 := (k5 3 (by decide)).trans ((ks4 3 (by decide) (by decide) (by decide) (by decide)).trans h3)
  have h3a_le : 3 ^ (k - 8) ≤ B :=
    le_trans (show 3 ^ (k - 8) ≤ 3 ^ k from Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
  obtain ⟨_, s6, e6, _, l6, b6, r6_73, _, k6⟩ := progPow_spec R B 73 22 24 3
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 73 ∧ q ≠ 24) (by simp) (by simp) 3 (k - 8) (4 * (k - 8) + 2) i s5 m l5 b5
    (fun j hj => (Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans h3a_le)
    hs5_22 r5_24 hs5_3 le_rfl
  have h3a1_le : 3 ^ (k - 8 + 1) ≤ B :=
    le_trans (show 3 ^ (k - 8 + 1) ≤ 3 ^ k from Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
  obtain ⟨s7, e7, l7, b7, r7_74, k7⟩ := step_mul (d := 74) (a := 73) (b := 22) (va := 3 ^ (k - 8)) (vb := 3) (v := 3 ^ (k - 8 + 1))
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6 r6_73 ((k6 22 (by decide)).trans hs5_22) (pow_succ 3 (k - 8)).symm h3a1_le
  obtain ⟨s8, e8, l8, b8, r8_25, k8⟩ := step_const (d := 25) (c := 7) (i := i) (m := m) (by omega) l7 b7 (by omega)
  obtain ⟨_, s9, e9, _, l9, b9, r9_26, _, k9⟩ := progPow_spec R B 26 22 25 3
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 26 ∧ q ≠ 25) (by simp) (by simp) 3 7 30 i s8 m l8 b8
    (fun j hj => (Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans (by omega))
    ((k8 22 (by decide)).trans ((k7 22 (by decide)).trans ((k6 22 (by decide)).trans hs5_22))) r8_25
    ((k8 3 (by decide)).trans ((k7 3 (by decide)).trans ((k6 3 (by decide)).trans hs5_3))) (by decide)
  have ks9_5 : ∀ q, q ≠ 73 → q ≠ 24 → q ≠ 74 → q ≠ 25 → q ≠ 26 → s9.getD q 0 = s5.getD q 0 :=
    fun q h1 h2 h3' h4 h5 => (k9 q ⟨h5, h4⟩).trans ((k8 q h4).trans ((k7 q h3').trans (k6 q ⟨h1, h2⟩)))
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 e9)))))))
  refine ⟨_, s9, budget50 hseq (by omega), l9, b9, ?_,
    (ks9_5 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5_21,
    (ks9_5 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5_22,
    (ks9_5 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5_28,
    r9_26, (k9 73 (by decide)).trans ((k8 73 (by decide)).trans ((k7 73 (by decide)).trans r6_73)),
    (k9 74 (by decide)).trans ((k8 74 (by decide)).trans r7_74)⟩
  intro q hq
  exact (ks9_5 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    ((k5 q (by omega)).trans (ks4 q (by omega) (by omega) (by omega) (by omega)))

-- Stage 1A2 spec (8 steps)
private theorem guvParams1A2_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2) (h28 : s.getD 28 0 = 0)
    (h26 : s.getD 26 0 = 3 ^ 7) (h74 : s.getD 74 0 = 3 ^ (scaleK N - 8 + 1))
    (h241 : s.getD 241 0 = outerDx (scaleK N)) :
    let k := scaleK N
    ∃ rem t, evalRAMB R B guvParams1A2_135 (4 * N + 40) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 24 ∨ q = 28 ∨ q = 73 ∨ q = 74 ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 27 0 = outerN k ∧ t.getD 29 0 = 2 ^ outerDx k ∧
      t.getD 75 0 = 3 ^ k ∧ t.getD 76 0 = 3 ^ (7 * k) ∧ t.getD 77 0 = wx89 k := by
  intro k
  have pb := paramBounds135_of_scaleM N hm
  have hk210 : 210 ≤ k := pb.hk210
  have hdx_lt : outerDx k < N := pb.hdx_lt
  have h3k_lt : 3 ^ k < N := pb.h3k_lt
  have houterN_lt : outerN k < N := pb.houterN_lt
  have h37k_lt : 3 ^ (7 * k) < N := pb.h37k_lt
  have h2dx_lt : 2 ^ outerDx k < N := pb.h2dx_lt
  have hwx_lt : wx89 k < N := pb.hwx_lt
  have hN_big : 200000 < N := pb.hN_big
  obtain ⟨s1, e1, l1, b1, r1_75, k1⟩ := step_mul (d := 75) (a := 74) (b := 26)
    (va := 3 ^ (k - 8 + 1)) (vb := 3 ^ 7) (v := 3 ^ k) (i := i) (m := m) (by omega) (by omega) (by omega)
    hl hb h74 h26 (by rw [← pow_add]; exact congrArg (3 ^ ·) (by omega)) (by omega)
  obtain ⟨s2, e2, l2, b2, r2_27, k2⟩ := step_mul (d := 27) (a := 75) (b := 21)
    (va := 3 ^ k) (vb := 2) (v := outerN k) (i := i) (m := m) (by omega) (by omega) (by omega)
    l1 b1 r1_75 ((k1 21 (by decide)).trans h21) (by unfold outerN; ring) (by omega)
  obtain ⟨s3, e3, l3, b3, r3_25, k3⟩ := step_const (d := 25) (c := 7) (i := i) (m := m) (by omega) l2 b2 (by omega)
  have h37k_eq : (3 ^ k) ^ 7 = 3 ^ (7 * k) := by rw [← pow_mul]; exact congrArg (3 ^ ·) (by ring)
  obtain ⟨_, s4, e4, _, l4, b4, r4_76, _, k4⟩ := progPow_spec R B 76 75 25 3
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 76 ∧ q ≠ 25) (by simp) (by simp) (3 ^ k) 7 30 i s3 m l3 b3
    (fun j hj => (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hj).trans (by rw [h37k_eq]; omega))
    ((k3 75 (by decide)).trans ((k2 75 (by decide)).trans r1_75)) r3_25
    ((k3 3 (by decide)).trans ((k2 3 (by decide)).trans ((k1 3 (by decide)).trans h3))) (by decide)
  rw [h37k_eq] at r4_76
  have ks4 : ∀ q, q ≠ 75 → q ≠ 27 → q ≠ 25 → q ≠ 76 → s4.getD q 0 = s.getD q 0 := fun q h1' h2' h3' h4' =>
    (k4 q ⟨h4', h3'⟩).trans ((k3 q h3').trans ((k2 q h2').trans (k1 q h1')))
  obtain ⟨s5, e5, l5, b5, r5_24, k5⟩ := step_add (d := 24) (a := 241) (b := 28)
    (va := outerDx k) (vb := 0) (v := outerDx k) (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    ((ks4 241 (by decide) (by decide) (by decide) (by decide)).trans h241)
    ((ks4 28 (by decide) (by decide) (by decide) (by decide)).trans h28) (Nat.add_zero _) (by omega)
  obtain ⟨_, s6, e6, _, l6, b6, r6_29, _, k6⟩ := progPow_spec R B 29 21 24 3
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 29 ∧ q ≠ 24) (by simp) (by simp) 2 (outerDx k) (4 * outerDx k + 2) i s5 m l5 b5
    (fun j hj => (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (by omega))
    ((k5 21 (by decide)).trans ((ks4 21 (by decide) (by decide) (by decide) (by decide)).trans h21)) r5_24
    ((k5 3 (by decide)).trans ((ks4 3 (by decide) (by decide) (by decide) (by decide)).trans h3)) le_rfl
  have hwf_le : 2 * 3 ^ (7 * k) ≤ B := by
    have : 2 * 3 ^ (7 * k) ≤ wx89 k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  obtain ⟨s7, e7, l7, b7, r7_77, k7⟩ := step_mul (d := 77) (a := 21) (b := 76)
    (va := 2) (vb := 3 ^ (7 * k)) (v := 2 * 3 ^ (7 * k)) (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((k6 21 (by decide)).trans ((k5 21 (by decide)).trans ((ks4 21 (by decide) (by decide) (by decide) (by decide)).trans h21)))
    ((k6 76 (by decide)).trans ((k5 76 (by decide)).trans r4_76)) rfl hwf_le
  obtain ⟨s8, e8, l8, b8, r8_77, k8⟩ := step_mul (d := 77) (a := 77) (b := 29)
    (va := 2 * 3 ^ (7 * k)) (vb := 2 ^ outerDx k) (v := wx89 k) (i := i) (m := m) (by omega) (by omega) (by omega) l7 b7
    r7_77 ((k7 29 (by decide)).trans r6_29) rfl (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8))))))
  have ks8_4 : ∀ q, q ≠ 77 → q ≠ 29 → q ≠ 24 → s8.getD q 0 = s4.getD q 0 := fun q h1' h2' h3' =>
    (k8 q h1').trans ((k7 q h1').trans ((k6 q ⟨h2', h3'⟩).trans (k5 q h3')))
  refine ⟨_, s8, budget50 hseq (by omega), l8, b8, ?_,
    (ks8_4 27 (by decide) (by decide) (by decide)).trans ((k4 27 (by decide)).trans ((k3 27 (by decide)).trans r2_27)),
    (k8 29 (by decide)).trans ((k7 29 (by decide)).trans r6_29),
    (ks8_4 75 (by decide) (by decide) (by decide)).trans ((k4 75 (by decide)).trans ((k3 75 (by decide)).trans ((k2 75 (by decide)).trans r1_75))),
    (ks8_4 76 (by decide) (by decide) (by decide)).trans r4_76, r8_77⟩
  intro q hq
  exact (ks8_4 q (by omega) (by omega) (by omega)).trans (ks4 q (by omega) (by omega) (by omega) (by omega))

private theorem guvParams1A_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h240 : s.getD 240 0 = scaleK N) (h241 : s.getD 241 0 = outerDx (scaleK N)) :
    let k := scaleK N
    ∃ rem t, evalRAMB R B guvParams1A_135 (8 * N + 80) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 21 0 = 2 ∧ t.getD 22 0 = 3 ∧ t.getD 28 0 = 0 ∧
      t.getD 27 0 = outerN k ∧ t.getD 29 0 = 2 ^ outerDx k ∧
      t.getD 73 0 = 3 ^ (k - 8) ∧ t.getD 74 0 = 3 ^ (k - 8 + 1) ∧
      t.getD 75 0 = 3 ^ k ∧ t.getD 76 0 = 3 ^ (7 * k) ∧ t.getD 77 0 = wx89 k := by
  intro k
  obtain ⟨_, s1, e1, l1, b1, k1, r1_21, r1_22, r1_28, r1_26, r1_73, r1_74⟩ :=
    guvParams1A1_135_spec R B N hm i s m hR hl hb hB h3 h240
  obtain ⟨_, s2, e2, l2, b2, k2, r2_27, r2_29, r2_75, r2_76, r2_77⟩ :=
    guvParams1A2_135_spec R B N hm i s1 m hR l1 b1 hB ((k1 3 (by omega)).trans h3)
      r1_21 r1_28 r1_26 r1_74 ((k1 241 (by omega)).trans h241)
  refine ⟨_, s2, budget50 (seq50 e1 e2) (by omega), l2, b2,
    fun q hq => (k2 q (by omega)).trans (k1 q hq),
    (k2 21 (by omega)).trans r1_21, (k2 22 (by omega)).trans r1_22, (k2 28 (by omega)).trans r1_28,
    r2_27, r2_29, (k2 73 (by omega)).trans r1_73, (k2 74 (by omega)).trans r1_74, r2_75, r2_76, r2_77⟩

-- Stage 1B1 spec (9 steps)
private theorem guvParams1B1_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h27 : s.getD 27 0 = outerN (scaleK N)) (h29 : s.getD 29 0 = 2 ^ outerDx (scaleK N)) :
    let k := scaleK N
    ∃ t, evalRAMB R B guvParams1B1_135 9 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 30 ∨ (34 < q ∧ q ≠ 50 ∧ q < 78) ∨ 79 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 50 0 = fullNMin k ∧ t.getD 78 0 = wy89 k ∧ t.getD 79 0 = wq89 k := by
  intro k
  have pb := paramBounds135_of_scaleM N hm
  set o := outerN k
  have hwy_lt : wy89 k < N := pb.hwy_lt
  have hn_lt : fullNMin k < N := pb.hn_lt
  have ho_pos : 1 ≤ o := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hpow_le : ∀ e ≤ 40, o ^ e ≤ B := fun e he =>
    le_trans (Nat.pow_le_pow_right ho_pos he) (by change wy89 k ≤ B; omega)
  obtain ⟨s1, e1, l1, b1, r1_30, k1⟩ := step_mul (d := 30) (a := 27) (b := 27) (va := o) (vb := o) (v := o ^ 2)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h27 h27 (sq o).symm (hpow_le 2 (by decide))
  obtain ⟨s2, e2, l2, b2, r2_31, k2⟩ := step_mul (d := 31) (a := 30) (b := 30) (va := o ^ 2) (vb := o ^ 2) (v := o ^ 4)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 r1_30 r1_30 (by ring) (hpow_le 4 (by decide))
  obtain ⟨s3, e3, l3, b3, r3_32, k3⟩ := step_mul (d := 32) (a := 31) (b := 31) (va := o ^ 4) (vb := o ^ 4) (v := o ^ 8)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_31 r2_31 (by ring) (hpow_le 8 (by decide))
  obtain ⟨s4, e4, l4, b4, r4_33, k4⟩ := step_mul (d := 33) (a := 32) (b := 32) (va := o ^ 8) (vb := o ^ 8) (v := o ^ 16)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 r3_32 r3_32 (by ring) (hpow_le 16 (by decide))
  obtain ⟨s5, e5, l5, b5, r5_79, k5⟩ := step_mul (d := 79) (a := 33) (b := 33) (va := o ^ 16) (vb := o ^ 16) (v := wq89 k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4 r4_33 r4_33 (by change o ^ 16 * o ^ 16 = o ^ 32; ring) (hpow_le 32 (by decide))
  obtain ⟨s6, e6, l6, b6, r6_78, k6⟩ := step_mul (d := 78) (a := 79) (b := 32) (va := wq89 k) (vb := o ^ 8) (v := wy89 k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_79 ((k5 32 (by decide)).trans ((k4 32 (by decide)).trans r3_32))
    (by change o ^ 32 * o ^ 8 = o ^ 40; ring) (by omega)
  have ks6 : ∀ q, q ≠ 30 → q ≠ 31 → q ≠ 32 → q ≠ 33 → q ≠ 79 → q ≠ 78 → s6.getD q 0 = s.getD q 0 :=
    fun q h1' h2' h3' h4' h5' h6' =>
      (k6 q h6').trans ((k5 q h5').trans ((k4 q h4').trans ((k3 q h3').trans ((k2 q h2').trans (k1 q h1')))))
  obtain ⟨s7, e7, l7, b7, r7_34, k7⟩ := step_mul (d := 34) (a := 27) (b := 30) (va := o) (vb := o ^ 2) (v := o ^ 3)
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((ks6 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
    ((k6 30 (by decide)).trans ((k5 30 (by decide)).trans ((k4 30 (by decide)).trans ((k3 30 (by decide)).trans ((k2 30 (by decide)).trans r1_30)))))
    (by ring) (hpow_le 3 (by decide))
  obtain ⟨s8, e8, l8, b8, r8_34, k8⟩ := step_mul (d := 34) (a := 34) (b := 31) (va := o ^ 3) (vb := o ^ 4) (v := o ^ 7)
    (i := i) (m := m) (by omega) (by omega) (by omega) l7 b7 r7_34
    ((k7 31 (by decide)).trans ((k6 31 (by decide)).trans ((k5 31 (by decide)).trans ((k4 31 (by decide)).trans ((k3 31 (by decide)).trans r2_31)))))
    (by ring) (hpow_le 7 (by decide))
  obtain ⟨s9, e9, l9, b9, r9_50, k9⟩ := step_mul (d := 50) (a := 34) (b := 29) (va := o ^ 7) (vb := 2 ^ outerDx k) (v := fullNMin k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l8 b8 r8_34
    ((k8 29 (by decide)).trans ((k7 29 (by decide)).trans ((ks6 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h29)))
    rfl (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 e9)))))))
  refine ⟨s9, hseq, l9, b9, ?_, r9_50,
    (k9 78 (by decide)).trans ((k8 78 (by decide)).trans ((k7 78 (by decide)).trans r6_78)),
    (k9 79 (by decide)).trans ((k8 79 (by decide)).trans ((k7 79 (by decide)).trans ((k6 79 (by decide)).trans r5_79)))⟩
  intro q hq
  exact (k9 q (by omega)).trans ((k8 q (by omega)).trans ((k7 q (by omega)).trans
    (ks6 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))

-- Stage 1B2 spec (8 steps)
private theorem guvParams1B2_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h1 : s.getD 1 0 = explicitPrime (fullP (scaleK N)))
    (h2 : s.getD 2 0 = count57 (scaleK N))
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h27 : s.getD 27 0 = outerN (scaleK N)) (h77 : s.getD 77 0 = wx89 (scaleK N))
    (h78 : s.getD 78 0 = wy89 (scaleK N)) (h79 : s.getD 79 0 = wq89 (scaleK N))
    (h237 : s.getD 237 0 = N) :
    let k := scaleK N
    let J := N + wx89 k + wy89 k + outerN k / 256 + wq89 k
    ∃ rem t, evalRAMB R B guvParams1B2_135 (6 * N + 16) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 35 ∨ (38 < q ∧ q < 80) ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 80 0 = J ∧ t.getD 81 0 = Nat.clog 2 (size57 k) := by
  intro k J
  have pb := paramBounds135_of_scaleM N hm
  set o := outerN k
  have houterN_lt : o < N := pb.houterN_lt
  have hsz_lt : size57 k < N := pb.hsz_lt
  have hsz_pos : 1 ≤ size57 k := pb.hsz_pos
  have hJ_lt : J < 4 * N := pb.hJ_lt
  have hN_big : 200000 < N := pb.hN_big
  obtain ⟨s1, e1, l1, b1, r1_35, k1⟩ := step_const (d := 35) (c := 256) (i := i) (m := m) (by omega) hl hb (by omega)
  obtain ⟨s2, e2, l2, b2, r2_35, k2⟩ := step_div (d := 35) (a := 27) (b := 35) (va := o) (vb := 256) (v := o / 256)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 ((k1 27 (by decide)).trans h27)
    r1_35 rfl (by have := Nat.div_le_self o 256; omega)
  obtain ⟨s3, e3, l3, b3, r3_80, k3⟩ := step_add (d := 80) (a := 237) (b := 77) (va := N) (vb := wx89 k) (v := N + wx89 k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2
    ((k2 237 (by decide)).trans ((k1 237 (by decide)).trans h237))
    ((k2 77 (by decide)).trans ((k1 77 (by decide)).trans h77)) rfl (by dsimp only [J] at hJ_lt; omega)
  obtain ⟨s4, e4, l4, b4, r4_80, k4⟩ := step_add (d := 80) (a := 80) (b := 78) (va := N + wx89 k) (vb := wy89 k) (v := N + wx89 k + wy89 k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 r3_80
    ((k3 78 (by decide)).trans ((k2 78 (by decide)).trans ((k1 78 (by decide)).trans h78))) rfl (by dsimp only [J] at hJ_lt; omega)
  obtain ⟨s5, e5, l5, b5, r5_80, k5⟩ := step_add (d := 80) (a := 80) (b := 35) (va := N + wx89 k + wy89 k) (vb := o / 256) (v := N + wx89 k + wy89 k + o / 256)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4 r4_80
    ((k4 35 (by decide)).trans ((k3 35 (by decide)).trans r2_35)) rfl (by dsimp only [J] at hJ_lt; omega)
  obtain ⟨s6, e6, l6, b6, r6_80, k6⟩ := step_add (d := 80) (a := 80) (b := 79) (va := N + wx89 k + wy89 k + o / 256) (vb := wq89 k) (v := J)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_80
    ((k5 79 (by decide)).trans ((k4 79 (by decide)).trans ((k3 79 (by decide)).trans ((k2 79 (by decide)).trans ((k1 79 (by decide)).trans h79))))) rfl (by omega)
  have ks6 : ∀ q, q ≠ 35 → q ≠ 80 → s6.getD q 0 = s.getD q 0 := fun q h1' h2' =>
    (k6 q h2').trans ((k5 q h2').trans ((k4 q h2').trans ((k3 q h2').trans ((k2 q h1').trans (k1 q h1')))))
  obtain ⟨s7, e7, l7, b7, r7_36, k7⟩ := step_mul (d := 36) (a := 2) (b := 1)
    (va := count57 k) (vb := explicitPrime (fullP k)) (v := size57 k) (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((ks6 2 (by decide) (by decide)).trans h2) ((ks6 1 (by decide) (by decide)).trans h1) rfl (by omega)
  have hcl_sz : Nat.clog 2 (size57 k) ≤ N := (clog_le_self_135 (by decide)).trans hsz_lt.le
  have hpow_sz : 2 ^ Nat.clog 2 (size57 k) ≤ B := by
    have := pow_clog_le_135 (by decide : 1 < 2) hsz_pos; omega
  obtain ⟨_, s8, e8, _, l8, b8, r8_81, _, k8⟩ := progClog_spec R B 81 37 21 36 38 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 81 ∧ q ≠ 37 ∧ q ≠ 38) (by simp) (by simp) (by simp)
    2 (size57 k) (6 * Nat.clog 2 (size57 k) + 5) (by decide) i s7 m l7 b7
    (by omega) hpow_sz ((k7 21 (by decide)).trans ((ks6 21 (by decide) (by decide)).trans h21))
    r7_36 ((k7 3 (by decide)).trans ((ks6 3 (by decide) (by decide)).trans h3)) le_rfl
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8))))))
  refine ⟨_, s8, budget50 hseq (by omega), l8, b8, ?_, (k8 80 (by decide)).trans ((k7 80 (by decide)).trans r6_80), r8_81⟩
  intro q hq
  exact (k8 q (by omega)).trans ((k7 q (by omega)).trans (ks6 q (by omega) (by omega)))

private theorem guvParams1B_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h1 : s.getD 1 0 = explicitPrime (fullP (scaleK N)))
    (h2 : s.getD 2 0 = count57 (scaleK N))
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h27 : s.getD 27 0 = outerN (scaleK N)) (h29 : s.getD 29 0 = 2 ^ outerDx (scaleK N))
    (h77 : s.getD 77 0 = wx89 (scaleK N)) (h237 : s.getD 237 0 = N) :
    let k := scaleK N
    let J := N + wx89 k + wy89 k + outerN k / 256 + wq89 k
    ∃ rem t, evalRAMB R B guvParams1B_135 (6 * N + 25) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 30 ∨ (38 < q ∧ q ≠ 50 ∧ q < 78) ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 50 0 = fullNMin k ∧ t.getD 78 0 = wy89 k ∧ t.getD 79 0 = wq89 k ∧
      t.getD 80 0 = J ∧ t.getD 81 0 = Nat.clog 2 (size57 k) := by
  intro k J
  obtain ⟨s1, e1, l1, b1, k1, r1_50, r1_78, r1_79⟩ :=
    guvParams1B1_135_spec R B N hm i s m hR hl hb hB h27 h29
  obtain ⟨_, s2, e2, l2, b2, k2, r2_80, r2_81⟩ :=
    guvParams1B2_135_spec R B N hm i s1 m hR l1 b1 hB
      ((k1 1 (by omega)).trans h1) ((k1 2 (by omega)).trans h2)
      ((k1 3 (by omega)).trans h3) ((k1 21 (by omega)).trans h21)
      ((k1 27 (by omega)).trans h27) ((k1 77 (by omega)).trans h77) r1_78 r1_79
      ((k1 237 (by omega)).trans h237)
  refine ⟨_, s2, budget50 (seq50 e1 e2) (by omega), l2, b2,
    fun q hq => (k2 q (by omega)).trans (k1 q (by omega)),
    (k2 50 (by omega)).trans r1_50, (k2 78 (by omega)).trans r1_78, (k2 79 (by omega)).trans r1_79, r2_80, r2_81⟩

-- Stage 2a spec (8 steps)
private theorem guvParams2a_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h15 : s.getD 15 0 = fullD (scaleK N))
    (h21 : s.getD 21 0 = 2) (h22 : s.getD 22 0 = 3)
    (h240 : s.getD 240 0 = scaleK N) (h241 : s.getD 241 0 = outerDx (scaleK N)) :
    let k := scaleK N
    let P := fullP k
    let D := fullD k
    ∃ rem t, evalRAMB R B guvParams2a_135 (12 * N + 20) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 24 ∨ q = 28 ∨ 32 < q → t.getD q 0 = s.getD q 0) ∧
      t.getD 24 0 = P ∧ t.getD 25 0 = Nat.clog 2 P ∧ t.getD 30 0 = loss45 P D := by
  intro k P D
  have pb := paramBounds135_of_scaleM N hm
  have hP_lt : P < N := pb.hP_lt
  have hP_pos : 1 ≤ P := pb.hP_pos
  have hloss_arg_lt : (P + 2) * D + 3 < N := pb.hloss_arg_lt
  have hloss_pow_lt : 2 ^ loss45 P D < N := pb.hloss_pow_lt
  have hN_big : 200000 < N := pb.hN_big
  obtain ⟨s1, e1, l1, b1, r1_24, k1⟩ := step_const (d := 24) (c := 200000) (i := i) (m := m) (by omega) hl hb (by omega)
  have h200k : 200000 * k ≤ B := by
    have : 200000 * k ≤ P := Nat.le_mul_of_pos_right _ (by unfold outerDx; exact Nat.pow_pos (by decide))
    omega
  obtain ⟨s2, e2, l2, b2, r2_24, k2⟩ := step_mul (d := 24) (a := 24) (b := 240) (va := 200000) (vb := k) (v := 200000 * k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 r1_24 ((k1 240 (by decide)).trans h240) rfl h200k
  obtain ⟨s3, e3, l3, b3, r3_24, k3⟩ := step_mul (d := 24) (a := 24) (b := 241) (va := 200000 * k) (vb := outerDx k) (v := P)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_24 ((k2 241 (by decide)).trans ((k1 241 (by decide)).trans h241)) rfl (by omega)
  have ks3 : ∀ q, q ≠ 24 → s3.getD q 0 = s.getD q 0 := fun q hq => (k3 q hq).trans ((k2 q hq).trans (k1 q hq))
  have hcl_P : Nat.clog 2 P ≤ N := (clog_le_self_135 (by decide)).trans hP_lt.le
  have hpow_P : 2 ^ Nat.clog 2 P ≤ B := by have := pow_clog_le_135 (by decide : 1 < 2) hP_pos; omega
  obtain ⟨_, s4, e4, _, l4, b4, r4_25, _, k4⟩ := progClog_spec R B 25 26 21 24 27 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 25 ∧ q ≠ 26 ∧ q ≠ 27) (by simp) (by simp) (by simp)
    2 P (6 * Nat.clog 2 P + 5) (by decide) i s3 m l3 b3 (by omega) hpow_P
    ((ks3 21 (by decide)).trans h21) r3_24 ((ks3 3 (by decide)).trans h3) le_rfl
  obtain ⟨s5, e5, l5, b5, r5_29, k5⟩ := step_add (d := 29) (a := 24) (b := 21) (va := P) (vb := 2) (v := P + 2)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    ((k4 24 (by decide)).trans r3_24) ((k4 21 (by decide)).trans ((ks3 21 (by decide)).trans h21)) rfl (by omega)
  obtain ⟨s6, e6, l6, b6, r6_29, k6⟩ := step_mul (d := 29) (a := 29) (b := 15) (va := P + 2) (vb := D) (v := (P + 2) * D)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_29
    ((k5 15 (by decide)).trans ((k4 15 (by decide)).trans ((ks3 15 (by decide)).trans h15))) rfl (by omega)
  obtain ⟨s7, e7, l7, b7, r7_29, k7⟩ := step_add (d := 29) (a := 29) (b := 22) (va := (P + 2) * D) (vb := 3) (v := (P + 2) * D + 3)
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6 r6_29
    ((k6 22 (by decide)).trans ((k5 22 (by decide)).trans ((k4 22 (by decide)).trans ((ks3 22 (by decide)).trans h22)))) rfl (by omega)
  have ks7_4 : ∀ q, q ≠ 29 → s7.getD q 0 = s4.getD q 0 := fun q hq => (k7 q hq).trans ((k6 q hq).trans (k5 q hq))
  have hcl_loss : loss45 P D ≤ N := (clog_le_self_135 (by decide)).trans hloss_arg_lt.le
  obtain ⟨_, s8, e8, _, l8, b8, r8_30, _, k8⟩ := progClog_spec R B 30 31 21 29 32 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 30 ∧ q ≠ 31 ∧ q ≠ 32) (by simp) (by simp) (by simp)
    2 ((P + 2) * D + 3) (6 * loss45 P D + 5) (by decide) i s7 m l7 b7
    (by change loss45 P D ≤ B; omega) (by change 2 ^ loss45 P D ≤ B; omega)
    ((ks7_4 21 (by decide)).trans ((k4 21 (by decide)).trans ((ks3 21 (by decide)).trans h21))) r7_29
    ((ks7_4 3 (by decide)).trans ((k4 3 (by decide)).trans ((ks3 3 (by decide)).trans h3))) le_rfl
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8))))))
  refine ⟨_, s8, budget50 hseq (by omega), l8, b8, ?_,
    (k8 24 (by decide)).trans ((ks7_4 24 (by decide)).trans ((k4 24 (by decide)).trans r3_24)),
    (k8 25 (by decide)).trans ((ks7_4 25 (by decide)).trans r4_25), r8_30⟩
  intro q hq
  exact (k8 q (by omega)).trans ((ks7_4 q (by omega)).trans ((k4 q (by omega)).trans (ks3 q (by omega))))

-- Stage 2b spec (7 steps)
private theorem guvParams2b_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h15 : s.getD 15 0 = fullD (scaleK N))
    (h24 : s.getD 24 0 = fullP (scaleK N))
    (h25 : s.getD 25 0 = Nat.clog 2 (fullP (scaleK N)))
    (h30 : s.getD 30 0 = loss45 (fullP (scaleK N)) (fullD (scaleK N))) :
    ∃ t, evalRAMB R B guvParams2b_135 7 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 33 ∨ (35 < q ∧ q ≠ 51) → t.getD q 0 = s.getD q 0) ∧
      t.getD 51 0 = fullE (scaleK N) := by
  have pb := paramBounds135_of_scaleM N hm
  set k := scaleK N
  set P := fullP k
  set D := fullD k
  have hP_lt : P < N := pb.hP_lt
  have hD_lt : D < N := pb.hD_lt
  have he_lt : fullE k < N := pb.he_lt
  have hN_big : 200000 < N := pb.hN_big
  have he_def : fullE k = Nat.clog 2 P + 4 + (loss45 P D + D + 3 + P / (D + 1)) := rfl
  obtain ⟨s1, e1, l1, b1, r1_33, k1⟩ := step_add (d := 33) (a := 15) (b := 3) (va := D) (vb := 1) (v := D + 1)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h15 h3 rfl (by omega)
  obtain ⟨s2, e2, l2, b2, r2_34, k2⟩ := step_div (d := 34) (a := 24) (b := 33) (va := P) (vb := D + 1) (v := P / (D + 1))
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 ((k1 24 (by decide)).trans h24)
    r1_33 rfl (by have := Nat.div_le_self P (D + 1); omega)
  obtain ⟨s3, e3, l3, b3, r3_35, k3⟩ := step_const (d := 35) (c := 7) (i := i) (m := m) (by omega) l2 b2 (by omega)
  obtain ⟨s4, e4, l4, b4, r4_51, k4⟩ := step_add (d := 51) (a := 25) (b := 35)
    (va := Nat.clog 2 P) (vb := 7) (v := Nat.clog 2 P + 7) (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3
    ((k3 25 (by decide)).trans ((k2 25 (by decide)).trans ((k1 25 (by decide)).trans h25))) r3_35 rfl (by omega)
  obtain ⟨s5, e5, l5, b5, r5_51, k5⟩ := step_add (d := 51) (a := 51) (b := 30)
    (va := Nat.clog 2 P + 7) (vb := loss45 P D) (v := Nat.clog 2 P + 7 + loss45 P D) (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    r4_51 ((k4 30 (by decide)).trans ((k3 30 (by decide)).trans ((k2 30 (by decide)).trans ((k1 30 (by decide)).trans h30)))) rfl (by omega)
  obtain ⟨s6, e6, l6, b6, r6_51, k6⟩ := step_add (d := 51) (a := 51) (b := 15)
    (va := Nat.clog 2 P + 7 + loss45 P D) (vb := D) (v := Nat.clog 2 P + 7 + loss45 P D + D) (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5
    r5_51 ((k5 15 (by decide)).trans ((k4 15 (by decide)).trans ((k3 15 (by decide)).trans ((k2 15 (by decide)).trans ((k1 15 (by decide)).trans h15))))) rfl (by omega)
  obtain ⟨s7, e7, l7, b7, r7_51, k7⟩ := step_add (d := 51) (a := 51) (b := 34)
    (va := Nat.clog 2 P + 7 + loss45 P D + D) (vb := P / (D + 1)) (v := fullE k) (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    r6_51 ((k6 34 (by decide)).trans ((k5 34 (by decide)).trans ((k4 34 (by decide)).trans ((k3 34 (by decide)).trans r2_34)))) (by omega) (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 e7)))))
  refine ⟨s7, hseq, l7, b7, ?_, r7_51⟩
  intro q hq
  exact (k7 q (by omega)).trans ((k6 q (by omega)).trans ((k5 q (by omega)).trans ((k4 q (by omega)).trans
    ((k3 q (by omega)).trans ((k2 q (by omega)).trans (k1 q (by omega)))))))

private theorem guvParams2_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h15 : s.getD 15 0 = fullD (scaleK N))
    (h21 : s.getD 21 0 = 2) (h22 : s.getD 22 0 = 3)
    (h240 : s.getD 240 0 = scaleK N) (h241 : s.getD 241 0 = outerDx (scaleK N)) :
    ∃ rem t, evalRAMB R B guvParams2_135 (12 * N + 30) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 24 ∨ q = 28 ∨ (35 < q ∧ q ≠ 51) → t.getD q 0 = s.getD q 0) ∧
      t.getD 51 0 = fullE (scaleK N) := by
  obtain ⟨_, s1, e1, l1, b1, k1, r1_24, r1_25, r1_30⟩ :=
    guvParams2a_135_spec R B N hm i s m hR hl hb hB h3 h15 h21 h22 h240 h241
  obtain ⟨s2, e2, l2, b2, k2, r2_51⟩ :=
    guvParams2b_135_spec R B N hm i s1 m hR l1 b1 hB
      ((k1 3 (by omega)).trans h3) ((k1 15 (by omega)).trans h15) r1_24 r1_25 r1_30
  refine ⟨_, s2, budget50 (seq50 e1 e2) (by omega), l2, b2,
    fun q hq => (k2 q (by omega)).trans (k1 q (by omega)), r2_51⟩

-- Stage 3A spec: r40=T, r67=3^T, r69=T+1, r66=3^b, r63=3^R_pv, r48=H
set_option maxHeartbeats 600000 in
private theorem guvParams3A_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2) (h22 : s.getD 22 0 = 3)
    (h50 : s.getD 50 0 = fullNMin (scaleK N)) (h51 : s.getD 51 0 = fullE (scaleK N))
    (h78 : s.getD 78 0 = wy89 (scaleK N)) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let T := guvT W
    let b := guvK0 W e
    let R_pv := guvR n
    ∃ rem t, evalRAMB R B guvParams3A_135 (24 * N + 35) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 40 ∨ (48 < q ∧ q ≠ 63 ∧ q ≠ 66 ∧ q ≠ 67 ∧ q ≠ 69) → t.getD q 0 = s.getD q 0) ∧
      t.getD 48 0 = 3 ^ (b + T) ∧ t.getD 63 0 = 3 ^ R_pv ∧
      t.getD 66 0 = 3 ^ b ∧ t.getD 67 0 = 3 ^ T ∧ t.getD 69 0 = T + 1 := by
  intro k n W e T b R_pv
  have pb := paramBounds135_of_scaleM N hm
  have hwy_lt : W < N := pb.hwy_lt
  have hn_lt : n < N := pb.hn_lt
  have h3T_lt : 3 ^ T < N := pb.h3T_lt
  have hT1_pow_lt : 2 ^ Nat.clog 2 (T + 1) < N := pb.hT1_pow_lt
  have h3b_lt : 3 ^ b < N := pb.h3b_lt
  have h3R_lt : 3 ^ R_pv < N := pb.h3R_lt
  have hH_lt : 3 ^ (b + T) < N := pb.hH_lt
  have hN_big : 200000 < N := pb.hN_big
  have hT_le_N : T ≤ N := (clog_le_self_135 (by decide)).trans hwy_lt.le
  obtain ⟨_, s1, e1, _, l1, b1, r1_40, r1_67, k1⟩ := progClog_spec R B 40 67 22 78 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 40 ∧ q ≠ 67 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    3 W (6 * T + 5) (by decide) i s m hl hb (by change T ≤ B; omega) (by change 3 ^ T ≤ B; omega) h22 h78 h3 le_rfl
  obtain ⟨s2, e2, l2, b2, r2_69, k2⟩ := step_add (d := 69) (a := 40) (b := 3) (va := T) (vb := 1) (v := T + 1)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 r1_40 ((k1 3 (by decide)).trans h3) rfl (by omega)
  have hT_lt_3T : T < 3 ^ T := Nat.lt_pow_self (by decide : 1 < 3)
  have hcl_T1 : Nat.clog 2 (T + 1) ≤ N := (clog_le_self_135 (by decide)).trans (by omega)
  obtain ⟨_, s3, e3, _, l3, b3, r3_42, _, k3⟩ := progClog_spec R B 42 43 21 69 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 42 ∧ q ≠ 43 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    2 (T + 1) (6 * Nat.clog 2 (T + 1) + 5) (by decide) i s2 m l2 b2
    (by omega) (by omega) ((k2 21 (by decide)).trans ((k1 21 (by decide)).trans h21)) r2_69
    ((k2 3 (by decide)).trans ((k1 3 (by decide)).trans h3)) le_rfl
  have ks3_s : ∀ q, q ≠ 40 → q ≠ 67 → q ≠ 41 → q ≠ 69 → q ≠ 42 → q ≠ 43 → s3.getD q 0 = s.getD q 0 :=
    fun q h1' h2' h3' h4' h5' h6' => (k3 q ⟨h5', h6', h3'⟩).trans ((k2 q h4').trans (k1 q ⟨h1', h2', h3'⟩))
  obtain ⟨s4, e4, l4, b4, r4_44, k4⟩ := step_const (d := 44) (c := 9) (i := i) (m := m) (by omega) l3 b3 (by omega)
  have hbarg_le : 2 * T + 2 * guvEBlk W e ≤ 3 ^ b := Nat.le_pow_clog (by decide) _
  have heb_def : guvEBlk W e = e + 9 + Nat.clog 2 (T + 1) := rfl
  obtain ⟨s5, e5, l5, b5, r5_44, k5⟩ := step_add (d := 44) (a := 51) (b := 44) (va := e) (vb := 9) (v := e + 9)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    ((k4 51 (by decide)).trans ((ks3_s 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h51))
    r4_44 rfl (by omega)
  obtain ⟨s6, e6, l6, b6, r6_44, k6⟩ := step_add (d := 44) (a := 44) (b := 42) (va := e + 9) (vb := Nat.clog 2 (T + 1)) (v := guvEBlk W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_44
    ((k5 42 (by decide)).trans ((k4 42 (by decide)).trans r3_42)) rfl (by omega)
  obtain ⟨s7, e7, l7, b7, r7_45, k7⟩ := step_add (d := 45) (a := 40) (b := 44) (va := T) (vb := guvEBlk W e) (v := T + guvEBlk W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((k6 40 (by decide)).trans ((k5 40 (by decide)).trans ((k4 40 (by decide)).trans ((k3 40 (by decide)).trans ((k2 40 (by decide)).trans r1_40)))))
    r6_44 rfl (by omega)
  have ks7_3 : ∀ q, q ≠ 44 → q ≠ 45 → s7.getD q 0 = s3.getD q 0 := fun q h1' h2' =>
    (k7 q h2').trans ((k6 q h1').trans ((k5 q h1').trans (k4 q h1')))
  obtain ⟨s8, e8, l8, b8, r8_45, k8⟩ := step_mul (d := 45) (a := 45) (b := 21)
    (va := T + guvEBlk W e) (vb := 2) (v := 2 * T + 2 * guvEBlk W e) (i := i) (m := m) (by omega) (by omega) (by omega) l7 b7 r7_45
    ((ks7_3 21 (by decide) (by decide)).trans ((ks3_s 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21))
    (by ring) (by omega)
  have hb_le_N : b ≤ N := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans h3b_lt.le
  obtain ⟨_, s9, e9, _, l9, b9, _, r9_66, k9⟩ := progClog_spec R B 46 66 22 45 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 46 ∧ q ≠ 66 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    3 (2 * T + 2 * guvEBlk W e) (6 * b + 5) (by decide) i s8 m l8 b8 (by change b ≤ B; omega) (by change 3 ^ b ≤ B; omega)
    ((k8 22 (by decide)).trans ((ks7_3 22 (by decide) (by decide)).trans ((ks3_s 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22)))
    r8_45
    ((k8 3 (by decide)).trans ((ks7_3 3 (by decide) (by decide)).trans ((ks3_s 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3))) le_rfl
  have hR_le_N : R_pv ≤ N := (clog_le_self_135 (by decide)).trans hn_lt.le
  have ks9_3 : ∀ q, q ≠ 44 → q ≠ 45 → q ≠ 46 → q ≠ 66 → q ≠ 41 → s9.getD q 0 = s3.getD q 0 :=
    fun q h1' h2' h3' h4' h5' => (k9 q ⟨h3', h4', h5'⟩).trans ((k8 q h2').trans (ks7_3 q h1' h2'))
  obtain ⟨_, s10, e10, _, l10, b10, _, r10_63, k10⟩ := progClog_spec R B 47 63 22 50 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 47 ∧ q ≠ 63 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    3 n (6 * R_pv + 5) (by decide) i s9 m l9 b9 (by change R_pv ≤ B; omega) (by change 3 ^ R_pv ≤ B; omega)
    ((ks9_3 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ks3_s 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22))
    ((ks9_3 50 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ks3_s 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h50))
    ((ks9_3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ks3_s 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3)) le_rfl
  have hs10_66 : s10.getD 66 0 = 3 ^ b := (k10 66 (by decide)).trans r9_66
  have hs10_67 : s10.getD 67 0 = 3 ^ T :=
    (k10 67 (by decide)).trans ((ks9_3 67 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((k3 67 (by decide)).trans ((k2 67 (by decide)).trans r1_67)))
  obtain ⟨s11, e11, l11, b11, r11_48, k11⟩ := step_mul (d := 48) (a := 66) (b := 67)
    (va := 3 ^ b) (vb := 3 ^ T) (v := 3 ^ (b + T)) (i := i) (m := m) (by omega) (by omega) (by omega) l10 b10
    hs10_66 hs10_67 (pow_add 3 b T).symm (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 (seq50 e9 (seq50 e10 e11)))))))))
  refine ⟨_, s11, budget50 hseq (by omega), l11, b11, ?_, r11_48,
    (k11 63 (by decide)).trans r10_63, (k11 66 (by decide)).trans hs10_66, (k11 67 (by decide)).trans hs10_67,
    (k11 69 (by decide)).trans ((k10 69 (by decide)).trans ((ks9_3 69 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k3 69 (by decide)).trans r2_69)))⟩
  intro q hq
  exact (k11 q (by omega)).trans ((k10 q (by omega)).trans
    ((ks9_3 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (ks3_s q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))

-- Stage 3B1 spec (7 steps)
private theorem guvParams3B1_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h51 : s.getD 51 0 = fullE (scaleK N))
    (h63 : s.getD 63 0 = 3 ^ guvR (fullNMin (scaleK N)))
    (h69 : s.getD 69 0 = guvT (wy89 (scaleK N)) + 1) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let garg := 18 * (guvT W + 1) * 3 ^ (guvK0 W e + guvT W + guvR n)
    ∃ rem t, evalRAMB R B guvParams3B1_135 (6 * N + 15) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 41 ∨ (44 < q ∧ q ≠ 49) → t.getD q 0 = s.getD q 0) ∧
      t.getD 42 0 = Nat.clog 2 garg ∧ t.getD 44 0 = e + 5 := by
  intro k n W e garg
  have pb := paramBounds135_of_scaleM N hm
  set T := guvT W
  set b := guvK0 W e
  set R_pv := guvR n
  set H := 3 ^ (b + T)
  have hgarg_lt : garg < N := pb.hgap_arg_lt
  have hgpow_lt : 2 ^ Nat.clog 2 garg < N := pb.hgap_pow_lt
  have hgap_lt : guvGap n W e < N := pb.hgap_lt
  have hN_big : 200000 < N := pb.hN_big
  have h18_le : 18 * (T + 1) ≤ garg := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 3))
  have h18H_le : 18 * (T + 1) * H ≤ garg := by
    change 18 * (T + 1) * 3 ^ (b + T) ≤ 18 * (T + 1) * 3 ^ (b + T + R_pv)
    rw [pow_add 3 (b + T) R_pv]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 3)))
  obtain ⟨s1, e1, l1, b1, r1_49, k1⟩ := step_const (d := 49) (c := 18) (i := i) (m := m) (by omega) hl hb (by omega)
  obtain ⟨s2, e2, l2, b2, r2_49, k2⟩ := step_mul (d := 49) (a := 49) (b := 69) (va := 18) (vb := T + 1) (v := 18 * (T + 1))
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 r1_49 ((k1 69 (by decide)).trans h69) rfl (by omega)
  obtain ⟨s3, e3, l3, b3, r3_49, k3⟩ := step_mul (d := 49) (a := 49) (b := 48) (va := 18 * (T + 1)) (vb := H) (v := 18 * (T + 1) * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_49 ((k2 48 (by decide)).trans ((k1 48 (by decide)).trans h48)) rfl (by omega)
  obtain ⟨s4, e4, l4, b4, r4_49, k4⟩ := step_mul (d := 49) (a := 49) (b := 63) (va := 18 * (T + 1) * H) (vb := 3 ^ R_pv) (v := garg)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 r3_49
    ((k3 63 (by decide)).trans ((k2 63 (by decide)).trans ((k1 63 (by decide)).trans h63)))
    (by change 18 * (T + 1) * 3 ^ (b + T) * 3 ^ R_pv = 18 * (T + 1) * 3 ^ (b + T + R_pv); rw [mul_assoc, ← pow_add]) (by omega)
  have ks4 : ∀ q, q ≠ 49 → s4.getD q 0 = s.getD q 0 := fun q hq => (k4 q hq).trans ((k3 q hq).trans ((k2 q hq).trans (k1 q hq)))
  have hcl_g : Nat.clog 2 garg ≤ N := (clog_le_self_135 (by decide)).trans hgarg_lt.le
  obtain ⟨_, s5, e5, _, l5, b5, r5_42, _, k5⟩ := progClog_spec R B 42 43 21 49 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 42 ∧ q ≠ 43 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    2 garg (6 * Nat.clog 2 garg + 5) (by decide) i s4 m l4 b4 (by omega) (by omega)
    ((ks4 21 (by decide)).trans h21) r4_49 ((ks4 3 (by decide)).trans h3) le_rfl
  obtain ⟨s6, e6, l6, b6, r6_44, k6⟩ := step_const (d := 44) (c := 5) (i := i) (m := m) (by omega) l5 b5 (by omega)
  have hgap_def : guvGap n W e = e + 5 + Nat.clog 2 garg := rfl
  obtain ⟨s7, e7, l7, b7, r7_44, k7⟩ := step_add (d := 44) (a := 51) (b := 44) (va := e) (vb := 5) (v := e + 5)
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((k6 51 (by decide)).trans ((k5 51 (by decide)).trans ((ks4 51 (by decide)).trans h51))) r6_44 rfl (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 e7)))))
  refine ⟨_, s7, budget50 hseq (by omega), l7, b7, ?_, (k7 42 (by decide)).trans ((k6 42 (by decide)).trans r5_42), r7_44⟩
  intro q hq
  exact (k7 q (by omega)).trans ((k6 q (by omega)).trans ((k5 q (by omega)).trans (ks4 q (by omega))))

-- Stage 3B2 spec (6 steps)
private theorem guvParams3B2_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h22 : s.getD 22 0 = 3)
    (h42 : s.getD 42 0 = Nat.clog 2 (18 * (guvT (wy89 (scaleK N)) + 1) *
      3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N)) + guvR (fullNMin (scaleK N)))))
    (h44 : s.getD 44 0 = fullE (scaleK N) + 5)
    (h69 : s.getD 69 0 = guvT (wy89 (scaleK N)) + 1) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    ∃ rem t, evalRAMB R B guvParams3B2_135 (6 * N + 15) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 41 ∨ (46 < q ∧ q ≠ 62) → t.getD q 0 = s.getD q 0) ∧
      t.getD 44 0 = guvGap n W e ∧ t.getD 62 0 = 3 ^ guvKF n W e := by
  intro k n W e
  have pb := paramBounds135_of_scaleM N hm
  set T := guvT W
  have hgap_lt : guvGap n W e < N := pb.hgap_lt
  have hFarg_lt : 36 * (T + 1) * guvGap n W e + 1 < N := pb.hF_arg_lt
  have h3F_lt : 3 ^ guvKF n W e < N := pb.h3F_lt
  have hN_big : 200000 < N := pb.hN_big
  have hgap_def : guvGap n W e = e + 5 + Nat.clog 2 (18 * (T + 1) * 3 ^ (guvK0 W e + T + guvR n)) := rfl
  obtain ⟨s1, e1, l1, b1, r1_44, k1⟩ := step_add (d := 44) (a := 44) (b := 42)
    (va := e + 5) (vb := Nat.clog 2 (18 * (T + 1) * 3 ^ (guvK0 W e + T + guvR n))) (v := guvGap n W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h44 h42 rfl (by omega)
  obtain ⟨s2, e2, l2, b2, r2_45, k2⟩ := step_const (d := 45) (c := 36) (i := i) (m := m) (by omega) l1 b1 (by omega)
  have h36T_le : 36 * (T + 1) ≤ 36 * (T + 1) * guvGap n W e := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨s3, e3, l3, b3, r3_45, k3⟩ := step_mul (d := 45) (a := 45) (b := 69) (va := 36) (vb := T + 1) (v := 36 * (T + 1))
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_45 ((k2 69 (by decide)).trans ((k1 69 (by decide)).trans h69)) rfl (by omega)
  obtain ⟨s4, e4, l4, b4, r4_45, k4⟩ := step_mul (d := 45) (a := 45) (b := 44)
    (va := 36 * (T + 1)) (vb := guvGap n W e) (v := 36 * (T + 1) * guvGap n W e) (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 r3_45
    ((k3 44 (by decide)).trans ((k2 44 (by decide)).trans r1_44)) rfl (by omega)
  obtain ⟨s5, e5, l5, b5, r5_45, k5⟩ := step_add (d := 45) (a := 45) (b := 3)
    (va := 36 * (T + 1) * guvGap n W e) (vb := 1) (v := 36 * (T + 1) * guvGap n W e + 1) (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4 r4_45
    ((k4 3 (by decide)).trans ((k3 3 (by decide)).trans ((k2 3 (by decide)).trans ((k1 3 (by decide)).trans h3)))) rfl (by omega)
  have hF_le_N : guvKF n W e ≤ N := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans h3F_lt.le
  have ks5 : ∀ q, q ≠ 44 → q ≠ 45 → s5.getD q 0 = s.getD q 0 := fun q h1' h2' =>
    (k5 q h2').trans ((k4 q h2').trans ((k3 q h2').trans ((k2 q h2').trans (k1 q h1'))))
  obtain ⟨_, s6, e6, _, l6, b6, _, r6_62, k6⟩ := progClog_spec R B 46 62 22 45 41 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q => q ≠ 46 ∧ q ≠ 62 ∧ q ≠ 41) (by simp) (by simp) (by simp)
    3 (36 * (T + 1) * guvGap n W e + 1) (6 * guvKF n W e + 5) (by decide) i s5 m l5 b5
    (by change guvKF n W e ≤ B; omega) (by change 3 ^ guvKF n W e ≤ B; omega)
    ((ks5 22 (by decide) (by decide)).trans h22) r5_45 ((ks5 3 (by decide) (by decide)).trans h3) le_rfl
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6))))
  refine ⟨_, s6, budget50 hseq (by omega), l6, b6, ?_,
    (k6 44 (by decide)).trans ((k5 44 (by decide)).trans ((k4 44 (by decide)).trans ((k3 44 (by decide)).trans ((k2 44 (by decide)).trans r1_44)))),
    r6_62⟩
  intro q hq
  exact (k6 q (by omega)).trans (ks5 q (by omega) (by omega))

private theorem guvParams3B_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2) (h22 : s.getD 22 0 = 3)
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h51 : s.getD 51 0 = fullE (scaleK N))
    (h63 : s.getD 63 0 = 3 ^ guvR (fullNMin (scaleK N)))
    (h69 : s.getD 69 0 = guvT (wy89 (scaleK N)) + 1) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    ∃ rem t, evalRAMB R B guvParams3B_135 (12 * N + 30) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 41 ∨ (46 < q ∧ q ≠ 49 ∧ q ≠ 62) → t.getD q 0 = s.getD q 0) ∧
      t.getD 44 0 = guvGap n W e ∧ t.getD 62 0 = 3 ^ guvKF n W e := by
  intro k n W e
  obtain ⟨_, s1, e1, l1, b1, k1, r1_42, r1_44⟩ :=
    guvParams3B1_135_spec R B N hm i s m hR hl hb hB h3 h21 h48 h51 h63 h69
  obtain ⟨_, s2, e2, l2, b2, k2, r2_44, r2_62⟩ :=
    guvParams3B2_135_spec R B N hm i s1 m hR l1 b1 hB
      ((k1 3 (by omega)).trans h3) ((k1 22 (by omega)).trans h22) r1_42 r1_44 ((k1 69 (by omega)).trans h69)
  refine ⟨_, s2, budget50 (seq50 e1 e2) (by omega), l2, b2,
    fun q hq => (k2 q (by omega)).trans (k1 q (by omega)), r2_44, r2_62⟩

-- Stage 4A1 spec (8 steps)
private theorem guvParams4A1_135_spec (R B N yval : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h21 : s.getD 21 0 = 2) (h28 : s.getD 28 0 = 0)
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h77 : s.getD 77 0 = wx89 (scaleK N)) (h78 : s.getD 78 0 = wy89 (scaleK N))
    (h237 : s.getD 237 0 = N) (h239 : s.getD 239 0 = yval) :
    let k := scaleK N
    let W := wy89 k
    let H := 3 ^ (guvK0 W (fullE k) + guvT W)
    let base := N + wx89 k + W
    ∃ t, evalRAMB R B guvParams4A1_135 8 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q ≠ 30 → (q < 52 ∨ (56 < q ∧ q ≠ 68)) → t.getD q 0 = s.getD q 0) ∧
      t.getD 52 0 = yval ∧ t.getD 53 0 = N + wx89 k ∧ t.getD 54 0 = base ∧
      t.getD 55 0 = base + 18 * H ∧ t.getD 56 0 = base + 36 * H ∧ t.getD 68 0 = 2 * H := by
  intro k W H base
  have pb := paramBounds135_of_scaleM N hm
  have hmem : 42 * H + 2 * guvInputBits (fullNMin k) W (fullE k) + 36 * (guvT W + 1) * H < N := pb.hmem_lt
  have hwx : wx89 k < N := pb.hwx_lt
  have hwy : W < N := pb.hwy_lt
  have hN_big : 200000 < N := pb.hN_big
  have hbase_def : base = N + wx89 k + W := rfl
  have hyB : yval ≤ B := by rw [← h239]; exact hb ⟨239, by omega⟩
  obtain ⟨s1, e1, l1, b1, r1_52, k1⟩ := step_add (d := 52) (a := 239) (b := 28) (va := yval) (vb := 0) (v := yval)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h239 h28 (Nat.add_zero _) hyB
  obtain ⟨s2, e2, l2, b2, r2_53, k2⟩ := step_add (d := 53) (a := 237) (b := 77) (va := N) (vb := wx89 k) (v := N + wx89 k)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 ((k1 237 (by decide)).trans h237) ((k1 77 (by decide)).trans h77) rfl (by omega)
  obtain ⟨s3, e3, l3, b3, r3_54, k3⟩ := step_add (d := 54) (a := 53) (b := 78) (va := N + wx89 k) (vb := W) (v := base)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_53 ((k2 78 (by decide)).trans ((k1 78 (by decide)).trans h78)) rfl (by omega)
  have ks3 : ∀ q, q ≠ 52 → q ≠ 53 → q ≠ 54 → s3.getD q 0 = s.getD q 0 := fun q h1' h2' h3' => (k3 q h3').trans ((k2 q h2').trans (k1 q h1'))
  obtain ⟨s4, e4, l4, b4, r4_68, k4⟩ := step_mul (d := 68) (a := 21) (b := 48) (va := 2) (vb := H) (v := 2 * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 ((ks3 21 (by decide) (by decide) (by decide)).trans h21) ((ks3 48 (by decide) (by decide) (by decide)).trans h48) rfl (by omega)
  obtain ⟨s5, e5, l5, b5, r5_30, k5⟩ := step_const (d := 30) (c := 18) (i := i) (m := m) (by omega) l4 b4 (by omega)
  obtain ⟨s6, e6, l6, b6, r6_30, k6⟩ := step_mul (d := 30) (a := 30) (b := 48) (va := 18) (vb := H) (v := 18 * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_30 ((k5 48 (by decide)).trans ((k4 48 (by decide)).trans ((ks3 48 (by decide) (by decide) (by decide)).trans h48))) rfl (by omega)
  have hs6_54 : s6.getD 54 0 = base := (k6 54 (by decide)).trans ((k5 54 (by decide)).trans ((k4 54 (by decide)).trans r3_54))
  obtain ⟨s7, e7, l7, b7, r7_55, k7⟩ := step_add (d := 55) (a := 54) (b := 30) (va := base) (vb := 18 * H) (v := base + 18 * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6 hs6_54 r6_30 rfl (by omega)
  obtain ⟨s8, e8, l8, b8, r8_56, k8⟩ := step_add (d := 56) (a := 55) (b := 30) (va := base + 18 * H) (vb := 18 * H) (v := base + 36 * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l7 b7 r7_55 ((k7 30 (by decide)).trans r6_30) (by ring) (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8))))))
  refine ⟨s8, hseq, l8, b8, ?_,
    (k8 52 (by decide)).trans ((k7 52 (by decide)).trans ((k6 52 (by decide)).trans ((k5 52 (by decide)).trans ((k4 52 (by decide)).trans ((k3 52 (by decide)).trans ((k2 52 (by decide)).trans r1_52)))))),
    (k8 53 (by decide)).trans ((k7 53 (by decide)).trans ((k6 53 (by decide)).trans ((k5 53 (by decide)).trans ((k4 53 (by decide)).trans ((k3 53 (by decide)).trans r2_53))))),
    (k8 54 (by decide)).trans ((k7 54 (by decide)).trans hs6_54),
    (k8 55 (by decide)).trans r7_55, r8_56,
    (k8 68 (by decide)).trans ((k7 68 (by decide)).trans ((k6 68 (by decide)).trans ((k5 68 (by decide)).trans r4_68)))⟩
  intro q h1' h2'
  exact (k8 q (by omega)).trans ((k7 q (by omega)).trans ((k6 q h1').trans ((k5 q h1').trans ((k4 q (by omega)).trans (ks3 q (by omega) (by omega) (by omega))))))

-- Stage 4A2 spec (7 steps)
private theorem guvParams4A2_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h21 : s.getD 21 0 = 2)
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h56 : s.getD 56 0 = N + wx89 (scaleK N) + wy89 (scaleK N) + 36 * 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h62 : s.getD 62 0 = 3 ^ guvKF (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)))
    (h63 : s.getD 63 0 = 3 ^ guvR (fullNMin (scaleK N))) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let H := 3 ^ (guvK0 W e + guvT W)
    let W_in := guvInputBits n W e
    let base := N + wx89 k + W
    ∃ t, evalRAMB R B guvParams4A2_135 7 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q ≠ 31 → (q < 57 ∨ 60 < q) → t.getD q 0 = s.getD q 0) ∧
      t.getD 57 0 = base + 36 * H + W_in ∧ t.getD 58 0 = base + 36 * H + 2 * W_in ∧
      t.getD 59 0 = base + 42 * H + 2 * W_in ∧ t.getD 60 0 = W_in := by
  intro k n W e H W_in base
  have pb := paramBounds135_of_scaleM N hm
  have hmem : 42 * H + 2 * W_in + 36 * (guvT W + 1) * H < N := pb.hmem_lt
  have hwx : wx89 k < N := pb.hwx_lt
  have hwy : W < N := pb.hwy_lt
  have h3F : 3 ^ guvKF n W e < N := pb.h3F_lt
  have hWin : W_in < N := pb.hWin_lt
  have hN_big : 200000 < N := pb.hN_big
  have hbase_def : base = N + wx89 k + W := rfl
  obtain ⟨s1, e1, l1, b1, r1_60, k1⟩ := step_mul (d := 60) (a := 21) (b := 62) (va := 2) (vb := 3 ^ guvKF n W e) (v := 2 * 3 ^ guvKF n W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h21 h62 rfl (by omega)
  obtain ⟨s2, e2, l2, b2, r2_60, k2⟩ := step_mul (d := 60) (a := 60) (b := 63) (va := 2 * 3 ^ guvKF n W e) (vb := 3 ^ guvR n) (v := W_in)
    (i := i) (m := m) (by omega) (by omega) (by omega) l1 b1 r1_60 ((k1 63 (by decide)).trans h63)
    (by unfold W_in guvInputBits; rw [mul_assoc, ← pow_add]) (by omega)
  obtain ⟨s3, e3, l3, b3, r3_57, k3⟩ := step_add (d := 57) (a := 56) (b := 60) (va := base + 36 * H) (vb := W_in) (v := base + 36 * H + W_in)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 ((k2 56 (by decide)).trans ((k1 56 (by decide)).trans h56)) r2_60 rfl (by omega)
  obtain ⟨s4, e4, l4, b4, r4_58, k4⟩ := step_add (d := 58) (a := 57) (b := 60) (va := base + 36 * H + W_in) (vb := W_in) (v := base + 36 * H + 2 * W_in)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 r3_57 ((k3 60 (by decide)).trans r2_60) (by ring) (by omega)
  obtain ⟨s5, e5, l5, b5, r5_31, k5⟩ := step_const (d := 31) (c := 6) (i := i) (m := m) (by omega) l4 b4 (by omega)
  have ks5 : ∀ q, q ≠ 60 → q ≠ 57 → q ≠ 58 → q ≠ 31 → s5.getD q 0 = s.getD q 0 := fun q h1' h2' h3' h4' =>
    (k5 q h4').trans ((k4 q h3').trans ((k3 q h2').trans ((k2 q h1').trans (k1 q h1'))))
  obtain ⟨s6, e6, l6, b6, r6_31, k6⟩ := step_mul (d := 31) (a := 31) (b := 48) (va := 6) (vb := H) (v := 6 * H)
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5 r5_31 ((ks5 48 (by decide) (by decide) (by decide) (by decide)).trans h48) rfl (by omega)
  obtain ⟨s7, e7, l7, b7, r7_59, k7⟩ := step_add (d := 59) (a := 58) (b := 31)
    (va := base + 36 * H + 2 * W_in) (vb := 6 * H) (v := base + 42 * H + 2 * W_in) (i := i) (m := m) (by omega) (by omega) (by omega) l6 b6
    ((k6 58 (by decide)).trans ((k5 58 (by decide)).trans r4_58)) r6_31 (by ring) (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 e7)))))
  refine ⟨s7, hseq, l7, b7, ?_,
    (k7 57 (by decide)).trans ((k6 57 (by decide)).trans ((k5 57 (by decide)).trans ((k4 57 (by decide)).trans r3_57))),
    (k7 58 (by decide)).trans ((k6 58 (by decide)).trans ((k5 58 (by decide)).trans r4_58)),
    r7_59,
    (k7 60 (by decide)).trans ((k6 60 (by decide)).trans ((k5 60 (by decide)).trans ((k4 60 (by decide)).trans ((k3 60 (by decide)).trans r2_60))))⟩
  intro q h1' h2'
  exact (k7 q (by omega)).trans ((k6 q h1').trans (ks5 q (by omega) (by omega) (by omega) h1'))

private theorem guvParams4A_135_spec (R B N yval : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h21 : s.getD 21 0 = 2) (h28 : s.getD 28 0 = 0)
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h62 : s.getD 62 0 = 3 ^ guvKF (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)))
    (h63 : s.getD 63 0 = 3 ^ guvR (fullNMin (scaleK N)))
    (h77 : s.getD 77 0 = wx89 (scaleK N)) (h78 : s.getD 78 0 = wy89 (scaleK N))
    (h237 : s.getD 237 0 = N) (h239 : s.getD 239 0 = yval) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let H := 3 ^ (guvK0 W e + guvT W)
    let W_in := guvInputBits n W e
    let base := N + wx89 k + W
    ∃ t, evalRAMB R B guvParams4A_135 15 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q ≠ 30 → q ≠ 31 → (q < 52 ∨ (60 < q ∧ q ≠ 68)) → t.getD q 0 = s.getD q 0) ∧
      t.getD 52 0 = yval ∧ t.getD 53 0 = N + wx89 k ∧ t.getD 54 0 = base ∧
      t.getD 55 0 = base + 18 * H ∧ t.getD 56 0 = base + 36 * H ∧
      t.getD 57 0 = base + 36 * H + W_in ∧ t.getD 58 0 = base + 36 * H + 2 * W_in ∧
      t.getD 59 0 = base + 42 * H + 2 * W_in ∧ t.getD 60 0 = W_in ∧ t.getD 68 0 = 2 * H := by
  intro k n W e H W_in base
  obtain ⟨s1, e1, l1, b1, k1, r1_52, r1_53, r1_54, r1_55, r1_56, r1_68⟩ :=
    guvParams4A1_135_spec R B N yval hm i s m hR hl hb hB h21 h28 h48 h77 h78 h237 h239
  obtain ⟨s2, e2, l2, b2, k2, r2_57, r2_58, r2_59, r2_60⟩ :=
    guvParams4A2_135_spec R B N hm i s1 m hR l1 b1 hB
      ((k1 21 (by decide) (by omega)).trans h21)
      ((k1 48 (by decide) (by omega)).trans h48) r1_56
      ((k1 62 (by decide) (by omega)).trans h62) ((k1 63 (by decide) (by omega)).trans h63)
  refine ⟨s2, seq50 e1 e2, l2, b2,
    fun q h1' h2' h3' => (k2 q h2' (by omega)).trans (k1 q h1' (by omega)),
    (k2 52 (by decide) (by omega)).trans r1_52, (k2 53 (by decide) (by omega)).trans r1_53,
    (k2 54 (by decide) (by omega)).trans r1_54, (k2 55 (by decide) (by omega)).trans r1_55,
    (k2 56 (by decide) (by omega)).trans r1_56, r2_57, r2_58, r2_59, r2_60,
    (k2 68 (by decide) (by omega)).trans r1_68⟩

-- Stage 4B spec
set_option maxHeartbeats 600000 in
private theorem guvParams4B_135_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h44 : s.getD 44 0 = guvGap (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)))
    (h48 : s.getD 48 0 = 3 ^ (guvK0 (wy89 (scaleK N)) (fullE (scaleK N)) + guvT (wy89 (scaleK N))))
    (h62 : s.getD 62 0 = 3 ^ guvKF (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)))
    (h66 : s.getD 66 0 = 3 ^ guvK0 (wy89 (scaleK N)) (fullE (scaleK N)))
    (h69 : s.getD 69 0 = guvT (wy89 (scaleK N)) + 1)
    (h78 : s.getD 78 0 = wy89 (scaleK N)) (h81 : s.getD 81 0 = Nat.clog 2 (size57 (scaleK N))) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    ∃ t, evalRAMB R B guvParams4B_135 11 i s m = some (0, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, (q < 32 ∨ 35 < q) → q ≠ 61 → q ≠ 64 → q ≠ 65 → q ≠ 70 → t.getD q 0 = s.getD q 0) ∧
      t.getD 61 0 = guvSeedBits n W e ∧ t.getD 64 0 = 2 * 3 ^ guvKF n W e - guvGap n W e ∧
      t.getD 65 0 = guvM n W e - 1 ∧ t.getD 70 0 = W - Nat.clog 2 (size57 k) := by
  intro k n W e
  have pb := paramBounds135_of_scaleM N hm
  set F := guvKF n W e
  set b := guvK0 W e
  set T := guvT W
  set H := 3 ^ (b + T)
  have hS_lt : guvSeedBits n W e < N := pb.hS_lt
  have hS_def : guvSeedBits n W e = 2 * 3 ^ F + 6 * 3 ^ b := rfl
  have hM_lt : guvM n W e < N := pb.hM_lt
  have hM_def : guvM n W e = 18 * (T + 1) * 3 ^ (b + T - F) := rfl
  have hF_le : F ≤ b + T := pb.hF_le
  have hH_lt : H < N := pb.hH_lt
  have hwy_lt : W < N := pb.hwy_lt
  have hN_big : 200000 < N := pb.hN_big
  obtain ⟨s1, e1, l1, b1, r1_32, k1⟩ := step_mul (d := 32) (a := 21) (b := 62) (va := 2) (vb := 3 ^ F) (v := 2 * 3 ^ F)
    (i := i) (m := m) (by omega) (by omega) (by omega) hl hb h21 h62 rfl (by omega)
  obtain ⟨s2, e2, l2, b2, r2_33, k2⟩ := step_const (d := 33) (c := 6) (i := i) (m := m) (by omega) l1 b1 (by omega)
  obtain ⟨s3, e3, l3, b3, r3_33, k3⟩ := step_mul (d := 33) (a := 33) (b := 66) (va := 6) (vb := 3 ^ b) (v := 6 * 3 ^ b)
    (i := i) (m := m) (by omega) (by omega) (by omega) l2 b2 r2_33 ((k2 66 (by decide)).trans ((k1 66 (by decide)).trans h66)) rfl (by omega)
  obtain ⟨s4, e4, l4, b4, r4_61, k4⟩ := step_add (d := 61) (a := 32) (b := 33) (va := 2 * 3 ^ F) (vb := 6 * 3 ^ b) (v := guvSeedBits n W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) l3 b3 ((k3 32 (by decide)).trans ((k2 32 (by decide)).trans r1_32)) r3_33 rfl (by omega)
  have ks4 : ∀ q, q ≠ 32 → q ≠ 33 → q ≠ 61 → s4.getD q 0 = s.getD q 0 := fun q h1' h2' h3' =>
    (k4 q h3').trans ((k3 q h2').trans ((k2 q h2').trans (k1 q h1')))
  obtain ⟨s5, e5, l5, b5, r5_64, k5⟩ := step_sub (d := 64) (a := 32) (b := 44) (va := 2 * 3 ^ F) (vb := guvGap n W e) (v := 2 * 3 ^ F - guvGap n W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) l4 b4
    ((k4 32 (by decide)).trans ((k3 32 (by decide)).trans ((k2 32 (by decide)).trans r1_32)))
    ((ks4 44 (by decide) (by decide) (by decide)).trans h44) rfl (by omega)
  have hdiv_eq : H / 3 ^ F = 3 ^ (b + T - F) := by
    have hmul : H = 3 ^ (b + T - F) * 3 ^ F := by
      change 3 ^ (b + T) = 3 ^ (b + T - F) * 3 ^ F
      rw [← pow_add]; exact congrArg (3 ^ ·) (by omega)
    rw [hmul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 3))]
  obtain ⟨s6, e6, l6, b6, r6_34, k6⟩ := step_div (d := 34) (a := 48) (b := 62) (va := H) (vb := 3 ^ F) (v := 3 ^ (b + T - F))
    (i := i) (m := m) (by omega) (by omega) (by omega) l5 b5
    ((k5 48 (by decide)).trans ((ks4 48 (by decide) (by decide) (by decide)).trans h48))
    ((k5 62 (by decide)).trans ((ks4 62 (by decide) (by decide) (by decide)).trans h62))
    hdiv_eq (by rw [← hdiv_eq]; have := Nat.div_le_self H (3 ^ F); omega)
  obtain ⟨s7, e7, l7, b7, r7_35, k7⟩ := step_const (d := 35) (c := 18) (i := i) (m := m) (by omega) l6 b6 (by omega)
  have ks7_4 : ∀ q, q ≠ 64 → q ≠ 34 → q ≠ 35 → s7.getD q 0 = s4.getD q 0 := fun q h1' h2' h3' =>
    (k7 q h3').trans ((k6 q h2').trans (k5 q h1'))
  have h18T_le : 18 * (T + 1) ≤ guvM n W e := by
    rw [hM_def]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  obtain ⟨s8, e8, l8, b8, r8_35, k8⟩ := step_mul (d := 35) (a := 35) (b := 69) (va := 18) (vb := T + 1) (v := 18 * (T + 1))
    (i := i) (m := m) (by omega) (by omega) (by omega) l7 b7 r7_35
    ((ks7_4 69 (by decide) (by decide) (by decide)).trans ((ks4 69 (by decide) (by decide) (by decide)).trans h69)) rfl (by omega)
  obtain ⟨s9, e9, l9, b9, r9_35, k9⟩ := step_mul (d := 35) (a := 35) (b := 34) (va := 18 * (T + 1)) (vb := 3 ^ (b + T - F)) (v := guvM n W e)
    (i := i) (m := m) (by omega) (by omega) (by omega) l8 b8 r8_35 ((k8 34 (by decide)).trans ((k7 34 (by decide)).trans r6_34)) rfl (by omega)
  obtain ⟨s10, e10, l10, b10, r10_65, k10⟩ := step_sub (d := 65) (a := 35) (b := 3) (va := guvM n W e) (vb := 1) (v := guvM n W e - 1)
    (i := i) (m := m) (by omega) (by omega) (by omega) l9 b9 r9_35
    ((k9 3 (by decide)).trans ((k8 3 (by decide)).trans ((ks7_4 3 (by decide) (by decide) (by decide)).trans ((ks4 3 (by decide) (by decide) (by decide)).trans h3)))) rfl (by omega)
  have ks10_s : ∀ q, q ≠ 32 → q ≠ 33 → q ≠ 61 → q ≠ 64 → q ≠ 34 → q ≠ 35 → q ≠ 65 → s10.getD q 0 = s.getD q 0 :=
    fun q h1' h2' h3' h4' h5' h6' h7' =>
      (k10 q h7').trans ((k9 q h6').trans ((k8 q h6').trans ((ks7_4 q h4' h5' h6').trans (ks4 q h1' h2' h3'))))
  obtain ⟨s11, e11, l11, b11, r11_70, k11⟩ := step_sub (d := 70) (a := 78) (b := 81) (va := W) (vb := Nat.clog 2 (size57 k)) (v := W - Nat.clog 2 (size57 k))
    (i := i) (m := m) (by omega) (by omega) (by omega) l10 b10
    ((ks10_s 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h78)
    ((ks10_s 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h81) rfl (by omega)
  have hseq := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 (seq50 e9 (seq50 e10 e11)))))))))
  refine ⟨s11, hseq, l11, b11, ?_,
    (k11 61 (by decide)).trans ((k10 61 (by decide)).trans ((k9 61 (by decide)).trans ((k8 61 (by decide)).trans ((ks7_4 61 (by decide) (by decide) (by decide)).trans r4_61)))),
    (k11 64 (by decide)).trans ((k10 64 (by decide)).trans ((k9 64 (by decide)).trans ((k8 64 (by decide)).trans ((k7 64 (by decide)).trans ((k6 64 (by decide)).trans r5_64))))),
    (k11 65 (by decide)).trans r10_65, r11_70⟩
  intro q h1' h2' h3' h4' h5'
  exact (k11 q h5').trans (ks10_s q (by omega) (by omega) h2' h3' (by omega) (by omega) h4')

set_option maxHeartbeats 600000 in
/-- Complete parameter precomputation: from `saved129` (`r237..242`), `outer117`, and `r3=1`,
populates both `GUVRegs134 N (scaleK N) y` (`r52..r70`, `r21=2`, `r28=0`) and
`ReadoutRegs135 N (scaleK N)` (`r73..r81`) in `64 * N + 250` steps, preserving
`r0..17`, `r82..R` (including `bank129`), and memory `m`. -/
theorem guvParams135_spec (R B N u : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 242 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB : 4 * N ≤ B)
    (hout : outer117 R (scaleK N) s) (h3 : s.getD 3 0 = 1)
    (hbank : bank129 (saved129 N u y.val) s) :
    ∃ rem t, evalRAMB R B guvParams135 (64 * N + 250) i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ 81 < q → t.getD q 0 = s.getD q 0) ∧
      GUVRegs134 N (scaleK N) y t ∧
      ReadoutRegs135 N (scaleK N) t := by
  let k := scaleK N
  rcases hout with ⟨_, h1, h2, _, h15⟩
  rcases hbank with ⟨h237, _, h239, h240, h241, _⟩
  obtain ⟨_, s1, e1, l1, b1, k1, r1_21, r1_22, r1_28, r1_27, r1_29, r1_73, r1_74, r1_75, r1_76, r1_77⟩ :=
    guvParams1A_135_spec R B N hm i s m hR hl hb hB h3 h240 h241
  obtain ⟨_, s2, e2, l2, b2, k2, r2_50, r2_78, r2_79, r2_80, r2_81⟩ :=
    guvParams1B_135_spec R B N hm i s1 m hR l1 b1 hB
      ((k1 1 (by omega)).trans h1) ((k1 2 (by omega)).trans h2)
      ((k1 3 (by omega)).trans h3) r1_21 r1_27 r1_29 r1_77 ((k1 237 (by omega)).trans h237)
  have hs2_21 : s2.getD 21 0 = 2 := (k2 21 (by omega)).trans r1_21
  have hs2_22 : s2.getD 22 0 = 3 := (k2 22 (by omega)).trans r1_22
  have hs2_28 : s2.getD 28 0 = 0 := (k2 28 (by omega)).trans r1_28
  have hs2_3 : s2.getD 3 0 = 1 := (k2 3 (by omega)).trans ((k1 3 (by omega)).trans h3)
  have hs2_73 : s2.getD 73 0 = 3 ^ (k - 8) := (k2 73 (by omega)).trans r1_73
  have hs2_74 : s2.getD 74 0 = 3 ^ (k - 8 + 1) := (k2 74 (by omega)).trans r1_74
  have hs2_75 : s2.getD 75 0 = 3 ^ k := (k2 75 (by omega)).trans r1_75
  have hs2_76 : s2.getD 76 0 = 3 ^ (7 * k) := (k2 76 (by omega)).trans r1_76
  have hs2_77 : s2.getD 77 0 = wx89 k := (k2 77 (by omega)).trans r1_77
  obtain ⟨_, s3, e3, l3, b3, k3, r3_51⟩ :=
    guvParams2_135_spec R B N hm i s2 m hR l2 b2 hB hs2_3
      ((k2 15 (by omega)).trans ((k1 15 (by omega)).trans h15)) hs2_21 hs2_22
      ((k2 240 (by omega)).trans ((k1 240 (by omega)).trans h240))
      ((k2 241 (by omega)).trans ((k1 241 (by omega)).trans h241))
  obtain ⟨_, s4, e4, l4, b4, k4, r4_48, r4_63, r4_66, r4_67, r4_69⟩ :=
    guvParams3A_135_spec R B N hm i s3 m hR l3 b3 hB
      ((k3 3 (by omega)).trans hs2_3) ((k3 21 (by omega)).trans hs2_21) ((k3 22 (by omega)).trans hs2_22)
      ((k3 50 (by omega)).trans r2_50) r3_51 ((k3 78 (by omega)).trans r2_78)
  obtain ⟨_, s5, e5, l5, b5, k5, r5_44, r5_62⟩ :=
    guvParams3B_135_spec R B N hm i s4 m hR l4 b4 hB
      ((k4 3 (by omega)).trans ((k3 3 (by omega)).trans hs2_3))
      ((k4 21 (by omega)).trans ((k3 21 (by omega)).trans hs2_21))
      ((k4 22 (by omega)).trans ((k3 22 (by omega)).trans hs2_22))
      r4_48 ((k4 51 (by omega)).trans r3_51) r4_63 r4_69
  have ks5_2 : ∀ q, q < 18 ∨ q = 21 ∨ q = 28 ∨ 72 < q → s5.getD q 0 = s2.getD q 0 :=
    fun q hq => (k5 q (by omega)).trans ((k4 q (by omega)).trans (k3 q (by omega)))
  obtain ⟨s6, e6, l6, b6, k6, r6_52, r6_53, r6_54, r6_55, r6_56, r6_57, r6_58, r6_59, r6_60, r6_68⟩ :=
    guvParams4A_135_spec R B N y.val hm i s5 m hR l5 b5 hB
      ((ks5_2 21 (by omega)).trans hs2_21) ((ks5_2 28 (by omega)).trans hs2_28)
      ((k5 48 (by omega)).trans r4_48) r5_62 ((k5 63 (by omega)).trans r4_63)
      ((ks5_2 77 (by omega)).trans hs2_77) ((ks5_2 78 (by omega)).trans r2_78)
      ((ks5_2 237 (by omega)).trans ((k2 237 (by omega)).trans ((k1 237 (by omega)).trans h237)))
      ((ks5_2 239 (by omega)).trans ((k2 239 (by omega)).trans ((k1 239 (by omega)).trans h239)))
  obtain ⟨s7, e7, l7, b7, k7, r7_61, r7_64, r7_65, r7_70⟩ :=
    guvParams4B_135_spec R B N hm i s6 m hR l6 b6 hB
      ((k6 3 (by decide) (by decide) (by omega)).trans ((ks5_2 3 (by omega)).trans hs2_3))
      ((k6 21 (by decide) (by decide) (by omega)).trans ((ks5_2 21 (by omega)).trans hs2_21))
      ((k6 44 (by decide) (by decide) (by omega)).trans r5_44)
      ((k6 48 (by decide) (by decide) (by omega)).trans ((k5 48 (by omega)).trans r4_48))
      ((k6 62 (by decide) (by decide) (by omega)).trans r5_62)
      ((k6 66 (by decide) (by decide) (by omega)).trans ((k5 66 (by omega)).trans r4_66))
      ((k6 69 (by decide) (by decide) (by omega)).trans ((k5 69 (by omega)).trans r4_69))
      ((k6 78 (by decide) (by decide) (by omega)).trans ((ks5_2 78 (by omega)).trans r2_78))
      ((k6 81 (by decide) (by decide) (by omega)).trans ((ks5_2 81 (by omega)).trans r2_81))
  have hseq := seq50 (seq50 e1 e2) (seq50 (seq50 e3 e4) (seq50 e5 (seq50 e6 e7)))
  have ks7_5 : ∀ q, q < 18 ∨ q = 21 ∨ q = 28 ∨ 72 < q → s7.getD q 0 = s2.getD q 0 := fun q hq =>
    (k7 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((k6 q (by omega) (by omega) (by omega)).trans (ks5_2 q (by omega)))
  have ks7_6 : ∀ q, (52 ≤ q ∧ q ≤ 60) ∨ q = 68 → s7.getD q 0 = s6.getD q 0 := fun q hq =>
    k7 q (by omega) (by omega) (by omega) (by omega) (by omega)
  have ks7_4 : ∀ q, q = 63 ∨ q = 66 ∨ q = 67 ∨ q = 69 → s7.getD q 0 = s4.getD q 0 := fun q hq =>
    (k7 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((k6 q (by omega) (by omega) (by omega)).trans (k5 q (by omega)))
  refine ⟨_, s7, budget50 hseq (by omega), l7, b7, ?_, ?_, ?_⟩
  · intro q hq
    exact (ks7_5 q (by omega)).trans ((k2 q (by omega)).trans (k1 q hq))
  · exact ⟨(ks7_5 3 (by omega)).trans hs2_3, (ks7_5 21 (by omega)).trans hs2_21,
      (ks7_5 28 (by omega)).trans hs2_28,
      (ks7_6 52 (by omega)).trans r6_52, (ks7_6 53 (by omega)).trans r6_53,
      (ks7_6 54 (by omega)).trans r6_54, (ks7_6 55 (by omega)).trans r6_55,
      (ks7_6 56 (by omega)).trans r6_56, (ks7_6 57 (by omega)).trans r6_57,
      (ks7_6 58 (by omega)).trans r6_58, (ks7_6 59 (by omega)).trans r6_59,
      (ks7_6 60 (by omega)).trans r6_60, r7_61,
      (k7 62 (by omega) (by decide) (by decide) (by decide) (by decide)).trans ((k6 62 (by decide) (by decide) (by omega)).trans r5_62),
      (ks7_4 63 (by omega)).trans r4_63, r7_64, r7_65,
      (ks7_4 66 (by omega)).trans r4_66, (ks7_4 67 (by omega)).trans r4_67,
      (ks7_6 68 (by omega)).trans r6_68, (ks7_4 69 (by omega)).trans r4_69, r7_70⟩
  · exact ⟨(ks7_5 73 (by omega)).trans hs2_73, (ks7_5 74 (by omega)).trans hs2_74,
      (ks7_5 75 (by omega)).trans hs2_75, (ks7_5 76 (by omega)).trans hs2_76,
      (ks7_5 77 (by omega)).trans hs2_77, (ks7_5 78 (by omega)).trans r2_78,
      (ks7_5 79 (by omega)).trans r2_79, (ks7_5 80 (by omega)).trans r2_80,
      (ks7_5 81 (by omega)).trans r2_81⟩

#print axioms guvParams135_spec
end Erdos78CZ16

end

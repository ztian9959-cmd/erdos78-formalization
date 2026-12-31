module

public import Mod2y133_GUVBounds
public import Mod2y116_SeedWrite

@[expose] public section

/-! End-to-end GUV extractor RAM execution: chains `bits59` (write y), `seedwrite116`
(write row seed), `pvCollect132` (PV coordinates), `towerEval131` (GUV tower), and
`progMemCopy` (copy output low bits to `N + wx89 k`).
Runs in `N + 50` steps with `4 * N ≤ B`, preserving `r0..17`, `r52..R`, and `[0, N + wx89 k)`. -/
namespace Erdos78CZ16

def GUVRegs134 (N k : ℕ)
    (y : Fin (2 ^ guvInputBits (fullNMin k) (wy89 k) (fullE k))) (s : List ℕ) : Prop :=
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
  let base := N + wx89 k + W
  s.getD 3 0 = 1 ∧ s.getD 21 0 = 2 ∧ s.getD 28 0 = 0 ∧
  s.getD 52 0 = y.val ∧
  s.getD 53 0 = N + wx89 k ∧
  s.getD 54 0 = base ∧
  s.getD 55 0 = base + 18 * H ∧
  s.getD 56 0 = base + 36 * H ∧
  s.getD 57 0 = base + 36 * H + W_in ∧
  s.getD 58 0 = base + 36 * H + 2 * W_in ∧
  s.getD 59 0 = base + 42 * H + 2 * W_in ∧
  s.getD 60 0 = W_in ∧
  s.getD 61 0 = S ∧
  s.getD 62 0 = 3 ^ F ∧
  s.getD 63 0 = 3 ^ R_pv ∧
  s.getD 64 0 = d ∧
  s.getD 65 0 = M - 1 ∧
  s.getD 66 0 = 3 ^ b ∧
  s.getD 67 0 = 3 ^ T ∧
  s.getD 68 0 = 2 * H ∧
  s.getD 69 0 = T + 1 ∧
  s.getD 70 0 = W - Nat.clog 2 (size57 k)

def guvWriteY134 : RAMProg :=
  .seq (progAdd 18 60 28)
  (.seq (progAdd 19 56 28)
  (.seq (progAdd 20 52 28)
        bits59))

def guvWriteSeed134 : RAMProg :=
  .seq (progAdd 18 61 28)
  (.seq (progAdd 19 54 28)
        seedwrite116)

def guvPVSetupA134 : RAMProg :=
  .seq (progAdd 26 58 28)
  (.seq (progAdd 27 62 28)
  (.seq (progAdd 36 63 28)
  (.seq (progAdd 37 63 28)
  (.seq (progAdd 38 62 62)
  (.seq (progAdd 39 56 28)
  (.seq (progAdd 40 57 28)
  (.seq (progAdd 41 28 28)
        (progAdd 42 58 38))))))))

def guvPVSetupB134 : RAMProg :=
  .seq (progAdd 43 66 66)
  (.seq (progAdd 43 43 43)
  (.seq (progAdd 43 43 66)
  (.seq (progAdd 43 43 66)
  (.seq (progAdd 43 54 43)
  (.seq (progAdd 44 42 38)
  (.seq (progAdd 45 64 28)
  (.seq (progAdd 46 59 28)
        (progAdd 47 65 28))))))))

def guvPVSetup134 : RAMProg := .seq guvPVSetupA134 guvPVSetupB134

def guvTowerSetup134 : RAMProg :=
  .seq (progAdd 29 58 28)
  (.seq (progAdd 30 59 28)
  (.seq (progAdd 31 54 28)
  (.seq (progAdd 33 66 28)
  (.seq (progAdd 34 67 28)
  (.seq (progAdd 47 68 28)
  (.seq (progAdd 48 55 28)
        (progAdd 50 69 28)))))))

def guvCopyOut134 : RAMProg :=
  .seq (progAdd 23 70 28)
        (progMemCopy 53 31 23 24 25 3)

def guvRunA1_134 : RAMProg := .seq guvWriteY134 guvWriteSeed134
def guvRunA2_134 : RAMProg := .seq guvPVSetup134 pvCollect132
def guvRunA134 : RAMProg := .seq guvRunA1_134 guvRunA2_134

def guvRunB134 : RAMProg :=
  .seq guvTowerSetup134
  (.seq towerEval131
        guvCopyOut134)

/-- Complete end-to-end GUV extractor RAM program. -/
def guvRun134 : RAMProg := .seq guvRunA134 guvRunB134

private lemma copy_reg_spec {R B d a z : ℕ} {i : List Bool} {s : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hz : z < R + 1) (hl : s.length = R + 1)
    (hb : RegsBound R B s) (hz0 : s.getD z 0 = 0) :
    evalRAMB R B (progAdd d a z) 1 i s m = some (0, s.set d (s.getD a 0), m) ∧
    (s.set d (s.getD a 0)).length = R + 1 ∧ RegsBound R B (s.set d (s.getD a 0)) := by
  have e := evalRAMB_add (d:=d) (a:=a) (b:=z) (f:=0) (i:=i) (m:=m) hd ha hz hb
  rw [hz0, Nat.add_zero] at e
  exact ⟨e, by simp [hl], regsBound_set hb d _ (hb ⟨a, ha⟩)⟩

private theorem guvWriteY134_spec (R B A0 W_in yval : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2) (h28 : s.getD 28 0 = 0)
    (h52 : s.getD 52 0 = yval) (h56 : s.getD 56 0 = A0) (h60 : s.getD 60 0 = W_in)
    (hcap : A0 + W_in ≤ B) :
    ∃ rem t u, evalRAMB R B guvWriteY134 (7 * W_in + 4) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ q = 21 ∨ 22 < q → t.getD q 0 = s.getD q 0) ∧
      Block61 u A0 W_in yval ∧
      ∀ addr, addr < A0 ∨ A0 + W_in ≤ addr → u.getD addr false = m.getD addr false := by
  obtain ⟨e1, l1, b1⟩ := copy_reg_spec (d:=18) (a:=60) (z:=28) (i:=i) (s:=s) (m:=m)
    (by omega) (by omega) (by omega) hl hb h28
  rw [h60] at e1 l1 b1
  set s1 := s.set 18 W_in
  obtain ⟨e2, l2, b2⟩ := copy_reg_spec (d:=19) (a:=56) (z:=28) (i:=i) (s:=s1) (m:=m)
    (by omega) (by omega) (by omega) l1 b1 ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28)
  have hs1_56 : s1.getD 56 0 = A0 := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h56
  rw [hs1_56] at e2 l2 b2
  set s2 := s1.set 19 A0
  obtain ⟨e3, l3, b3⟩ := copy_reg_spec (d:=20) (a:=52) (z:=28) (i:=i) (s:=s2) (m:=m)
    (by omega) (by omega) (by omega) l2 b2
    ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28))
  have hs2_52 : s2.getD 52 0 = yval :=
    (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h52)
  rw [hs2_52] at e3 l3 b3
  set s3 := s2.set 20 yval
  have ks3 : ∀ q, q < 18 ∨ 20 < q → s3.getD q 0 = s.getD q 0 := by
    intro q hq; dsimp only [s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega)]
  obtain ⟨_, t, u, e4, lt, bt, _, _, kt, hblk, hfr⟩ :=
    bits59_spec R B (7 * W_in + 1) A0 W_in yval i m s3 (by omega) l3 b3
      ((ks3 3 (by omega)).trans h3)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega))))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)))
      (getD_set_eq_of_lt _ _ _ (by omega))
      ((ks3 21 (by omega)).trans h21) hcap le_rfl
  refine ⟨_, t, u, budget50 (F := 7 * W_in + 4) (seq50 e1 (seq50 e2 (seq50 e3 e4))) (by omega),
    lt, bt, ?_, hblk, hfr⟩
  intro q hq
  exact (kt q (by omega) (by omega) (by omega) (by omega)).trans (ks3 q (by omega))

private theorem guvWriteSeed134_spec (R B S0 k : ℕ) (r : Fin (size57 k))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h14 : s.getD 14 0 = r.val) (h21 : s.getD 21 0 = 2) (h28 : s.getD 28 0 = 0)
    (h54 : s.getD 54 0 = S0) (h61 : s.getD 61 0 = guvSeedBits (fullNMin k) (wy89 k) (fullE k))
    (hcap : S0 + guvSeedBits (fullNMin k) (wy89 k) (fullE k) ≤ B) :
    let S := guvSeedBits (fullNMin k) (wy89 k) (fullE k)
    let e := fullE k
    let kF := guvKF (fullNMin k) (wy89 k) e
    let k0 := guvK0 (wy89 k) e
    let sd := binSeedEquiv kF k0 (rowSeed40 (2 ^ S) r.val)
    ∃ rem t u, evalRAMB R B guvWriteSeed134 (7 * S + 4) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ q = 21 ∨ 22 < q → t.getD q 0 = s.getD q 0) ∧
      MemBinField u (S0 + 6 * 3 ^ k0) kF sd.1 ∧ Triple62 u S0 k0 sd.2 ∧
      ∀ addr, addr < S0 ∨ S0 + S ≤ addr → u.getD addr false = m.getD addr false := by
  intro S e kF k0 sd
  obtain ⟨e1, l1, b1⟩ := copy_reg_spec (d:=18) (a:=61) (z:=28) (i:=i) (s:=s) (m:=m)
    (by omega) (by omega) (by omega) hl hb h28
  rw [h61] at e1 l1 b1
  set s1 := s.set 18 S
  obtain ⟨e2, l2, b2⟩ := copy_reg_spec (d:=19) (a:=54) (z:=28) (i:=i) (s:=s1) (m:=m)
    (by omega) (by omega) (by omega) l1 b1 ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28)
  have hs1_54 : s1.getD 54 0 = S0 := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h54
  rw [hs1_54] at e2 l2 b2
  set s2 := s1.set 19 S0
  have ks2 : ∀ q, q < 18 ∨ 19 < q → s2.getD q 0 = s.getD q 0 := by
    intro q hq; dsimp only [s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega)]
  obtain ⟨_, t, u, e3, lt, bt, _, _, _, _, _, kt, _, _, hfr, hfld, htr⟩ :=
    seedwrite116_spec R B S0 k r i m s2 (by omega) l2 b2
      ((ks2 3 (by omega)).trans h3) ((ks2 21 (by omega)).trans h21)
      ((ks2 14 (by omega)).trans h14)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)))
      (getD_set_eq_of_lt _ _ _ (by omega)) hcap
  refine ⟨_, t, u, budget50 (F := 7 * S + 4) (seq50 e1 (seq50 e2 e3)) (by omega),
    lt, bt, ?_, hfld, htr, hfr⟩
  intro q hq
  exact (kt q (by omega) (by omega) (by omega) (by omega)).trans (ks2 q (by omega))

private theorem guvPVSetupA134_spec (R B A0 A1 U pF pR : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h28 : s.getD 28 0 = 0) (h56 : s.getD 56 0 = A0) (h57 : s.getD 57 0 = A1)
    (h58 : s.getD 58 0 = U) (h62 : s.getD 62 0 = pF) (h63 : s.getD 63 0 = pR)
    (hcU : U + 2 * pF ≤ B) :
    ∃ rem t, evalRAMB R B guvPVSetupA134 9 i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      t.getD 26 0 = U ∧ t.getD 27 0 = pF ∧
      t.getD 36 0 = pR ∧ t.getD 37 0 = pR ∧ t.getD 38 0 = 2 * pF ∧
      t.getD 39 0 = A0 ∧ t.getD 40 0 = A1 ∧ t.getD 41 0 = 0 ∧
      t.getD 42 0 = U + 2 * pF ∧
      ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 42 < q → t.getD q 0 = s.getD q 0 := by
  have step_cp : ∀ (d0 a0 : ℕ) (r0 : List ℕ), d0 < R + 1 → a0 < R + 1 →
      r0.length = R + 1 → RegsBound R B r0 → r0.getD 28 0 = 0 →
      evalRAMB R B (progAdd d0 a0 28) 1 i r0 m = some (0, r0.set d0 (r0.getD a0 0), m) ∧
      (r0.set d0 (r0.getD a0 0)).length = R + 1 ∧ RegsBound R B (r0.set d0 (r0.getD a0 0)) :=
    fun d0 a0 r0 hd ha hl0 hb0 hz => copy_reg_spec hd ha (by omega) hl0 hb0 hz
  obtain ⟨e1, l1, b1⟩ := step_cp 26 58 s (by omega) (by omega) hl hb h28; rw [h58] at e1 l1 b1; set s1 := s.set 26 U
  have g1 : ∀ q, q ≠ 26 → s1.getD q 0 = s.getD q 0 := fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)
  obtain ⟨e2, l2, b2⟩ := step_cp 27 62 s1 (by omega) (by omega) l1 b1 ((g1 28 (by decide)).trans h28)
  rw [(g1 62 (by decide)).trans h62] at e2 l2 b2; set s2 := s1.set 27 pF
  have g2 : ∀ q, q ≠ 26 → q ≠ 27 → s2.getD q 0 = s.getD q 0 := fun q h1 h2 => (getD_set_ne_of_ne _ _ _ _ (Ne.symm h2)).trans (g1 q h1)
  obtain ⟨e3, l3, b3⟩ := step_cp 36 63 s2 (by omega) (by omega) l2 b2 ((g2 28 (by decide) (by decide)).trans h28)
  rw [(g2 63 (by decide) (by decide)).trans h63] at e3 l3 b3; set s3 := s2.set 36 pR
  have g3 : ∀ q, q ≠ 26 → q ≠ 27 → q ≠ 36 → s3.getD q 0 = s.getD q 0 := fun q h1 h2 h3 => (getD_set_ne_of_ne _ _ _ _ (Ne.symm h3)).trans (g2 q h1 h2)
  obtain ⟨e4, l4, b4⟩ := step_cp 37 63 s3 (by omega) (by omega) l3 b3 ((g3 28 (by decide) (by decide) (by decide)).trans h28)
  rw [(g3 63 (by decide) (by decide) (by decide)).trans h63] at e4 l4 b4; set s4 := s3.set 37 pR
  have g4 : ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 37 < q → s4.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g3 q (by omega) (by omega) (by omega))
  have e5 := evalRAMB_add (d:=38) (a:=62) (b:=62) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b4
  rw [(g4 62 (by omega)).trans h62] at e5
  set s5 := s4.set 38 (pF + pF); have l5 : s5.length = R + 1 := by simp [s5, l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 38 (pF + pF) (by omega)
  have g5 : ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 38 < q → s5.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g4 q (by omega))
  obtain ⟨e6, l6, b6⟩ := step_cp 39 56 s5 (by omega) (by omega) l5 b5 ((g5 28 (by omega)).trans h28)
  rw [(g5 56 (by omega)).trans h56] at e6 l6 b6; set s6 := s5.set 39 A0
  have g6 : ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 39 < q → s6.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g5 q (by omega))
  obtain ⟨e7, l7, b7⟩ := step_cp 40 57 s6 (by omega) (by omega) l6 b6 ((g6 28 (by omega)).trans h28)
  rw [(g6 57 (by omega)).trans h57] at e7 l7 b7; set s7 := s6.set 40 A1
  have g7 : ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 40 < q → s7.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g6 q (by omega))
  obtain ⟨e8, l8, b8⟩ := step_cp 41 28 s7 (by omega) (by omega) l7 b7 ((g7 28 (by omega)).trans h28)
  rw [(g7 28 (by omega)).trans h28] at e8 l8 b8; set s8 := s7.set 41 0
  have g8 : ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 41 < q → s8.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g7 q (by omega))
  have hs8_38 : s8.getD 38 0 = pF + pF := by
    dsimp only [s8, s7, s6]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  have e9 := evalRAMB_add (d:=42) (a:=58) (b:=38) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b8
  rw [(g8 58 (by omega)).trans h58, hs8_38] at e9
  set s9 := s8.set 42 (U + (pF + pF)); have l9 : s9.length = R + 1 := by simp [s9, l8]
  have b9 : RegsBound R B s9 := regsBound_set b8 42 _ (by omega)
  have hrunA := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 e9)))))))
  refine ⟨_, s9, hrunA, l9, b9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s9, s8, s7, s6, s5, s4, s3, s2]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9, s8, s7, s6, s5, s4, s3]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9, s8, s7, s6, s5, s4]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9, s8, s7, s6, s5]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide), hs8_38]; omega
  · dsimp only [s9, s8, s7]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9, s8]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · rw [getD_set_eq_of_lt _ _ _ (by omega)]; omega
  · intro q hq; exact (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g8 q (by omega))

private theorem guvPVSetupB134_spec (R B S0 U dst pF d M1 pb : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h28 : s.getD 28 0 = 0) (h38 : s.getD 38 0 = 2 * pF) (h42 : s.getD 42 0 = U + 2 * pF)
    (h54 : s.getD 54 0 = S0) (h59 : s.getD 59 0 = dst) (h64 : s.getD 64 0 = d)
    (h65 : s.getD 65 0 = M1) (h66 : s.getD 66 0 = pb)
    (hcU : U + 4 * pF ≤ B) (hcS : S0 + 6 * pb ≤ B) :
    ∃ rem t, evalRAMB R B guvPVSetupB134 9 i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      t.getD 43 0 = S0 + 6 * pb ∧ t.getD 44 0 = U + 2 * pF + 2 * pF ∧
      t.getD 45 0 = d ∧ t.getD 46 0 = dst ∧ t.getD 47 0 = M1 ∧
      ∀ q, q < 43 ∨ 47 < q → t.getD q 0 = s.getD q 0 := by
  have step_cp : ∀ (d0 a0 : ℕ) (r0 : List ℕ), d0 < R + 1 → a0 < R + 1 →
      r0.length = R + 1 → RegsBound R B r0 → r0.getD 28 0 = 0 →
      evalRAMB R B (progAdd d0 a0 28) 1 i r0 m = some (0, r0.set d0 (r0.getD a0 0), m) ∧
      (r0.set d0 (r0.getD a0 0)).length = R + 1 ∧ RegsBound R B (r0.set d0 (r0.getD a0 0)) :=
    fun d0 a0 r0 hd ha hl0 hb0 hz => copy_reg_spec hd ha (by omega) hl0 hb0 hz
  have e1 := evalRAMB_add (d:=43) (a:=66) (b:=66) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) hb
  rw [h66] at e1
  set s1 := s.set 43 (pb + pb); have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 43 _ (by omega)
  have e2 := evalRAMB_add (d:=43) (a:=43) (b:=43) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b1
  rw [getD_set_eq_of_lt _ _ _ (by omega)] at e2
  set s2 := s1.set 43 ((pb + pb) + (pb + pb)); have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 43 _ (by omega)
  have g2 : ∀ q, q ≠ 43 → s2.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)).trans (getD_set_ne_of_ne _ _ _ _ (Ne.symm hq))
  have e3 := evalRAMB_add (d:=43) (a:=43) (b:=66) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b2
  rw [getD_set_eq_of_lt _ _ _ (by omega), (g2 66 (by decide)).trans h66] at e3
  set s3 := s2.set 43 ((pb + pb) + (pb + pb) + pb); have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 43 _ (by omega)
  have e4 := evalRAMB_add (d:=43) (a:=43) (b:=66) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b3
  rw [getD_set_eq_of_lt _ _ _ (by omega), (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g2 66 (by decide)).trans h66)] at e4
  set s4 := s3.set 43 ((pb + pb) + (pb + pb) + pb + pb); have l4 : s4.length = R + 1 := by simp [s4, l3]
  have b4 : RegsBound R B s4 := regsBound_set b3 43 _ (by omega)
  have e5 := evalRAMB_add (d:=43) (a:=54) (b:=43) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b4
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g2 54 (by decide)).trans h54)),
      getD_set_eq_of_lt _ _ _ (by omega)] at e5
  set s5 := s4.set 43 (S0 + ((pb + pb) + (pb + pb) + pb + pb)); have l5 : s5.length = R + 1 := by simp [s5, l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 43 _ (by omega)
  have g5 : ∀ q, q ≠ 43 → s5.getD q 0 = s.getD q 0 := fun q hq => by
    dsimp only [s5, s4, s3]
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm hq), getD_set_ne_of_ne _ _ _ _ (Ne.symm hq),
        getD_set_ne_of_ne _ _ _ _ (Ne.symm hq), g2 q hq]
  have e6 := evalRAMB_add (d:=44) (a:=42) (b:=38) (f:=0) (i:=i) (m:=m) (by omega) (by omega) (by omega) b5
  rw [(g5 42 (by decide)).trans h42, (g5 38 (by decide)).trans h38] at e6
  set s6 := s5.set 44 (U + 2 * pF + 2 * pF); have l6 : s6.length = R + 1 := by simp [s6, l5]
  have b6 : RegsBound R B s6 := regsBound_set b5 44 _ (by omega)
  have g6 : ∀ q, q < 43 ∨ 44 < q → s6.getD q 0 = s.getD q 0 := fun q hq =>
    (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g5 q (by omega))
  obtain ⟨e7, l7, b7⟩ := step_cp 45 64 s6 (by omega) (by omega) l6 b6 ((g6 28 (by omega)).trans h28)
  rw [(g6 64 (by omega)).trans h64] at e7 l7 b7; set s7 := s6.set 45 d
  obtain ⟨e8, l8, b8⟩ := step_cp 46 59 s7 (by omega) (by omega) l7 b7 ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g6 28 (by omega)).trans h28))
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g6 59 (by omega)).trans h59)] at e8 l8 b8; set s8 := s7.set 46 dst
  obtain ⟨e9, l9, b9⟩ := step_cp 47 65 s8 (by omega) (by omega) l8 b8
    ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g6 28 (by omega)).trans h28)))
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((g6 65 (by omega)).trans h65))] at e9 l9 b9
  set s9 := s8.set 47 M1
  have hrunB := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 e9)))))))
  refine ⟨_, s9, hrunB, l9, b9, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s9, s8, s7, s6]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]; omega
  · dsimp only [s9, s8, s7]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9, s8]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s9]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · exact getD_set_eq_of_lt _ _ _ (by omega)
  · intro q hq; dsimp only [s9, s8, s7]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega)]
    exact g6 q (by omega)

private theorem guvPVSetup134_spec (R B S0 A0 A1 U dst pF pR d M1 pb : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h28 : s.getD 28 0 = 0) (h54 : s.getD 54 0 = S0) (h56 : s.getD 56 0 = A0)
    (h57 : s.getD 57 0 = A1) (h58 : s.getD 58 0 = U) (h59 : s.getD 59 0 = dst)
    (h62 : s.getD 62 0 = pF) (h63 : s.getD 63 0 = pR) (h64 : s.getD 64 0 = d)
    (h65 : s.getD 65 0 = M1) (h66 : s.getD 66 0 = pb)
    (hcU : U + 4 * pF ≤ B) (hcS : S0 + 6 * pb ≤ B) :
    ∃ rem t, evalRAMB R B guvPVSetup134 18 i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      t.getD 26 0 = U ∧ t.getD 27 0 = pF ∧
      t.getD 36 0 = pR ∧ t.getD 37 0 = pR ∧ t.getD 38 0 = 2 * pF ∧
      t.getD 39 0 = A0 ∧ t.getD 40 0 = A1 ∧ t.getD 41 0 = 0 ∧
      t.getD 42 0 = U + 2 * pF ∧ t.getD 43 0 = S0 + 6 * pb ∧
      t.getD 44 0 = U + 2 * pF + 2 * pF ∧ t.getD 45 0 = d ∧
      t.getD 46 0 = dst ∧ t.getD 47 0 = M1 ∧
      ∀ q, q < 26 ∨ (27 < q ∧ q < 36) ∨ 47 < q → t.getD q 0 = s.getD q 0 := by
  obtain ⟨_, sA, eA, lA, bA, r26, r27, r36, r37, r38, r39, r40, r41, r42, kA⟩ :=
    guvPVSetupA134_spec R B A0 A1 U pF pR i s m hR hl hb h28 h56 h57 h58 h62 h63 (by omega)
  obtain ⟨_, sB, eB, lB, bB, r43, r44, r45, r46, r47, kB⟩ :=
    guvPVSetupB134_spec R B S0 U dst pF d M1 pb i sA m hR lA bA
      ((kA 28 (by omega)).trans h28) r38 r42
      ((kA 54 (by omega)).trans h54) ((kA 59 (by omega)).trans h59)
      ((kA 64 (by omega)).trans h64) ((kA 65 (by omega)).trans h65)
      ((kA 66 (by omega)).trans h66) hcU hcS
  refine ⟨_, sB, seq50 eA eB, lB, bB,
    (kB 26 (by omega)).trans r26, (kB 27 (by omega)).trans r27,
    (kB 36 (by omega)).trans r36, (kB 37 (by omega)).trans r37,
    (kB 38 (by omega)).trans r38, (kB 39 (by omega)).trans r39,
    (kB 40 (by omega)).trans r40, (kB 41 (by omega)).trans r41,
    (kB 42 (by omega)).trans r42, r43, r44, r45, r46, r47,
    fun q hq => (kB q (by omega)).trans (kA q (by omega))⟩

private theorem guvTowerSetup134_spec (R B U dst S0 pb pT twoH S1 T1 : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (h28 : s.getD 28 0 = 0) (h54 : s.getD 54 0 = S0) (h55 : s.getD 55 0 = S1)
    (h58 : s.getD 58 0 = U) (h59 : s.getD 59 0 = dst) (h66 : s.getD 66 0 = pb)
    (h67 : s.getD 67 0 = pT) (h68 : s.getD 68 0 = twoH) (h69 : s.getD 69 0 = T1) :
    ∃ rem t, evalRAMB R B guvTowerSetup134 8 i s m = some (rem, t, m) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      t.getD 29 0 = U ∧ t.getD 30 0 = dst ∧ t.getD 31 0 = S0 ∧
      t.getD 33 0 = pb ∧ t.getD 34 0 = pT ∧ t.getD 47 0 = twoH ∧
      t.getD 48 0 = S1 ∧ t.getD 50 0 = T1 ∧
      ∀ q, q < 29 ∨ q = 32 ∨ (34 < q ∧ q < 47) ∨ q = 49 ∨ 50 < q → t.getD q 0 = s.getD q 0 := by
  have step_cp : ∀ (d0 a0 : ℕ) (r0 : List ℕ), d0 < R + 1 → a0 < R + 1 →
      r0.length = R + 1 → RegsBound R B r0 → r0.getD 28 0 = 0 →
      evalRAMB R B (progAdd d0 a0 28) 1 i r0 m = some (0, r0.set d0 (r0.getD a0 0), m) ∧
      (r0.set d0 (r0.getD a0 0)).length = R + 1 ∧ RegsBound R B (r0.set d0 (r0.getD a0 0)) :=
    fun d0 a0 r0 hd ha hl0 hb0 hz => copy_reg_spec hd ha (by omega) hl0 hb0 hz
  obtain ⟨e1, l1, b1⟩ := step_cp 29 58 s (by omega) (by omega) hl hb h28; rw [h58] at e1 l1 b1; set s1 := s.set 29 U
  have g1 : ∀ q, q ≠ 29 → s1.getD q 0 = s.getD q 0 := fun q hq => getD_set_ne_of_ne _ _ _ _ (Ne.symm hq)
  obtain ⟨e2, l2, b2⟩ := step_cp 30 59 s1 (by omega) (by omega) l1 b1 ((g1 28 (by decide)).trans h28)
  rw [(g1 59 (by decide)).trans h59] at e2 l2 b2; set s2 := s1.set 30 dst
  have g2 : ∀ q, q < 29 ∨ 30 < q → s2.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g1 q (by omega))
  obtain ⟨e3, l3, b3⟩ := step_cp 31 54 s2 (by omega) (by omega) l2 b2 ((g2 28 (by omega)).trans h28)
  rw [(g2 54 (by omega)).trans h54] at e3 l3 b3; set s3 := s2.set 31 S0
  have g3 : ∀ q, q < 29 ∨ 31 < q → s3.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g2 q (by omega))
  obtain ⟨e4, l4, b4⟩ := step_cp 33 66 s3 (by omega) (by omega) l3 b3 ((g3 28 (by omega)).trans h28)
  rw [(g3 66 (by omega)).trans h66] at e4 l4 b4; set s4 := s3.set 33 pb
  have g4 : ∀ q, q < 29 ∨ q = 32 ∨ 33 < q → s4.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g3 q (by omega))
  obtain ⟨e5, l5, b5⟩ := step_cp 34 67 s4 (by omega) (by omega) l4 b4 ((g4 28 (by omega)).trans h28)
  rw [(g4 67 (by omega)).trans h67] at e5 l5 b5; set s5 := s4.set 34 pT
  have g5 : ∀ q, q < 29 ∨ q = 32 ∨ 34 < q → s5.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g4 q (by omega))
  obtain ⟨e6, l6, b6⟩ := step_cp 47 68 s5 (by omega) (by omega) l5 b5 ((g5 28 (by omega)).trans h28)
  rw [(g5 68 (by omega)).trans h68] at e6 l6 b6; set s6 := s5.set 47 twoH
  have g6 : ∀ q, q < 29 ∨ q = 32 ∨ (34 < q ∧ q < 47) ∨ 47 < q → s6.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g5 q (by omega))
  obtain ⟨e7, l7, b7⟩ := step_cp 48 55 s6 (by omega) (by omega) l6 b6 ((g6 28 (by omega)).trans h28)
  rw [(g6 55 (by omega)).trans h55] at e7 l7 b7; set s7 := s6.set 48 S1
  have g7 : ∀ q, q < 29 ∨ q = 32 ∨ (34 < q ∧ q < 47) ∨ 48 < q → s7.getD q 0 = s.getD q 0 := fun q hq => (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g6 q (by omega))
  obtain ⟨e8, l8, b8⟩ := step_cp 50 69 s7 (by omega) (by omega) l7 b7 ((g7 28 (by omega)).trans h28)
  rw [(g7 69 (by omega)).trans h69] at e8 l8 b8; set s8 := s7.set 50 T1
  have hrun := seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8))))))
  refine ⟨_, s8, hrun, l8, b8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s8, s7, s6, s5, s4, s3, s2]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8, s7, s6, s5, s4, s3]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8, s7, s6, s5, s4]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8, s7, s6, s5]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8, s7, s6]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8, s7]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s8]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · exact getD_set_eq_of_lt _ _ _ (by omega)
  · intro q hq; exact (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (g7 q (by omega))

private theorem guvCopyOut134_spec (R B out_dest src len : ℕ)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s) (hB1 : 1 ≤ B)
    (h3 : s.getD 3 0 = 1) (h28 : s.getD 28 0 = 0)
    (h31 : s.getD 31 0 = src) (h53 : s.getD 53 0 = out_dest) (h70 : s.getD 70 0 = len)
    (hdisj : out_dest + len ≤ src ∨ src + len ≤ out_dest)
    (hcap_d : out_dest + len ≤ B) (hcap_s : src + len ≤ B) :
    ∃ rem t u, evalRAMB R B guvCopyOut134 (7 * len + 2) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 23 ∨ 25 < q → t.getD q 0 = s.getD q 0) ∧
      (∀ j < len, u.getD (out_dest + j) false = m.getD (src + j) false) ∧
      ∀ addr, addr < out_dest ∨ out_dest + len ≤ addr → u.getD addr false = m.getD addr false := by
  obtain ⟨e1, l1, b1⟩ := copy_reg_spec (d:=23) (a:=70) (z:=28) (i:=i) (s:=s) (m:=m)
    (by omega) (by omega) (by omega) hl hb h28
  rw [h70] at e1 l1 b1
  set s1 := s.set 23 len
  obtain ⟨_, t, u, e2, _, lt, bt, _, kt, hcp, hfr⟩ :=
    progMemCopy_spec R B 53 31 23 24 25 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun q => q < 23 ∨ 25 < q) (by decide) (by decide) (by decide)
      out_dest src len (7 * len + 1) hdisj i s1 m l1 b1 (by omega) hB1
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h53)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h31)
      (getD_set_eq_of_lt _ _ _ (by omega))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h3) le_rfl
  refine ⟨_, t, u, budget50 (F := 7 * len + 2) (seq50 e1 e2) (by omega), lt, bt, ?_, hcp, hfr⟩
  intro q hq
  exact (kt q hq).trans (getD_set_ne_of_ne _ _ _ _ (by omega))

private lemma guvM_mul_width (n W e : ℕ) (hF : guvKF n W e ≤ guvK0 W e + guvT W) :
    guvM n W e * (2 * 3 ^ guvKF n W e) = (guvT W + 1) * (18 * (2 * 3 ^ (guvK0 W e + guvT W))) := by
  have hpow : 3 ^ (guvK0 W e + guvT W - guvKF n W e) * 3 ^ guvKF n W e = 3 ^ (guvK0 W e + guvT W) := by
    rw [← pow_add]; congr 1; omega
  unfold guvM
  calc 18 * (guvT W + 1) * 3 ^ (guvK0 W e + guvT W - guvKF n W e) * (2 * 3 ^ guvKF n W e)
      = (guvT W + 1) * (18 * (2 * (3 ^ (guvK0 W e + guvT W - guvKF n W e) * 3 ^ guvKF n W e))) := by ring
    _ = (guvT W + 1) * (18 * (2 * 3 ^ (guvK0 W e + guvT W))) := by rw [hpow]

private lemma buf71_of_addrs {L A1 U D W : ℕ} {s : List ℕ}
    (h39 : s.getD 39 0 = L) (h40 : s.getD 40 0 = A1) (hA1 : A1 = L + D * W) (hU : U = L + 2 * (D * W)) :
    buf71 L U D W s := by
  unfold buf71; rw [h39, h40, hA1, hU]; exact ⟨le_rfl, by omega, Or.inl le_rfl, by omega, by omega⟩

private theorem guvRunA1_134_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (r : Fin (size57 (scaleK N)))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hB : 4 * N ≤ B) (h14 : s.getD 14 0 = r.val) (hG : GUVRegs134 N (scaleK N) y s) :
    let k := scaleK N
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let T := guvT W
    let H := 3 ^ (b + T)
    let W_in := guvInputBits n W e
    let S := guvSeedBits n W e
    let base := N + wx89 k + W
    let A0 := base + 36 * H
    ∃ rem t u, evalRAMB R B guvRunA1_134 (7 * W_in + 4 + (7 * S + 4)) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ q = 21 ∨ 22 < q → t.getD q 0 = s.getD q 0) ∧
      (∀ l : Fin (3 ^ guvR n), MemBinField u (A0 + l.val * (2 * 3 ^ F)) F (binInputEquiv F (guvR n) y l)) ∧
      MemBinField u (base + 6 * 3 ^ b) F (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).1 ∧
      Triple62 u base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 ∧
      ∀ addr < base, u.getD addr false = m.getD addr false := by
  intro k n W e F b T H W_in S base A0
  obtain ⟨hF_le, hmem_N0, _⟩ := guvBounds133 N hm
  have hF_le' : F ≤ b + T := hF_le
  have hmem_N : 42 * H + 2 * W_in + 36 * (T + 1) * H < N := hmem_N0
  have hsc := scale_params_lt_N hm
  have hwx_N : wx89 k < N := hsc.2.1
  have hW_N : W < N := hsc.2.2.1
  rcases hG with ⟨h3, h21, h28, h52, _, h54, _, h56, _, _, _, h60, h61, _⟩
  have h3b_le : 3 ^ b ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
  have h3F_le : 3 ^ F ≤ H := Nat.pow_le_pow_right (by decide) hF_le'
  have hWin_eq : 3 ^ guvR n * (2 * 3 ^ F) = W_in := by dsimp only [W_in, guvInputBits]; rw [pow_add]; ring
  have hbase_lt : base < 3 * N := by dsimp only [base]; omega
  have hS_le_18H : S ≤ 18 * H := by have : S = 2 * 3 ^ F + 6 * 3 ^ b := rfl; omega
  obtain ⟨_, s1, m1, e1, l1, b1, k1, hblk_y, hm1_fr⟩ :=
    guvWriteY134_spec R B A0 W_in y.val i s m hR hl hb h3 h21 h28 h52 h56 h60 (by dsimp only [A0]; omega)
  obtain ⟨_, s2, m2, e2, l2, b2, k2, hfld_x, htr_sd, hm2_fr⟩ :=
    guvWriteSeed134_spec R B base k r i s1 m1 hR l1 b1
      ((k1 3 (by omega)).trans h3) ((k1 14 (by omega)).trans h14)
      ((k1 21 (by omega)).trans h21) ((k1 28 (by omega)).trans h28)
      ((k1 54 (by omega)).trans h54) ((k1 61 (by omega)).trans h61) (by change base + S ≤ B; omega)
  refine ⟨_, s2, m2, seq50 e1 e2, l2, b2, fun q hq => (k2 q hq).trans (k1 q hq), ?_, hfld_x, htr_sd, ?_⟩
  · intro l idx
    have h1 : (l.val + 1) * (2 * 3 ^ F) ≤ W_in := by rw [← hWin_eq]; exact Nat.mul_le_mul_right _ l.isLt
    have h2 : l.val * (2 * 3 ^ F) + 2 * 3 ^ F = (l.val + 1) * (2 * 3 ^ F) := by ring
    have hidx := idx.isLt
    rw [hm2_fr _ (Or.inr (by change base + S ≤ A0 + l.val * (2 * 3 ^ F) + idx.val; dsimp only [A0]; omega))]
    exact input61 F (guvR n) y m1 A0 hblk_y l idx
  · intro addr haddr
    rw [hm2_fr addr (Or.inl haddr), hm1_fr addr (Or.inl (by dsimp only [A0]; omega))]

set_option maxHeartbeats 600000 in
private theorem guvRunA2_134_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (r : Fin (size57 (scaleK N)))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hB : 4 * N ≤ B) (hG : GUVRegs134 N (scaleK N) y s) :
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
    let base := N + wx89 k + W
    let A0 := base + 36 * H
    let dst := base + 42 * H + 2 * W_in
    (∀ l : Fin (3 ^ R_pv), MemBinField m (A0 + l.val * (2 * 3 ^ F)) F (binInputEquiv F R_pv y l)) →
    MemBinField m (base + 6 * 3 ^ b) F (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).1 →
    Triple62 m base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 →
    ∃ rem t u, evalRAMB R B guvRunA2_134 (18 + pvCollectCost132 F R_pv d M) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ q = 21 ∨ q = 28 ∨ 51 < q → t.getD q 0 = s.getD q 0) ∧
      (∀ idx : Fin M, MemBinField u (dst + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx)) ∧
      Triple62 u base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 ∧
      ∀ addr < base, u.getD addr false = m.getD addr false := by
  intro k n W e F b T R_pv H W_in M S d base A0 dst hm_arr hfld_x htr_sd
  obtain ⟨hF_le, hmem_N0, _⟩ := guvBounds133 N hm
  have hF_le' : F ≤ b + T := hF_le
  have hmem_N : 42 * H + 2 * W_in + 36 * (T + 1) * H < N := hmem_N0
  have h36_eq : (T + 1) * (18 * (2 * H)) = 36 * (T + 1) * H := by ring
  have hsc := scale_params_lt_N hm
  have hwx_N : wx89 k < N := hsc.2.1
  have hW_N : W < N := hsc.2.2.1
  rcases hG with ⟨h3, h21, h28, _, _, h54, _, h56, h57, h58, h59, _, _, h62, h63, h64, h65, h66, _⟩
  set A1 := base + 36 * H + W_in
  set U := base + 36 * H + 2 * W_in
  have h3b_le : 3 ^ b ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
  have h3F_le : 3 ^ F ≤ H := Nat.pow_le_pow_right (by decide) hF_le'
  have hM_eq : M * (2 * 3 ^ F) = (T + 1) * (18 * (2 * H)) := guvM_mul_width n W e hF_le'
  have hWin_eq : 3 ^ R_pv * (2 * 3 ^ F) = W_in := by dsimp only [W_in, guvInputBits]; rw [pow_add]; ring
  have hbase_lt : base < 3 * N := by dsimp only [base]; omega
  obtain ⟨_, s3, e3, l3, b3, r26, r27, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, k3⟩ :=
    guvPVSetup134_spec R B base A0 A1 U dst (3 ^ F) (3 ^ R_pv) d (M - 1) (3 ^ b) i s m
      hR hl hb h28 h54 h56 h57 h58 h59 h62 h63 h64 h65 h66 (by dsimp only [U]; omega) (by omega)
  have hbuf3 : buf71 A0 U (3 ^ R_pv) (2 * 3 ^ F) s3 :=
    buf71_of_addrs r39 r40 (by rw [hWin_eq]) (by rw [hWin_eq])
  have hm_arr3 : arr71 F R_pv 0 (binInputEquiv F R_pv y) s3 m := by
    intro l idx; rw [r39]; exact hm_arr l idx
  obtain ⟨_, s4, m4, e4, l4, b4, k4, hm4_pv, hm4_fr⟩ :=
    pvCollect114_spec R B A0 U (base + 6 * 3 ^ b) dst k (pvCollectCost132 F R_pv d M) y r i s3 m
      (by omega) l3 b3
      ((k3 3 (by omega)).trans h3) ((k3 21 (by omega)).trans h21)
      r26 r27 ((k3 28 (by omega)).trans h28)
      r36 r37 r38 r41 r42 r43 r44 r45 r46 r47 hbuf3
      (by change U + 3 * (2 * 3 ^ F) ≤ B; dsimp only [U]; omega)
      (by change dst + M * (2 * 3 ^ F) ≤ B; rw [hM_eq]; dsimp only [dst]; omega)
      (by change base + 6 * 3 ^ b + 2 * 3 ^ F ≤ A0; dsimp only [A0]; omega)
      (Or.inr (by change U + 3 * (2 * 3 ^ F) ≤ dst; dsimp only [U, dst]; omega))
      (Or.inr (by change base + 6 * 3 ^ b + 2 * 3 ^ F ≤ dst; dsimp only [dst]; omega))
      hfld_x hm_arr3 le_rfl
  have hm4_tr : Triple62 m4 base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 := by
    have h6_le_A0 : base + 6 * 3 ^ b ≤ A0 :=
      Nat.add_le_add_left (Nat.mul_le_mul (by decide : 6 ≤ 36) h3b_le) base
    have hA0_le_dst : A0 ≤ dst := by
      show base + 36 * H ≤ base + 42 * H + 2 * W_in
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right H (by decide : 36 ≤ 42)) base)
        (Nat.le_add_right _ _)
    have hks : ∀ addr, base ≤ addr → addr < base + 6 * 3 ^ b → m4.getD addr false = m.getD addr false := fun addr _ h2 =>
      hm4_fr addr (Or.inl (lt_of_lt_of_le h2 h6_le_A0))
        (Or.inl (lt_of_lt_of_le h2 (le_trans h6_le_A0 hA0_le_dst)))
    exact ⟨fun idx => by rw [hks _ (by omega) (by have := idx.isLt; omega)]; exact htr_sd.1 idx,
           fun idx => by rw [hks _ (by omega) (by have := idx.isLt; omega)]; exact htr_sd.2.1 idx,
           fun idx => by rw [hks _ (by omega) (by have := idx.isLt; omega)]; exact htr_sd.2.2 idx⟩
  refine ⟨_, s4, m4, seq50 e3 e4, l4, b4, fun q hq => (k4 q (by omega)).trans (k3 q (by omega)),
    hm4_pv, hm4_tr, ?_⟩
  intro addr haddr
  have hbase_le_A0 : base ≤ A0 := Nat.le_add_right base (36 * H)
  have hbase_le_dst : base ≤ dst := Nat.le_trans (Nat.le_add_right base (42 * H)) (Nat.le_add_right _ _)
  exact hm4_fr addr (Or.inl (lt_of_lt_of_le haddr hbase_le_A0)) (Or.inl (lt_of_lt_of_le haddr hbase_le_dst))

private theorem guvRunA134_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (r : Fin (size57 (scaleK N)))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hB : 4 * N ≤ B) (h14 : s.getD 14 0 = r.val) (hG : GUVRegs134 N (scaleK N) y s) :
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
    let base := N + wx89 k + W
    let dst := base + 42 * H + 2 * W_in
    ∃ rem t u, evalRAMB R B guvRunA134
        (7 * W_in + 4 + (7 * S + 4) + 18 + pvCollectCost132 F R_pv d M) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ q = 21 ∨ q = 28 ∨ 51 < q → t.getD q 0 = s.getD q 0) ∧
      (∀ idx : Fin M, MemBinField u (dst + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx)) ∧
      Triple62 u base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 ∧
      ∀ addr < base, u.getD addr false = m.getD addr false := by
  intro k n W e F b T R_pv H W_in M S d base dst
  obtain ⟨_, s1, m1, e1, l1, b1, k1, hm1_arr, hm1_x, hm1_tr, hm1_fr⟩ :=
    guvRunA1_134_spec R B N hm y r i s m hR hl hb hB h14 hG
  have hG1 : GUVRegs134 N k y s1 := by
    unfold GUVRegs134 at hG ⊢
    simp only [k1 3 (by omega), k1 21 (by omega), k1 28 (by omega),
      k1 52 (by omega), k1 53 (by omega), k1 54 (by omega), k1 55 (by omega),
      k1 56 (by omega), k1 57 (by omega), k1 58 (by omega), k1 59 (by omega),
      k1 60 (by omega), k1 61 (by omega), k1 62 (by omega), k1 63 (by omega),
      k1 64 (by omega), k1 65 (by omega), k1 66 (by omega), k1 67 (by omega),
      k1 68 (by omega), k1 69 (by omega), k1 70 (by omega)]
    exact hG
  obtain ⟨_, s2, m2, e2, l2, b2, k2, hm2_pv, hm2_tr, hm2_fr⟩ :=
    guvRunA2_134_spec R B N hm y r i s1 m1 hR l1 b1 hB hG1 hm1_arr hm1_x hm1_tr
  refine ⟨_, s2, m2, budget50 (F := 7 * W_in + 4 + (7 * S + 4) + 18 + pvCollectCost132 F R_pv d M)
      (seq50 e1 e2) (by dsimp only [W_in, S, F, R_pv, d, M, n, W, e, k]; omega),
    l2, b2, fun q hq => (k2 q hq).trans (k1 q (by omega)), hm2_pv, hm2_tr,
    fun addr haddr => (hm2_fr addr haddr).trans (hm1_fr addr haddr)⟩

set_option maxHeartbeats 400000 in
private theorem guvRunB134_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (r : Fin (size57 (scaleK N)))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hB : 4 * N ≤ B) (hG : GUVRegs134 N (scaleK N) y s) :
    let k := scaleK N
    let hk : 210 ≤ k := scaleK_ge_210 hm
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let T := guvT W
    let H := 3 ^ (b + T)
    let W_in := guvInputBits n W e
    let M := guvM n W e
    let S := guvSeedBits n W e
    let base := N + wx89 k + W
    let dst := base + 42 * H + 2 * W_in
    (∀ idx : Fin M, MemBinField m (dst + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx)) →
    Triple62 m base b (binSeedEquiv F b (rowSeed40 (2 ^ S) r.val)).2 →
    ∃ rem t u, evalRAMB R B guvRunB134
        (8 + towerEvalCost131 b T T + (7 * (W - Nat.clog 2 (size57 k)) + 2)) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ 51 < q → t.getD q 0 = s.getD q 0) ∧
      MemBits u (N + wx89 k) (W - Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
      ∀ addr < N + wx89 k, u.getD addr false = m.getD addr false := by
  intro k hk n W e F b T H W_in M S base dst hm_pv hm_tr
  obtain ⟨_, hmem_N0, _⟩ := guvBounds133 N hm
  have hmem_N : 42 * H + 2 * W_in + 36 * (T + 1) * H < N := hmem_N0
  have h36_eq : (T + 1) * (18 * (2 * H)) = 36 * (T + 1) * H := by ring
  have hsc := scale_params_lt_N hm
  have hwx_N : wx89 k < N := hsc.2.1
  have hW_N : W < N := hsc.2.2.1
  rcases hG with ⟨h3, h21, h28, _, h53, h54, h55, _, _, h58, h59,
                  _, _, _, _, _, _, h66, h67, h68, h69, h70⟩
  set S0 := base
  set S1 := base + 18 * H
  set U := base + 36 * H + 2 * W_in
  have hbase_lt : base < 3 * N := by dsimp only [base]; omega
  have hN_pos : 6 ≤ B := by
    have hlt : 2 ^ (2 ^ 3 ^ (scaleM N - 1)) < N := two_pow_two_pow_lt_N hm
    have h1 : 1 ≤ 2 ^ (3 ^ (scaleM N - 1)) := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (2 ^ (3 ^ (scaleM N - 1))) := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    omega
  obtain ⟨_, s1, e1, l1, b1, t29, t30, t31, t33, t34, t47, t48, t50, k1⟩ :=
    guvTowerSetup134_spec R B U dst S0 (3 ^ b) (3 ^ T) (2 * H) S1 (T + 1) i s m
      hR hl hb h28 h54 h55 h58 h59 h66 h67 h68 h69
  obtain ⟨_, s2, m2, e2, l2, b2, hbuf2, k2, hm2_ext, hm2_fr⟩ :=
    tower114_eval131 R B U dst S0 S1 k (towerEvalCost131 b T T) hk y r i s1 m
      (by omega) l1 b1 hN_pos
      ((k1 3 (by omega)).trans h3) ((k1 21 (by omega)).trans h21) ((k1 28 (by omega)).trans h28)
      t29 t30 t31 t33 t34 t47 t48 t50
      (Or.inl (by change U + 6 * H ≤ dst; dsimp only [U, dst]; omega))
      (Or.inr (by change S0 + 18 * H ≤ U; dsimp only [U, S0]; omega))
      (Or.inr (by change S1 + 18 * H ≤ U; dsimp only [U, S1]; omega))
      (Or.inr (by change S0 + 18 * H ≤ dst; dsimp only [dst, S0]; omega))
      (Or.inr (by change S1 + 18 * H ≤ dst; dsimp only [dst, S1]; omega))
      (Or.inl (by change S0 + 18 * H ≤ S1; dsimp only [S0, S1]; omega))
      (by change U + 6 * H ≤ B; dsimp only [U]; omega)
      (by change dst + (T + 1) * (18 * (2 * H)) ≤ B; dsimp only [dst]; omega)
      (by change S0 + 18 * H ≤ B; dsimp only [S0]; omega)
      (by change S1 + 18 * H ≤ B; dsimp only [S1]; omega)
      hm_pv hm_tr le_rfl
  have ks2 : ∀ q, q < 18 ∨ q = 21 ∨ q = 28 ∨ 51 < q → s2.getD q 0 = s.getD q 0 := fun q hq =>
    (k2 q (by omega)).trans (k1 q (by omega))
  have hW_le_18H : W ≤ 18 * H := calc
    W ≤ 3 ^ T := Nat.le_pow_clog (by decide : 1 < 3) W
    _ ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 18 * H := Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨_, s3, m3, e3, l3, b3, k3, hm3_cp, hm3_fr⟩ :=
    guvCopyOut134_spec R B (N + wx89 k) (s2.getD 31 0) (W - Nat.clog 2 (size57 k)) i s2 m2
      hR l2 b2 (by omega)
      ((ks2 3 (by omega)).trans h3) ((ks2 28 (by omega)).trans h28) rfl
      ((ks2 53 (by omega)).trans h53) ((ks2 70 (by omega)).trans h70)
      (Or.inl (by rcases hbuf2 with h | h <;> rw [h] <;> [dsimp only [S0, base]; dsimp only [S1, base]] <;> omega))
      (by omega)
      (by rcases hbuf2 with h | h <;> rw [h] <;> [dsimp only [S0]; dsimp only [S1]] <;> omega)
  refine ⟨_, s3, m3,
    budget50 (F := 8 + towerEvalCost131 b T T + (7 * (W - Nat.clog 2 (size57 k)) + 2))
      (seq50 e1 (seq50 e2 e3)) (by omega),
    l3, b3, fun q hq => (k3 q (by omega)).trans (ks2 q (by omega)),
    fun j hj => by rw [hm3_cp j hj]; exact hm2_ext j hj, ?_⟩
  intro addr haddr
  rw [hm3_fr addr (Or.inl haddr),
      hm2_fr addr (Or.inl (by dsimp only [U, base]; omega))
                  (Or.inl (by dsimp only [S0, base]; omega))
                  (Or.inl (by dsimp only [S1, base]; omega))]

theorem guvRun134_spec (R B N : ℕ) (hm : 68 ≤ scaleM N)
    (y : Fin (2 ^ guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
    (r : Fin (size57 (scaleK N)))
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 70 ≤ R) (hl : s.length = R + 1) (hb : RegsBound R B s)
    (hB : 4 * N ≤ B) (h14 : s.getD 14 0 = r.val) (hG : GUVRegs134 N (scaleK N) y s) :
    let k := scaleK N
    let hk : 210 ≤ k := scaleK_ge_210 hm
    ∃ rem t u, evalRAMB R B guvRun134 (N + 50) i s m = some (rem, t, u) ∧
      t.length = R + 1 ∧ RegsBound R B t ∧
      (∀ q, q < 18 ∨ 51 < q → t.getD q 0 = s.getD q 0) ∧
      MemBits u (N + wx89 k) (wy89 k - Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
      ∀ addr < N + wx89 k, u.getD addr false = m.getD addr false := by
  intro k hk
  obtain ⟨_, _, hfuel_N⟩ := guvBounds133 N hm
  obtain ⟨_, sA, mA, eA, lA, bA, kA, hmA_pv, hmA_tr, hmA_fr⟩ :=
    guvRunA134_spec R B N hm y r i s m hR hl hb hB h14 hG
  have hGA : GUVRegs134 N k y sA := by
    unfold GUVRegs134 at hG ⊢
    simp only [kA 3 (by omega), kA 21 (by omega), kA 28 (by omega),
      kA 52 (by omega), kA 53 (by omega), kA 54 (by omega), kA 55 (by omega),
      kA 56 (by omega), kA 57 (by omega), kA 58 (by omega), kA 59 (by omega),
      kA 60 (by omega), kA 61 (by omega), kA 62 (by omega), kA 63 (by omega),
      kA 64 (by omega), kA 65 (by omega), kA 66 (by omega), kA 67 (by omega),
      kA 68 (by omega), kA 69 (by omega), kA 70 (by omega)]
    exact hG
  obtain ⟨_, sB, mB, eB, lB, bB, kB, hmB_ext, hmB_fr⟩ :=
    guvRunB134_spec R B N hm y r i sA mA hR lA bA hB hGA hmA_pv hmA_tr
  refine ⟨_, sB, mB, budget50 (F := N + 50) (seq50 eA eB) (by omega),
    lB, bB, fun q hq => (kB q hq).trans (kA q (by omega)), hmB_ext, ?_⟩
  intro addr haddr
  have haddr' : addr < N + wx89 (scaleK N) := haddr
  rw [hmB_fr addr haddr, hmA_fr addr (by omega)]

#print axioms guvRun134_spec
end Erdos78CZ16

end

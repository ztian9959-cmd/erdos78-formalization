module

public import Mod2y130_TowerLevel

@[expose] public section

/-! Full double-buffered RAM evaluator for `guvTowerExt`, connecting
`coords114_towerMem118` and `low114` directly to `MemBits ... (ext110 k hk y r).val`. -/
namespace Erdos78CZ16

/-- Extract level `j ≤ t` from `TowerInput k₀ T t`. -/
def towerInputLevel131 (k₀ T : ℕ) :
    {t : ℕ} → TowerInput k₀ T t → (j : ℕ) → j ≤ t → (Fin 18 → TowerBlock k₀ T j)
  | 0, w, 0, _ => w
  | _ + 1, w, j, hj =>
      if h : j = _ + 1 then h ▸ w.1 else towerInputLevel131 k₀ T w.2 j (by omega)

lemma towerInputMem118_level (m : List Bool) (a k₀ T : ℕ) :
    ∀ {t : ℕ} (w : TowerInput k₀ T t),
      TowerInputMem118 m a k₀ T t w →
      ∀ (j : ℕ) (hj : j ≤ t),
        TowerLevelMem118 m (a + j * (18 * (2 * 3 ^ (k₀ + T)))) k₀ T j
          (towerInputLevel131 k₀ T w j hj)
  | 0, w, hw, 0, _ => by simpa [TowerInputMem118, towerInputLevel131] using hw
  | t + 1, w, hw, j, hj => by
      dsimp only [towerInputLevel131]
      split_ifs with h
      · subst h; exact hw.1
      · exact towerInputMem118_level m a k₀ T w.2 hw.2 j (by omega)

/-- Intermediate seed after `j` tower levels (`0 ≤ j ≤ t + 1`). -/
noncomputable def towerSeed131 (k₀ T : ℕ) (s₀ : BinFieldSeed k₀)
    {t : ℕ} (w : TowerInput k₀ T t) : (j : ℕ) → j ≤ t + 1 → BinFieldSeed (k₀ + j)
  | 0, _ => s₀
  | j + 1, hj =>
      seedStepEquiv (k₀ + j) (fun idx =>
        towerBlockExt k₀ T j (towerSeed131 k₀ T s₀ w j (by omega))
          (towerInputLevel131 k₀ T w j (by omega) idx))

lemma towerSeed131_prefix (k₀ T : ℕ) (s₀ : BinFieldSeed k₀) {t : ℕ}
    (w : TowerInput k₀ T (t + 1)) :
    ∀ (j : ℕ) (hj : j ≤ t + 1),
      towerSeed131 k₀ T s₀ w j (by omega) = towerSeed131 k₀ T s₀ w.2 j hj
  | 0, _ => rfl
  | j + 1, hj => by
      simp only [towerSeed131, towerInputLevel131, show ¬ (j = t + 1) by omega, ↓reduceDIte]
      rw [towerSeed131_prefix k₀ T s₀ w j (by omega)]

lemma towerSeed131_last (k₀ T : ℕ) (s₀ : BinFieldSeed k₀) :
    ∀ {t : ℕ} (w : TowerInput k₀ T t),
      towerSeed131 k₀ T s₀ w (t + 1) le_rfl = guvTowerExt k₀ T t s₀ w
  | 0, w => rfl
  | t + 1, w => by
      change seedStepEquiv (k₀ + (t + 1)) (fun idx =>
          towerBlockExt k₀ T (t + 1) (towerSeed131 k₀ T s₀ w (t + 1) (by omega))
            (towerInputLevel131 k₀ T w (t + 1) (by omega) idx)) =
        seedStepEquiv (k₀ + t + 1) (fun idx =>
          towerBlockExt k₀ T (t + 1) (guvTowerExt k₀ T t s₀ w.2) (w.1 idx))
      rw [towerSeed131_prefix k₀ T s₀ w (t + 1) le_rfl, towerSeed131_last k₀ T s₀ w.2]
      simp [towerInputLevel131]
      rfl

private lemma towerLevelCost130_mono {h₁ h₂ m₁ m₂ : ℕ} (hh : h₁ ≤ h₂) (hm : m₁ ≤ m₂) :
    towerLevelCost130 h₁ m₁ ≤ towerLevelCost130 h₂ m₂ := by
  unfold towerLevelCost130 towerBlockCost119
  gcongr

def towerStepUpdate131 : RAMProg :=
  .seq (progAdd 35 31 28)
  (.seq (progAdd 31 48 28)
  (.seq (progAdd 48 35 28)
  (.seq (progMul 33 33 51)
  (.seq (progDiv 34 34 51)
        (progSub 50 50 3)))))

def towerEvalBody131 : RAMProg := .seq towerLevel130 towerStepUpdate131

/-- Full `t + 1`-level GUV tower RAM evaluator using double-buffered seed slots `S0, S1`.
Input registers:
- `r3 = 1`, `r21 = 2`, `r28 = 0`
- `r29 = U` (scratch base of size `6 * 3^(k₀ + T)`)
- `r30 = a` (`TowerInputMem118` base of size `(t + 1) * 18 * 2 * 3^(k₀ + T)`)
- `r31 = S0` (initial seed buffer of size `18 * 3^(k₀ + T)`, holds `Triple62 m S0 k₀ s₀`)
- `r33 = 3^k₀`, `r34 = 3^T`, `r47 = 2 * 3^(k₀ + T)`
- `r48 = S1` (alternate seed buffer of size `18 * 3^(k₀ + T)`)
- `r50 = t + 1` (number of levels to evaluate)
Preserves all registers `< 30` and `> 51` (plus `r47`), and all memory outside
`[U, U + 6*3^(k₀+T)) ∪ [S0, S0 + 18*3^(k₀+T)) ∪ [S1, S1 + 18*3^(k₀+T))`.
On exit, `r31 ∈ {S0, S1}` points to `Triple62 m' (r31) (k₀ + t + 1) (guvTowerExt k₀ T t s₀ w)`. -/
def towerEval131 : RAMProg :=
  .seq (progAdd 51 21 3) (.whileNZ 50 towerEvalBody131)

def towerEvalCost131 (k₀ T t : ℕ) : ℕ :=
  (t + 1) * (towerLevelCost130 (3 ^ (k₀ + T)) (3 ^ T) + 8) + 2

private theorem towerStepUpdate131_spec (R B s_in s_out h m_cnt rem_n : ℕ)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 51 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h3 : rs.getD 3 0 = 1) (h28 : rs.getD 28 0 = 0)
    (h31 : rs.getD 31 0 = s_in) (h33 : rs.getD 33 0 = h) (h34 : rs.getD 34 0 = m_cnt)
    (h48 : rs.getD 48 0 = s_out) (h50 : rs.getD 50 0 = rem_n + 1) (h51 : rs.getD 51 0 = 3)
    (h3h : h * 3 ≤ B) :
    ∃ rem rs',
      evalRAMB R B towerStepUpdate131 6 i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 31 0 = s_out ∧ rs'.getD 48 0 = s_in ∧
      rs'.getD 33 0 = h * 3 ∧ rs'.getD 34 0 = m_cnt / 3 ∧ rs'.getD 50 0 = rem_n ∧
      ∀ q, q < 31 ∨ q = 32 ∨ (35 < q ∧ q < 48) ∨ q = 49 ∨ 50 < q → rs'.getD q 0 = rs.getD q 0 := by
  have hs_in_B : s_in ≤ B := by have := hb ⟨31, by omega⟩; rwa [h31] at this
  have hs_out_B : s_out ≤ B := by have := hb ⟨48, by omega⟩; rwa [h48] at this
  have hm_B : m_cnt ≤ B := by have := hb ⟨34, by omega⟩; rwa [h34] at this
  have hrem_B : rem_n + 1 ≤ B := by have := hb ⟨50, by omega⟩; rwa [h50] at this
  have e1 := evalRAMB_add (d:=35) (a:=31) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h31, h28, Nat.add_zero] at e1
  let s1 := rs.set 35 s_in
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 35 s_in hs_in_B
  have e2 := evalRAMB_add (d:=31) (a:=48) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans h48,
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28, Nat.add_zero] at e2
  let s2 := s1.set 31 s_out
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 31 s_out hs_out_B
  have e3 := evalRAMB_add (d:=48) (a:=35) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b2
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)),
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28),
      Nat.add_zero] at e3
  let s3 := s2.set 48 s_in
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 48 s_in hs_in_B
  have ks3 : ∀ q, q ≠ 31 → q ≠ 35 → q ≠ 48 → s3.getD q 0 = rs.getD q 0 := by
    intro q h1 h2 h3'
    dsimp only [s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm h3'), getD_set_ne_of_ne _ _ _ _ (Ne.symm h1),
        getD_set_ne_of_ne _ _ _ _ (Ne.symm h2)]
  have e4 := evalRAMB_mul (d:=33) (a:=33) (b:=51) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b3
  rw [(ks3 33 (by decide) (by decide) (by decide)).trans h33,
      (ks3 51 (by decide) (by decide) (by decide)).trans h51] at e4
  let s4 := s3.set 33 (h * 3)
  have l4 : s4.length = R + 1 := by simp [s4, l3]
  have b4 : RegsBound R B s4 := regsBound_set b3 33 (h * 3) h3h
  have e5 := evalRAMB_div (d:=34) (a:=34) (b:=51) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b4
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((ks3 34 (by decide) (by decide) (by decide)).trans h34),
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((ks3 51 (by decide) (by decide) (by decide)).trans h51)] at e5
  let s5 := s4.set 34 (m_cnt / 3)
  have l5 : s5.length = R + 1 := by simp [s5, l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 34 (m_cnt / 3) ((Nat.div_le_self m_cnt 3).trans hm_B)
  have e6 := evalRAMB_sub (d:=50) (a:=50) (b:=3) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b5
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((ks3 50 (by decide) (by decide) (by decide)).trans h50)),
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((ks3 3 (by decide) (by decide) (by decide)).trans h3)),
      Nat.add_sub_cancel] at e6
  let s6 := s5.set 50 rem_n
  have l6 : s6.length = R + 1 := by simp [s6, l5]
  have b6 : RegsBound R B s6 := regsBound_set b5 50 rem_n (by omega)
  refine ⟨_, s6, seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))), l6, b6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s6, s5, s4, s3]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s6, s5, s4]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s6, s5]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_eq_of_lt _ _ _ (by omega)]
  · dsimp only [s6]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega)]
  · exact getD_set_eq_of_lt _ _ _ (by omega)
  · intro q hq
    dsimp only [s6, s5, s4]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega)]
    exact ks3 q (by omega) (by omega) (by omega)

theorem towerEval131_spec (R B U a S0 S1 k₀ T t f : ℕ)
    (ht : t ≤ T) (s₀ : BinFieldSeed k₀) (w : TowerInput k₀ T t)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 51 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB6 : 6 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h29 : rs.getD 29 0 = U) (h30 : rs.getD 30 0 = a)
    (h31 : rs.getD 31 0 = S0) (h33 : rs.getD 33 0 = 3 ^ k₀)
    (h34 : rs.getD 34 0 = 3 ^ T) (h47 : rs.getD 47 0 = 2 * 3 ^ (k₀ + T))
    (h48 : rs.getD 48 0 = S1) (h50 : rs.getD 50 0 = t + 1)
    (hdisj_Ua : U + 6 * 3 ^ (k₀ + T) ≤ a ∨ a + (t + 1) * (18 * (2 * 3 ^ (k₀ + T))) ≤ U)
    (hdisj_US0 : U + 6 * 3 ^ (k₀ + T) ≤ S0 ∨ S0 + 18 * 3 ^ (k₀ + T) ≤ U)
    (hdisj_US1 : U + 6 * 3 ^ (k₀ + T) ≤ S1 ∨ S1 + 18 * 3 ^ (k₀ + T) ≤ U)
    (hdisj_aS0 : a + (t + 1) * (18 * (2 * 3 ^ (k₀ + T))) ≤ S0 ∨ S0 + 18 * 3 ^ (k₀ + T) ≤ a)
    (hdisj_aS1 : a + (t + 1) * (18 * (2 * 3 ^ (k₀ + T))) ≤ S1 ∨ S1 + 18 * 3 ^ (k₀ + T) ≤ a)
    (hdisj_S01 : S0 + 18 * 3 ^ (k₀ + T) ≤ S1 ∨ S1 + 18 * 3 ^ (k₀ + T) ≤ S0)
    (hcap_U : U + 6 * 3 ^ (k₀ + T) ≤ B)
    (hcap_a : a + (t + 1) * (18 * (2 * 3 ^ (k₀ + T))) ≤ B)
    (hcap_S0 : S0 + 18 * 3 ^ (k₀ + T) ≤ B)
    (hcap_S1 : S1 + 18 * 3 ^ (k₀ + T) ≤ B)
    (hm_w : TowerInputMem118 m a k₀ T t w)
    (hm_s0 : Triple62 m S0 k₀ s₀)
    (hf : towerEvalCost131 k₀ T t ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B towerEval131 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (rs'.getD 31 0 = S0 ∨ rs'.getD 31 0 = S1) ∧
      (∀ q, q < 30 ∨ q = 47 ∨ 51 < q → rs'.getD q 0 = rs.getD q 0) ∧
      Triple62 m' (rs'.getD 31 0) (k₀ + t + 1) (guvTowerExt k₀ T t s₀ w) ∧
      ∀ addr, (addr < U ∨ U + 6 * 3 ^ (k₀ + T) ≤ addr) →
              (addr < S0 ∨ S0 + 18 * 3 ^ (k₀ + T) ≤ addr) →
              (addr < S1 ∨ S1 + 18 * 3 ^ (k₀ + T) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  set H := 3 ^ (k₀ + T)
  set W := 2 * H
  set LW := 18 * W
  set C := towerLevelCost130 H (3 ^ T)
  -- Step 0: r51 := 2 + 1 = 3
  have e0 := evalRAMB_add (d:=51) (a:=21) (b:=3) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h21, h3] at e0
  let s0 := rs.set 51 3
  have l0 : s0.length = R + 1 := by simp [s0, hl]
  have b0 : RegsBound R B s0 := regsBound_set hb 51 3 (by omega)
  have ks0 : ∀ q, q < 51 ∨ 51 < q → s0.getD q 0 = rs.getD q 0 := fun q hq =>
    getD_set_ne_of_ne _ _ _ _ (by omega)
  -- Loop invariant for rem_n levels remaining (j = (t + 1) - rem_n completed)
  let I : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n g r u =>
    ∃ (hj_le : (t + 1) - rem_n ≤ t + 1),
      rem_n ≤ t + 1 ∧ rem_n * (C + 8) + 1 ≤ g ∧
      r.length = R + 1 ∧ RegsBound R B r ∧
      r.getD 30 0 = a + ((t + 1) - rem_n) * LW ∧
      ((r.getD 31 0 = S0 ∧ r.getD 48 0 = S1) ∨ (r.getD 31 0 = S1 ∧ r.getD 48 0 = S0)) ∧
      r.getD 33 0 = 3 ^ (k₀ + ((t + 1) - rem_n)) ∧
      r.getD 34 0 = (if (t + 1) - rem_n ≤ T then 3 ^ (T - ((t + 1) - rem_n)) else 0) ∧
      r.getD 50 0 = rem_n ∧ r.getD 51 0 = 3 ∧
      (∀ q, q < 30 ∨ q = 47 ∨ 51 < q → r.getD q 0 = rs.getD q 0) ∧
      Triple62 u (r.getD 31 0) (k₀ + ((t + 1) - rem_n)) (towerSeed131 k₀ T s₀ w ((t + 1) - rem_n) hj_le) ∧
      (∀ addr, (addr < U ∨ U + 6 * H ≤ addr) →
               (addr < S0 ∨ S0 + 18 * H ≤ addr) →
               (addr < S1 ∨ S1 + 18 * H ≤ addr) →
               u.getD addr false = m.getD addr false)
  have hinit : I (t + 1) (f - 1) s0 m := by
    refine ⟨by omega, le_rfl, ?_, l0, b0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
    · unfold towerEvalCost131 at hf; dsimp only [C, H]; omega
    · simpa using (ks0 30 (by omega)).trans h30
    · exact Or.inl ⟨(ks0 31 (by omega)).trans h31, (ks0 48 (by omega)).trans h48⟩
    · simpa using (ks0 33 (by omega)).trans h33
    · rw [(ks0 34 (by omega)).trans h34, Nat.sub_self, Nat.sub_zero, if_pos (Nat.zero_le T)]
    · exact (ks0 50 (by omega)).trans h50
    · exact getD_set_eq_of_lt _ _ _ (by omega)
    · intro q hq; exact ks0 q (by omega)
    · have hcast : ∀ q (hq : q ≤ t + 1), q = 0 →
          Triple62 m (s0.getD 31 0) (k₀ + q) (towerSeed131 k₀ T s₀ w q hq) := by
        rintro _ _ rfl
        rw [(ks0 31 (by omega)).trans h31]
        exact hm_s0
      exact hcast _ (by omega) (Nat.sub_self _)
  have hloop := evalRAMB_whileNZ_bounded R B 50 towerEvalBody131 i I ?_ ?_ (t + 1) (f - 1) s0 m hinit
  · obtain ⟨rem, rs', m', eloop, hj_le, _, _, l', b', _, hbuf, _, _, _, _, k', htr', hfr'⟩ := hloop
    have hrun := budget50 (F := f) (seq50 e0 eloop) (by unfold towerEvalCost131 at hf; omega)
    refine ⟨_, rs', m', hrun, l', b', ?_, k', ?_, hfr'⟩
    · rcases hbuf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
    · have hcast : ∀ q (hq : q ≤ t + 1), q = t + 1 →
          Triple62 m' (rs'.getD 31 0) (k₀ + q) (towerSeed131 k₀ T s₀ w q hq) →
          Triple62 m' (rs'.getD 31 0) (k₀ + t + 1) (guvTowerExt k₀ T t s₀ w) := by
        rintro _ _ rfl h
        rwa [towerSeed131_last] at h
      exact hcast _ hj_le (Nat.sub_zero _) htr'
  · rintro g r u ⟨_, _, hg, _, _, _, _, _, _, r50, _⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 50 < R + 1)], by omega⟩
  · rintro rem_n g r u ⟨hj_le, hrem, hg, lr, br, r30, hbuf, r33, r34, r50, r51, kr, htr, hfr⟩
    set j := (t + 1) - (rem_n + 1)
    have hj_lt : j ≤ t := by omega
    have hj_T : j ≤ T := by omega
    have hj_succ : (t + 1) - rem_n = j + 1 := by omega
    have hj_pow_le : 3 ^ (k₀ + j) ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
    have hj_m_le : 3 ^ (T - j) ≤ 3 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
    have hcost_le : towerLevelCost130 (3 ^ (k₀ + j)) (3 ^ (T - j)) ≤ C :=
      towerLevelCost130_mono hj_pow_le hj_m_le
    have hj_mul : j * LW + LW = (j + 1) * LW := by ring
    have hj_le_LW : (j + 1) * LW ≤ (t + 1) * LW := Nat.mul_le_mul_right LW (by omega)
    have hhr_nz : r.getD (50 % (R + 1)) 0 ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 50 < R + 1), r50]; omega
    have hg_pos : 0 < g := by omega
    -- Extract s_in and s_out properties from hbuf
    set s_in := r.getD 31 0
    set s_out := r.getD 48 0
    have hbuf_disj :
        (U + 6 * 3 ^ (k₀ + j) ≤ s_in ∨ s_in + 6 * 3 ^ (k₀ + j) ≤ U) ∧
        (U + 6 * 3 ^ (k₀ + j) ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ U) ∧
        (a + j * LW + LW ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ a + j * LW) ∧
        (s_in + 6 * 3 ^ (k₀ + j) ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ s_in) ∧
        s_in + 6 * 3 ^ (k₀ + j) ≤ B ∧ s_out + 18 * 3 ^ (k₀ + j) ≤ B := by
      rcases hbuf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
        · rcases hdisj_US0 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_US1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_aS1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_S01 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      · refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
        · rcases hdisj_US1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_US0 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_aS0 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hdisj_S01 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    -- Recover TowerLevelMem118 for level j in u via hfr
    have hu_lvl : TowerLevelMem118 u (a + j * LW) k₀ T j (towerInputLevel131 k₀ T w j hj_lt) := by
      have hm_lvl := towerInputMem118_level m a k₀ T w hm_w j hj_lt
      intro idx l idx2
      have hpowW : 3 ^ (T - j) * (2 * 3 ^ (k₀ + j)) = W := by
        have hp : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by rw [← pow_add]; congr 1; omega
        dsimp only [W, H]; linarith
      have h1 : (l.val + 1) * (2 * 3 ^ (k₀ + j)) ≤ W := by
        rw [← hpowW]; exact Nat.mul_le_mul_right _ l.isLt
      have h1' : l.val * (2 * 3 ^ (k₀ + j)) + 2 * 3 ^ (k₀ + j) = (l.val + 1) * (2 * 3 ^ (k₀ + j)) := by ring
      have h2 : (idx.val + 1) * W ≤ LW := Nat.mul_le_mul_right W idx.isLt
      have h2' : idx.val * W + W = (idx.val + 1) * W := by ring
      have hpos : a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val < a + (t + 1) * LW := by omega
      have hU : a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val < U ∨
                U + 6 * H ≤ a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val := by
        rcases hdisj_Ua with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
      have hS0 : a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val < S0 ∨
                 S0 + 18 * H ≤ a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val := by
        rcases hdisj_aS0 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have hS1 : a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val < S1 ∨
                 S1 + 18 * H ≤ a + j * LW + idx.val * W + l.val * (2 * 3 ^ (k₀ + j)) + idx2.val := by
        rcases hdisj_aS1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      rw [hfr _ hU hS0 hS1]
      exact hm_lvl idx l idx2
    -- 1. Execute towerLevel130
    obtain ⟨f1, s1, m1, e1, l1, b1, hs1_30, k1, hm1_tr, hm1_fr⟩ :=
      towerLevel130_spec R B U (a + j * LW) s_in s_out k₀ T j C hj_T
        (towerSeed131 k₀ T s₀ w j hj_le) (towerInputLevel131 k₀ T w j hj_lt)
        i r u (by omega) lr br hB6
        ((kr 3 (by omega)).trans h3) ((kr 21 (by omega)).trans h21) ((kr 28 (by omega)).trans h28)
        ((kr 29 (by omega)).trans h29) r30 rfl r33 (by simpa [hj_T] using r34)
        ((kr 47 (by omega)).trans h47) rfl
        (by rcases hdisj_Ua with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        hbuf_disj.1 hbuf_disj.2.1 hbuf_disj.2.2.1 hbuf_disj.2.2.2.1
        (by omega) (by omega) hbuf_disj.2.2.2.2.1 hbuf_disj.2.2.2.2.2
        hu_lvl htr hcost_le
    -- 2. Execute towerStepUpdate131
    have h3h_B : 3 ^ (k₀ + j) * 3 ≤ B := by
      have : 3 ^ (k₀ + j) * 3 ≤ 3 * H := by omega
      omega
    obtain ⟨f2, s2, e2, l2, b2, hs2_31, hs2_48, hs2_33, hs2_34, hs2_50, k2⟩ :=
      towerStepUpdate131_spec R B s_in s_out (3 ^ (k₀ + j)) (3 ^ (T - j)) rem_n i s1 m1
        hR l1 b1
        ((k1 3 (by omega)).trans ((kr 3 (by omega)).trans h3))
        ((k1 28 (by omega)).trans ((kr 28 (by omega)).trans h28))
        (k1 31 (by omega)) (k1 33 (by omega) |>.trans r33)
        ((k1 34 (by omega)).trans (by simpa [hj_T] using r34))
        (k1 48 (by omega)) ((k1 50 (by omega)).trans r50) ((k1 51 (by omega)).trans r51)
        h3h_B
    have hbody := seq50 e1 e2
    have hstep_cost : (rem_n + 1) * (C + 8) + 1 = (C + 7) + (rem_n * (C + 8) + 1) + 1 := by ring
    have hbody_full := budget50 (F := g - 1) hbody (by omega)
    set rem_b := f2 + f1 + (g - 1 - (C + 6))
    have hrem_b_pos : 1 ≤ rem_b := by dsimp only [rem_b]; omega
    refine ⟨hhr_nz, hg_pos, rem_b - 1, s2, m1,
      by rw [Nat.sub_add_cancel hrem_b_pos]; exact hbody_full,
      by omega, by omega, by dsimp only [rem_b]; omega, l2, b2, ?_, ?_, ?_, ?_, hs2_50, ?_, ?_, ?_, ?_⟩
    · rw [(k2 30 (by omega)).trans hs1_30, hj_succ]; omega
    · rw [hs2_31, hs2_48]
      rcases hbuf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · rw [hs2_33, hj_succ, ← Nat.add_assoc, pow_succ]
    · rw [hs2_34, hj_succ]
      split_ifs with hT
      · have hsub : T - j = (T - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ, Nat.mul_div_cancel _ (by decide)]
      · have hsub : T - j = 0 := by omega
        rw [hsub]; decide
    · exact (k2 51 (by omega)).trans ((k1 51 (by omega)).trans r51)
    · intro q hq; exact (k2 q (by omega)).trans ((k1 q (by omega)).trans (kr q hq))
    · rw [hs2_31]
      have hcast : ∀ q (hq : q ≤ t + 1), q = j + 1 →
          Triple62 m1 s_out (k₀ + q) (towerSeed131 k₀ T s₀ w q hq) := by
        rintro _ _ rfl
        exact hm1_tr
      exact hcast _ (by omega) hj_succ
    · intro addr hU hS0 hS1
      have hs_out_fr : addr < s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ addr := by
        rcases hbuf with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · rcases hS1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        · rcases hS0 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      rw [hm1_fr addr (by rcases hU with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]) hs_out_fr]
      exact hfr addr hU hS0 hS1

/-- Concrete instantiation for `tower114` / `ext110`:
starting from the PV coordinate array at `a` and the initial seed `Triple62` at `S0`,
`towerEval131` produces `MemBits m' (rs'.getD 31 0) (wy89 k - Nat.clog 2 (size57 k)) (ext110 k hk y r).val`. -/
theorem tower114_eval131 (R B U a S0 S1 k f : ℕ) (hk : 210 ≤ k)
    (y : Fin (2 ^ guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k))
    (i : List Bool) (rs : List ℕ) (m : List Bool) :
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let T := guvT W
    let S := 2 ^ guvSeedBits n W e
    letI : NeZero S := ⟨by positivity⟩
    let sd := (binSeedEquiv F b (rowSeed40 S r.val)).2
    51 ≤ R → rs.length = R + 1 → RegsBound R B rs → 6 ≤ B →
    rs.getD 3 0 = 1 → rs.getD 21 0 = 2 → rs.getD 28 0 = 0 →
    rs.getD 29 0 = U → rs.getD 30 0 = a →
    rs.getD 31 0 = S0 → rs.getD 33 0 = 3 ^ b →
    rs.getD 34 0 = 3 ^ T → rs.getD 47 0 = 2 * 3 ^ (b + T) →
    rs.getD 48 0 = S1 → rs.getD 50 0 = T + 1 →
    (U + 6 * 3 ^ (b + T) ≤ a ∨ a + (T + 1) * (18 * (2 * 3 ^ (b + T))) ≤ U) →
    (U + 6 * 3 ^ (b + T) ≤ S0 ∨ S0 + 18 * 3 ^ (b + T) ≤ U) →
    (U + 6 * 3 ^ (b + T) ≤ S1 ∨ S1 + 18 * 3 ^ (b + T) ≤ U) →
    (a + (T + 1) * (18 * (2 * 3 ^ (b + T))) ≤ S0 ∨ S0 + 18 * 3 ^ (b + T) ≤ a) →
    (a + (T + 1) * (18 * (2 * 3 ^ (b + T))) ≤ S1 ∨ S1 + 18 * 3 ^ (b + T) ≤ a) →
    (S0 + 18 * 3 ^ (b + T) ≤ S1 ∨ S1 + 18 * 3 ^ (b + T) ≤ S0) →
    U + 6 * 3 ^ (b + T) ≤ B →
    a + (T + 1) * (18 * (2 * 3 ^ (b + T))) ≤ B →
    S0 + 18 * 3 ^ (b + T) ≤ B →
    S1 + 18 * 3 ^ (b + T) ≤ B →
    (∀ idx : Fin (guvM n W e), MemBinField m (a + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx)) →
    Triple62 m S0 b sd →
    towerEvalCost131 b T T ≤ f →
    ∃ rem rs' m',
      evalRAMB R B towerEval131 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (rs'.getD 31 0 = S0 ∨ rs'.getD 31 0 = S1) ∧
      (∀ q, q < 30 ∨ q = 47 ∨ 51 < q → rs'.getD q 0 = rs.getD q 0) ∧
      MemBits m' (rs'.getD 31 0) (W - Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
      ∀ addr, (addr < U ∨ U + 6 * 3 ^ (b + T) ≤ addr) →
              (addr < S0 ∨ S0 + 18 * 3 ^ (b + T) ≤ addr) →
              (addr < S1 ∨ S1 + 18 * 3 ^ (b + T) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  intro n W e F b T S sd hR hl hb hB6 h3 h21 h28 h29 h30 h31 h33 h34 h47 h48 h50
    d1 d2 d3 d4 d5 d6 c1 c2 c3 c4 hm_pv hm_sd hf
  have hm_w := (coords114_towerMem118 k hk y r m a).mpr hm_pv
  obtain ⟨rem, rs', m', erun, l', b', hbuf, k', htr', hfr'⟩ :=
    towerEval131_spec R B U a S0 S1 b T T f le_rfl sd _ i rs m
      hR hl hb hB6 h3 h21 h28 h29 h30 h31 h33 h34 h47 h48 h50
      d1 d2 d3 d4 d5 d6 c1 c2 c3 c4 hm_w hm_sd hf
  exact ⟨rem, rs', m', erun, l', b', hbuf, k', low114 k hk y r m' (rs'.getD 31 0) htr', hfr'⟩

#print axioms towerEval131_spec
#print axioms tower114_eval131
end Erdos78CZ16

end

module

public import Mod2y119_TowerBlock

@[expose] public section

/-! RAM implementation of one 18-block GUV tower level:
runs 3 groups of 6 `towerBlock119` calls, writing directly into the `Triple62`
layout at `s_out` (`[s_out, s_out + 18*h)`) and advancing `r30` by `18 * W_blk`. -/
namespace Erdos78CZ16

def towerGroupBody130 : RAMProg :=
  .seq towerBlock119
  (.seq (progAdd 30 30 47)
  (.seq (progAdd 32 32 33)
        (progSub 46 46 3)))

def towerGroup130 : RAMProg := .whileNZ 46 towerGroupBody130

def towerGroupCost130 (h m_cnt n : ℕ) : ℕ :=
  n * (towerBlockCost119 h m_cnt + 5) + 1

private theorem towerGroup130_spec (R B U lvl_base s_in out_start k₀ T j i0 n : ℕ)
    (hj : j ≤ T) (hi0 : i0 + n ≤ 18)
    (s : BinFieldSeed (k₀ + j)) (lvl : Fin 18 → TowerBlock k₀ T j)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 49 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB2 : 2 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h29 : rs.getD 29 0 = U) (h30 : rs.getD 30 0 = lvl_base + i0 * (2 * 3 ^ (k₀ + T)))
    (h31 : rs.getD 31 0 = s_in) (h32 : rs.getD 32 0 = out_start)
    (h33 : rs.getD 33 0 = 3 ^ (k₀ + j)) (h34 : rs.getD 34 0 = 3 ^ (T - j))
    (h46 : rs.getD 46 0 = n) (h47 : rs.getD 47 0 = 2 * 3 ^ (k₀ + T))
    (hdisj_Ul : U + 6 * 3 ^ (k₀ + j) ≤ lvl_base ∨ lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ U)
    (hdisj_Us : U + 6 * 3 ^ (k₀ + j) ≤ s_in ∨ s_in + 6 * 3 ^ (k₀ + j) ≤ U)
    (hdisj_Uo : U + 6 * 3 ^ (k₀ + j) ≤ out_start ∨ out_start + n * 3 ^ (k₀ + j) ≤ U)
    (hdisj_lo : lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ out_start ∨ out_start + n * 3 ^ (k₀ + j) ≤ lvl_base)
    (hdisj_so : s_in + 6 * 3 ^ (k₀ + j) ≤ out_start ∨ out_start + n * 3 ^ (k₀ + j) ≤ s_in)
    (hcap_U : U + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_l : lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ B)
    (hcap_s : s_in + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_o : out_start + n * 3 ^ (k₀ + j) ≤ B)
    (hm_l : TowerLevelMem118 m lvl_base k₀ T j lvl)
    (hm_s : Triple62 m s_in (k₀ + j) s) :
    ∃ rem rs' m',
      evalRAMB R B towerGroup130 (towerGroupCost130 (3 ^ (k₀ + j)) (3 ^ (T - j)) n) i rs m =
        some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 30 0 = lvl_base + (i0 + n) * (2 * 3 ^ (k₀ + T)) ∧
      rs'.getD 32 0 = out_start + n * 3 ^ (k₀ + j) ∧
      rs'.getD 46 0 = 0 ∧
      (∀ q, q < 30 ∨ q = 31 ∨ q = 33 ∨ q = 34 ∨ 46 < q → rs'.getD q 0 = rs.getD q 0) ∧
      (∀ (t : ℕ) (ht : t < n) (r : Fin (3 ^ (k₀ + j))),
        m'.getD (out_start + t * 3 ^ (k₀ + j) + r.val) false =
          zmod2BoolEquiv (towerBlockExt k₀ T j s (lvl ⟨i0 + t, by omega⟩) r)) ∧
      ∀ addr, (addr < U ∨ U + 6 * 3 ^ (k₀ + j) ≤ addr) →
              (addr < out_start ∨ out_start + n * 3 ^ (k₀ + j) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  set h := 3 ^ (k₀ + j)
  set W := 2 * 3 ^ (k₀ + T)
  set C := towerBlockCost119 h (3 ^ (T - j))
  have hpowW : 3 ^ (T - j) * (2 * h) = W := by
    have hp : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by rw [← pow_add]; congr 1; omega
    calc 3 ^ (T - j) * (2 * h) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by ring
      _ = W := by rw [hp]
  let I : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n g r u =>
    rem_n ≤ n ∧ rem_n * (C + 5) + 1 ≤ g ∧
    r.length = R + 1 ∧ RegsBound R B r ∧
    r.getD 30 0 = lvl_base + (i0 + (n - rem_n)) * W ∧
    r.getD 32 0 = out_start + (n - rem_n) * h ∧
    r.getD 46 0 = rem_n ∧
    (∀ q, q < 30 ∨ q = 31 ∨ q = 33 ∨ q = 34 ∨ 46 < q → r.getD q 0 = rs.getD q 0) ∧
    (∀ (t : ℕ) (ht : t < n - rem_n) (rb : Fin h),
      u.getD (out_start + t * h + rb.val) false =
        zmod2BoolEquiv (towerBlockExt k₀ T j s (lvl ⟨i0 + t, by omega⟩) rb)) ∧
    (∀ addr, (addr < U ∨ U + 6 * h ≤ addr) →
             (addr < out_start ∨ out_start + (n - rem_n) * h ≤ addr) →
             u.getD addr false = m.getD addr false)
  have init : I n (towerGroupCost130 h (3 ^ (T - j)) n) rs m := by
    refine ⟨le_rfl, le_rfl, hl, hb, by simpa using h30, by simpa using h32, h46,
      fun _ _ => rfl, fun _ ht => absurd ht (by omega), fun _ _ _ => rfl⟩
  suffices hres : ∃ rem rs' m',
      evalRAMB R B towerGroup130 (towerGroupCost130 h (3 ^ (T - j)) n) i rs m = some (rem, rs', m') ∧
      I 0 (rem + 1) rs' m' by
    obtain ⟨rem, rs', m', erun, _, _, l', b', r30', r32', r46', k', bits', fr'⟩ := hres
    exact ⟨rem, rs', m', erun, l', b', by simpa using r30', by simpa using r32', r46', k',
      by simpa using bits', by simpa using fr'⟩
  refine evalRAMB_whileNZ_bounded R B 46 towerGroupBody130 i I ?_ ?_ n _ rs m init
  · rintro g r u ⟨_, hg, _, _, _, _, r46, _⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 46 < R + 1)], by omega⟩
  · rintro rem_n g r u ⟨hrem, hg, lr, br, r30, r32, r46, kr, bits, fr⟩
    set done := n - (rem_n + 1)
    have hdone_succ : n - rem_n = done + 1 := by omega
    have hdone_lt : done < n := by omega
    have hdone_le_mul : (done + 1) * h ≤ n * h := Nat.mul_le_mul_right h (by omega)
    have hdone_mul : done * h + h = (done + 1) * h := by ring
    have hi0_le_mul : (i0 + done + 1) * W ≤ 18 * W := Nat.mul_le_mul_right W (by omega)
    have hi0_mul : (i0 + done) * W + W = (i0 + done + 1) * W := by ring
    have hrem_pos : 0 < g := by omega
    have hr46_nz : r.getD (46 % (R + 1)) 0 ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 46 < R + 1), r46]; omega
    -- Recover hm_l and hm_s in u via fr
    have hu_b : TowerBlockMem118 u (lvl_base + (i0 + done) * W) k₀ T j (lvl ⟨i0 + done, by omega⟩) := by
      intro l idx2
      have hl_le : (l.val + 1) * (2 * h) ≤ W := by
        rw [← hpowW]; exact Nat.mul_le_mul_right (2 * h) l.isLt
      have hl_mul : l.val * (2 * h) + 2 * h = (l.val + 1) * (2 * h) := by ring
      have hpos : lvl_base + (i0 + done) * W + l.val * (2 * h) + idx2.val < lvl_base + 18 * W := by omega
      have hU : lvl_base + (i0 + done) * W + l.val * (2 * h) + idx2.val < U ∨
                U + 6 * h ≤ lvl_base + (i0 + done) * W + l.val * (2 * h) + idx2.val := by
        rcases hdisj_Ul with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
      have ho : lvl_base + (i0 + done) * W + l.val * (2 * h) + idx2.val < out_start ∨
                out_start + done * h ≤ lvl_base + (i0 + done) * W + l.val * (2 * h) + idx2.val := by
        rcases hdisj_lo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      rw [fr _ hU ho]
      exact hm_l ⟨i0 + done, by omega⟩ l idx2
    have hu_s : Triple62 u s_in (k₀ + j) s := by
      have hks : ∀ addr, s_in ≤ addr → addr < s_in + 6 * h → u.getD addr false = m.getD addr false := by
        intro addr ha1 ha2
        exact fr addr
          (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by rcases hdisj_so with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      exact ⟨fun idx => by rw [hks _ (by omega) (by omega)]; exact hm_s.1 idx,
             fun idx => by rw [hks _ (by omega) (by omega)]; exact hm_s.2.1 idx,
             fun idx => by rw [hks _ (by omega) (by omega)]; exact hm_s.2.2 idx⟩
    -- 1. Execute towerBlock119
    obtain ⟨f1, s1, m1, e1, l1, b1, k1, hm1_out, hm1_fr⟩ :=
      towerBlock119_spec R B U (lvl_base + (i0 + done) * W) s_in (out_start + done * h) k₀ T j C
        hj s (lvl ⟨i0 + done, by omega⟩) i r u (by omega) lr br hB2
        ((kr 3 (by omega)).trans h3) ((kr 21 (by omega)).trans h21) ((kr 28 (by omega)).trans h28)
        ((kr 29 (by omega)).trans h29) r30 ((kr 31 (by omega)).trans h31) r32
        ((kr 33 (by omega)).trans h33) ((kr 34 (by omega)).trans h34)
        (by rcases hdisj_Ul with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        hdisj_Us
        (by rcases hdisj_Uo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        hcap_U (by omega) hcap_s (by omega) hu_b hu_s le_rfl
    -- 2. Advance r30 += W, r32 += h, r46 -= 1
    have e2 := evalRAMB_add (d:=30) (a:=30) (b:=47) (f:=0) (i:=i) (m:=m1)
      (by omega) (by omega) (by omega) b1
    rw [(k1 30 (by omega)).trans r30, (k1 47 (by omega)).trans ((kr 47 (by omega)).trans h47)] at e2
    let s2 := s1.set 30 (lvl_base + (i0 + done) * W + W)
    have l2 : s2.length = R + 1 := by simp [s2, l1]
    have b2 : RegsBound R B s2 := regsBound_set b1 30 _ (by omega)
    have e3 := evalRAMB_add (d:=32) (a:=32) (b:=33) (f:=0) (i:=i) (m:=m1)
      (by omega) (by omega) (by omega) b2
    rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k1 32 (by omega)).trans r32),
        (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k1 33 (by omega)).trans ((kr 33 (by omega)).trans h33))] at e3
    let s3 := s2.set 32 (out_start + done * h + h)
    have l3 : s3.length = R + 1 := by simp [s3, l2]
    have b3 : RegsBound R B s3 := regsBound_set b2 32 _ (by omega)
    have e4 := evalRAMB_sub (d:=46) (a:=46) (b:=3) (f:=0) (i:=i) (m:=m1)
      (by omega) (by omega) (by omega) b3
    rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k1 46 (by omega)).trans r46)),
        (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k1 3 (by omega)).trans ((kr 3 (by omega)).trans h3))),
        Nat.add_sub_cancel] at e4
    let s4 := s3.set 46 rem_n
    have l4 : s4.length = R + 1 := by simp [s4, l3]
    have b4 : RegsBound R B s4 := regsBound_set b3 46 rem_n (by have := br ⟨46, by omega⟩; rw [r46] at this; omega)
    have hbody := seq50 e1 (seq50 e2 (seq50 e3 e4))
    have hstep_cost : (rem_n + 1) * (C + 5) + 1 = (C + 4) + (rem_n * (C + 5) + 1) + 1 := by ring
    have hbody_full := budget50 (F := g - 1) hbody (show C + (0 + 1 + (0 + 1 + (0 + 1))) ≤ g - 1 by omega)
    set rem_b := 0 + 0 + 0 + f1 + (g - 1 - (C + (0 + 1 + (0 + 1 + (0 + 1)))))
    have hrem_b_pos : 1 ≤ rem_b := by dsimp only [rem_b]; omega
    refine ⟨hr46_nz, hrem_pos, rem_b - 1, s4, m1, by rw [Nat.sub_add_cancel hrem_b_pos]; exact hbody_full,
      by omega, by dsimp only [rem_b]; omega, l4, b4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s4, s3, s2]
      rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
          getD_set_eq_of_lt _ _ _ (by omega), hdone_succ, ← Nat.add_assoc]
      omega
    · dsimp only [s4, s3]
      rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_eq_of_lt _ _ _ (by omega), hdone_succ]
      omega
    · exact getD_set_eq_of_lt _ _ _ (by omega)
    · intro q hq
      dsimp only [s4, s3, s2]
      rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
          getD_set_ne_of_ne _ _ _ _ (by omega)]
      exact (k1 q (by omega)).trans (kr q hq)
    · intro t ht rb
      rw [hdone_succ] at ht
      by_cases hlt : t < done
      · have ht_mul : (t + 1) * h ≤ done * h := Nat.mul_le_mul_right h hlt
        have ht_add : t * h + h = (t + 1) * h := by ring
        have hU : out_start + t * h + rb.val < U ∨ U + 6 * h ≤ out_start + t * h + rb.val := by
          rcases hdisj_Uo with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
        rw [hm1_fr _ hU (Or.inl (by omega))]
        exact bits t hlt rb
      · have hteq : t = done := by omega
        subst hteq
        exact hm1_out rb
    · intro addr hU ho
      rw [hdone_succ] at ho
      rw [hm1_fr addr hU (by rcases ho with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
          fr addr hU (by rcases ho with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]

def towerLevelSetup0 : RAMProg :=
  .seq (progAdd 49 21 21)
  (.seq (progAdd 49 49 21)
  (.seq (progMul 35 49 33)
  (.seq (progAdd 32 48 35)
  (.seq (progAdd 32 32 35)
        (progAdd 46 49 28)))))

def towerLevelSetup1 : RAMProg :=
  .seq (progMul 35 49 33)
  (.seq (progAdd 32 48 35)
        (progAdd 46 49 28))

def towerLevelSetup2 : RAMProg :=
  .seq (progAdd 32 48 28)
        (progAdd 46 49 28)

/-- One full 18-block tower level RAM program.
Input registers:
- `r3 = 1`, `r21 = 2`, `r28 = 0`
- `r29 = U` (scratch base of size `6*h`)
- `r30 = lvl_base` (advances to `lvl_base + 18 * W_blk`)
- `r31 = s_in` (`Triple62` input base of size `6*h`)
- `r33 = h = 3^(k₀ + j)`, `r34 = m_cnt = 3^(T - j)`
- `r47 = W_blk = 2 * 3^(k₀ + T)`
- `r48 = s_out` (`Triple62` output base of size `18*h`)
Preserves all registers outside `{30, 32, 35..46, 49}`. -/
def towerLevel130 : RAMProg :=
  .seq towerLevelSetup0
  (.seq towerGroup130
  (.seq towerLevelSetup1
  (.seq towerGroup130
  (.seq towerLevelSetup2
        towerGroup130))))

def towerLevelCost130 (h m_cnt : ℕ) : ℕ :=
  18 * (towerBlockCost119 h m_cnt + 5) + 14

private theorem towerLevelSetup0_spec (R B s_out h : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 49 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h33 : rs.getD 33 0 = h) (h48 : rs.getD 48 0 = s_out)
    (hB6 : 6 ≤ B) (hcap_o : s_out + 18 * h ≤ B) :
    ∃ rem rs',
      evalRAMB R B towerLevelSetup0 6 i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 32 0 = s_out + 12 * h ∧ rs'.getD 46 0 = 6 ∧ rs'.getD 49 0 = 6 ∧
      ∀ q, q < 32 ∨ (32 < q ∧ q < 35) ∨ (35 < q ∧ q < 46) ∨ (46 < q ∧ q < 49) ∨ 49 < q →
        rs'.getD q 0 = rs.getD q 0 := by
  have e1 := evalRAMB_add (d:=49) (a:=21) (b:=21) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h21] at e1
  let s1 := rs.set 49 4
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 49 4 (by omega)
  have e2 := evalRAMB_add (d:=49) (a:=49) (b:=21) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_eq_of_lt _ _ _ (by omega), (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h21] at e2
  let s2 := s1.set 49 6
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 49 6 (by omega)
  have hs2_49 : s2.getD 49 0 = 6 := getD_set_eq_of_lt _ _ _ (by omega)
  have hs2_33 : s2.getD 33 0 = h := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h33)
  have e3 := evalRAMB_mul (d:=35) (a:=49) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b2
  rw [hs2_49, hs2_33] at e3
  let s3 := s2.set 35 (6 * h)
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 35 (6 * h) (by omega)
  have hs3_35 : s3.getD 35 0 = 6 * h := getD_set_eq_of_lt _ _ _ (by omega)
  have hs3_48 : s3.getD 48 0 = s_out := by
    dsimp only [s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), h48]
  have e4 := evalRAMB_add (d:=32) (a:=48) (b:=35) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b3
  rw [hs3_48, hs3_35] at e4
  let s4 := s3.set 32 (s_out + 6 * h)
  have l4 : s4.length = R + 1 := by simp [s4, l3]
  have b4 : RegsBound R B s4 := regsBound_set b3 32 (s_out + 6 * h) (by omega)
  have e5 := evalRAMB_add (d:=32) (a:=32) (b:=35) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b4
  rw [getD_set_eq_of_lt _ _ _ (by omega), (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs3_35] at e5
  let s5 := s4.set 32 (s_out + 6 * h + 6 * h)
  have l5 : s5.length = R + 1 := by simp [s5, l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 32 (s_out + 6 * h + 6 * h) (by omega)
  have hs5_49 : s5.getD 49 0 = 6 := by
    dsimp only [s5, s4, s3]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), hs2_49]
  have hs5_28 : s5.getD 28 0 = 0 := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), h28]
  have e6 := evalRAMB_add (d:=46) (a:=49) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b5
  rw [hs5_49, hs5_28, Nat.add_zero] at e6
  let s6 := s5.set 46 6
  have l6 : s6.length = R + 1 := by simp [s6, l5]
  have b6 : RegsBound R B s6 := regsBound_set b5 46 6 (by omega)
  refine ⟨_, s6, seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))), l6, b6, ?_, ?_, ?_, ?_⟩
  · have : s6.getD 32 0 = s_out + 6 * h + 6 * h :=
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega))
    omega
  · exact getD_set_eq_of_lt _ _ _ (by omega)
  · exact (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs5_49
  · intro q hq
    dsimp only [s6, s5, s4, s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega)]

private theorem towerLevelSetup1_spec (R B s_out h : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 49 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h28 : rs.getD 28 0 = 0) (h33 : rs.getD 33 0 = h)
    (h48 : rs.getD 48 0 = s_out) (h49 : rs.getD 49 0 = 6)
    (hcap_o : s_out + 18 * h ≤ B) :
    ∃ rem rs',
      evalRAMB R B towerLevelSetup1 3 i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 32 0 = s_out + 6 * h ∧ rs'.getD 46 0 = 6 ∧
      ∀ q, q < 32 ∨ (32 < q ∧ q < 35) ∨ (35 < q ∧ q < 46) ∨ 46 < q → rs'.getD q 0 = rs.getD q 0 := by
  have e1 := evalRAMB_mul (d:=35) (a:=49) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h49, h33] at e1
  let s1 := rs.set 35 (6 * h)
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 35 (6 * h) (by omega)
  have e2 := evalRAMB_add (d:=32) (a:=48) (b:=35) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans h48, getD_set_eq_of_lt _ _ _ (by omega)] at e2
  let s2 := s1.set 32 (s_out + 6 * h)
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 32 (s_out + 6 * h) (by omega)
  have e3 := evalRAMB_add (d:=46) (a:=49) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b2
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h49),
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28),
      Nat.add_zero] at e3
  let s3 := s2.set 46 6
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 46 6 (by have := hb ⟨49, by omega⟩; rw [h49] at this; exact this)
  refine ⟨_, s3, seq50 e1 (seq50 e2 e3), l3, b3,
    (getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)),
    getD_set_eq_of_lt _ _ _ (by omega), ?_⟩
  intro q hq
  dsimp only [s3, s2, s1]
  rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
      getD_set_ne_of_ne _ _ _ _ (by omega)]

private theorem towerLevelSetup2_spec (R B s_out : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 49 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h28 : rs.getD 28 0 = 0) (h48 : rs.getD 48 0 = s_out) (h49 : rs.getD 49 0 = 6) :
    ∃ rem rs',
      evalRAMB R B towerLevelSetup2 2 i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 32 0 = s_out ∧ rs'.getD 46 0 = 6 ∧
      ∀ q, q < 32 ∨ (32 < q ∧ q < 46) ∨ 46 < q → rs'.getD q 0 = rs.getD q 0 := by
  have e1 := evalRAMB_add (d:=32) (a:=48) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h48, h28, Nat.add_zero] at e1
  let s1 := rs.set 32 s_out
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 32 s_out (by have := hb ⟨48, by omega⟩; rw [h48] at this; exact this)
  have e2 := evalRAMB_add (d:=46) (a:=49) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans h49,
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28, Nat.add_zero] at e2
  let s2 := s1.set 46 6
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 46 6 (by have := hb ⟨49, by omega⟩; rw [h49] at this; exact this)
  refine ⟨_, s2, seq50 e1 e2, l2, b2,
    (getD_set_ne_of_ne _ _ _ _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)),
    getD_set_eq_of_lt _ _ _ (by omega), ?_⟩
  intro q hq
  dsimp only [s2, s1]
  rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega)]

theorem towerLevel130_spec (R B U lvl_base s_in s_out k₀ T j f : ℕ)
    (hj : j ≤ T) (s : BinFieldSeed (k₀ + j)) (lvl : Fin 18 → TowerBlock k₀ T j)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 49 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB6 : 6 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h29 : rs.getD 29 0 = U) (h30 : rs.getD 30 0 = lvl_base)
    (h31 : rs.getD 31 0 = s_in) (h33 : rs.getD 33 0 = 3 ^ (k₀ + j))
    (h34 : rs.getD 34 0 = 3 ^ (T - j)) (h47 : rs.getD 47 0 = 2 * 3 ^ (k₀ + T))
    (h48 : rs.getD 48 0 = s_out)
    (hdisj_Ul : U + 6 * 3 ^ (k₀ + j) ≤ lvl_base ∨ lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ U)
    (hdisj_Us : U + 6 * 3 ^ (k₀ + j) ≤ s_in ∨ s_in + 6 * 3 ^ (k₀ + j) ≤ U)
    (hdisj_Uo : U + 6 * 3 ^ (k₀ + j) ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ U)
    (hdisj_lo : lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ lvl_base)
    (hdisj_so : s_in + 6 * 3 ^ (k₀ + j) ≤ s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ s_in)
    (hcap_U : U + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_l : lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ≤ B)
    (hcap_s : s_in + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_o : s_out + 18 * 3 ^ (k₀ + j) ≤ B)
    (hm_l : TowerLevelMem118 m lvl_base k₀ T j lvl)
    (hm_s : Triple62 m s_in (k₀ + j) s)
    (hf : towerLevelCost130 (3 ^ (k₀ + j)) (3 ^ (T - j)) ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B towerLevel130 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 30 0 = lvl_base + 18 * (2 * 3 ^ (k₀ + T)) ∧
      (∀ q, q < 30 ∨ q = 31 ∨ q = 33 ∨ q = 34 ∨ q = 47 ∨ q = 48 ∨ 49 < q →
        rs'.getD q 0 = rs.getD q 0) ∧
      Triple62 m' s_out (k₀ + j + 1)
        (seedStepEquiv (k₀ + j) (fun idx => towerBlockExt k₀ T j s (lvl idx))) ∧
      ∀ addr, (addr < U ∨ U + 6 * 3 ^ (k₀ + j) ≤ addr) →
              (addr < s_out ∨ s_out + 18 * 3 ^ (k₀ + j) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  set h := 3 ^ (k₀ + j)
  set W := 2 * 3 ^ (k₀ + T)
  have hB2 : 2 ≤ B := by omega
  have hpowW : 3 ^ (T - j) * (2 * h) = W := by
    have hp : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by rw [← pow_add]; congr 1; omega
    calc 3 ^ (T - j) * (2 * h) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by ring
      _ = W := by rw [hp]
  have hpres : ∀ (mA mB : List Bool) (oa ob : ℕ),
      s_out ≤ oa → ob ≤ s_out + 18 * h →
      (∀ addr, (addr < U ∨ U + 6 * h ≤ addr) → (addr < oa ∨ ob ≤ addr) → mB.getD addr false = mA.getD addr false) →
      TowerLevelMem118 mA lvl_base k₀ T j lvl → Triple62 mA s_in (k₀ + j) s →
      TowerLevelMem118 mB lvl_base k₀ T j lvl ∧ Triple62 mB s_in (k₀ + j) s := by
    intro mA mB oa ob hoa hob hfr hml hms
    constructor
    · intro idx l idx2
      have h1 : (l.val + 1) * (2 * h) ≤ W := by rw [← hpowW]; exact Nat.mul_le_mul_right _ l.isLt
      have h1' : l.val * (2 * h) + 2 * h = (l.val + 1) * (2 * h) := by ring
      have h2 : (idx.val + 1) * W ≤ 18 * W := Nat.mul_le_mul_right W idx.isLt
      have h2' : idx.val * W + W = (idx.val + 1) * W := by ring
      have hpos : lvl_base + idx.val * W + l.val * (2 * h) + idx2.val < lvl_base + 18 * W := by omega
      dsimp only [h, W] at hpos
      rw [hfr _ (by rcases hdisj_Ul with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
                (by rcases hdisj_lo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact hml idx l idx2
    · have hks : ∀ addr, s_in ≤ addr → addr < s_in + 6 * h → mB.getD addr false = mA.getD addr false := by
        intro addr ha1 ha2
        exact hfr addr
          (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by rcases hdisj_so with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      exact ⟨fun idx => by rw [hks _ (by omega) (by omega)]; exact hms.1 idx,
             fun idx => by rw [hks _ (by omega) (by omega)]; exact hms.2.1 idx,
             fun idx => by rw [hks _ (by omega) (by omega)]; exact hms.2.2 idx⟩
  -- Chunk 0
  obtain ⟨_, s1, e1, l1, b1, hs1_32, hs1_46, hs1_49, k1⟩ :=
    towerLevelSetup0_spec R B s_out h i rs m hR hl hb h21 h28 h33 h48 hB6 hcap_o
  obtain ⟨_, s2, m2, e2, l2, b2, hs2_30, _, _, k2, hm2_bits, hm2_fr⟩ :=
    towerGroup130_spec R B U lvl_base s_in (s_out + 12 * h) k₀ T j 0 6 hj (by omega) s lvl
      i s1 m hR l1 b1 hB2
      ((k1 3 (by omega)).trans h3) ((k1 21 (by omega)).trans h21) ((k1 28 (by omega)).trans h28)
      ((k1 29 (by omega)).trans h29) (by simpa using (k1 30 (by omega)).trans h30)
      ((k1 31 (by omega)).trans h31) hs1_32 ((k1 33 (by omega)).trans h33)
      ((k1 34 (by omega)).trans h34) hs1_46 ((k1 47 (by omega)).trans h47)
      hdisj_Ul hdisj_Us
      (by rcases hdisj_Uo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_lo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_so with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      hcap_U hcap_l hcap_s (by omega) hm_l hm_s
  obtain ⟨hm2_l, hm2_s⟩ := hpres m m2 (s_out + 12 * h) (s_out + 12 * h + 6 * h) (by omega) (by omega) hm2_fr hm_l hm_s
  -- Chunk 1
  obtain ⟨_, s3, e3, l3, b3, hs3_32, hs3_46, k3⟩ :=
    towerLevelSetup1_spec R B s_out h i s2 m2 hR l2 b2
      ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28))
      ((k2 33 (by omega)).trans ((k1 33 (by omega)).trans h33))
      ((k2 48 (by omega)).trans ((k1 48 (by omega)).trans h48))
      ((k2 49 (by omega)).trans hs1_49) hcap_o
  obtain ⟨_, s4, m4, e4, l4, b4, hs4_30, _, _, k4, hm4_bits, hm4_fr⟩ :=
    towerGroup130_spec R B U lvl_base s_in (s_out + 6 * h) k₀ T j 6 6 hj (by omega) s lvl
      i s3 m2 hR l3 b3 hB2
      ((k3 3 (by omega)).trans ((k2 3 (by omega)).trans ((k1 3 (by omega)).trans h3)))
      ((k3 21 (by omega)).trans ((k2 21 (by omega)).trans ((k1 21 (by omega)).trans h21)))
      ((k3 28 (by omega)).trans ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28)))
      ((k3 29 (by omega)).trans ((k2 29 (by omega)).trans ((k1 29 (by omega)).trans h29)))
      ((k3 30 (by omega)).trans (by simpa using hs2_30))
      ((k3 31 (by omega)).trans ((k2 31 (by omega)).trans ((k1 31 (by omega)).trans h31)))
      hs3_32
      ((k3 33 (by omega)).trans ((k2 33 (by omega)).trans ((k1 33 (by omega)).trans h33)))
      ((k3 34 (by omega)).trans ((k2 34 (by omega)).trans ((k1 34 (by omega)).trans h34)))
      hs3_46
      ((k3 47 (by omega)).trans ((k2 47 (by omega)).trans ((k1 47 (by omega)).trans h47)))
      hdisj_Ul hdisj_Us
      (by rcases hdisj_Uo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_lo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_so with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      hcap_U hcap_l hcap_s (by omega) hm2_l hm2_s
  obtain ⟨hm4_l, hm4_s⟩ := hpres m2 m4 (s_out + 6 * h) (s_out + 6 * h + 6 * h) (by omega) (by omega) hm4_fr hm2_l hm2_s
  -- Chunk 2
  obtain ⟨_, s5, e5, l5, b5, hs5_32, hs5_46, k5⟩ :=
    towerLevelSetup2_spec R B s_out i s4 m4 hR l4 b4
      ((k4 28 (by omega)).trans ((k3 28 (by omega)).trans ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28))))
      ((k4 48 (by omega)).trans ((k3 48 (by omega)).trans ((k2 48 (by omega)).trans ((k1 48 (by omega)).trans h48))))
      ((k4 49 (by omega)).trans ((k3 49 (by omega)).trans ((k2 49 (by omega)).trans hs1_49)))
  obtain ⟨_, s6, m6, e6, l6, b6, hs6_30, _, _, k6, hm6_bits, hm6_fr⟩ :=
    towerGroup130_spec R B U lvl_base s_in s_out k₀ T j 12 6 hj (by omega) s lvl
      i s5 m4 hR l5 b5 hB2
      ((k5 3 (by omega)).trans ((k4 3 (by omega)).trans ((k3 3 (by omega)).trans ((k2 3 (by omega)).trans ((k1 3 (by omega)).trans h3)))))
      ((k5 21 (by omega)).trans ((k4 21 (by omega)).trans ((k3 21 (by omega)).trans ((k2 21 (by omega)).trans ((k1 21 (by omega)).trans h21)))))
      ((k5 28 (by omega)).trans ((k4 28 (by omega)).trans ((k3 28 (by omega)).trans ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28)))))
      ((k5 29 (by omega)).trans ((k4 29 (by omega)).trans ((k3 29 (by omega)).trans ((k2 29 (by omega)).trans ((k1 29 (by omega)).trans h29)))))
      ((k5 30 (by omega)).trans hs4_30)
      ((k5 31 (by omega)).trans ((k4 31 (by omega)).trans ((k3 31 (by omega)).trans ((k2 31 (by omega)).trans ((k1 31 (by omega)).trans h31)))))
      hs5_32
      ((k5 33 (by omega)).trans ((k4 33 (by omega)).trans ((k3 33 (by omega)).trans ((k2 33 (by omega)).trans ((k1 33 (by omega)).trans h33)))))
      ((k5 34 (by omega)).trans ((k4 34 (by omega)).trans ((k3 34 (by omega)).trans ((k2 34 (by omega)).trans ((k1 34 (by omega)).trans h34)))))
      hs5_46
      ((k5 47 (by omega)).trans ((k4 47 (by omega)).trans ((k3 47 (by omega)).trans ((k2 47 (by omega)).trans ((k1 47 (by omega)).trans h47)))))
      hdisj_Ul hdisj_Us
      (by rcases hdisj_Uo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_lo with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_so with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      hcap_U hcap_l hcap_s (by omega) hm4_l hm4_s
  have hrun := budget50 (F := f) (seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6))))) (by
    unfold towerLevelCost130 at hf; unfold towerGroupCost130; dsimp only [h] at hf ⊢; omega)
  refine ⟨_, s6, m6, hrun, l6, b6, hs6_30, ?_, ?_, ?_⟩
  · intro q hq
    exact (k6 q (by omega)).trans <| (k5 q (by omega)).trans <| (k4 q (by omega)).trans <|
      (k3 q (by omega)).trans <| (k2 q (by omega)).trans (k1 q (by omega))
  · refine seedStep118_triple62 m6 s_out (k₀ + j) (fun idx => towerBlockExt k₀ T j s (lvl idx)) ?_
    intro idx r
    have hD : 2 * 3 ^ (k₀ + j + 1) = 6 * h := by dsimp only [h]; rw [pow_succ]; ring
    by_cases h1 : idx.val < 6
    · have hslot : seedSlot118 (k₀ + j) idx = 12 * h + idx.val * h := by
        unfold seedSlot118; rw [hD, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]; ring
      have hidx_le : (idx.val + 1) * h ≤ 6 * h := Nat.mul_le_mul_right h h1
      have hidx_mul : idx.val * h + h = (idx.val + 1) * h := by ring
      rw [hslot, show s_out + (12 * h + idx.val * h) + r.val = s_out + 12 * h + idx.val * h + r.val by omega]
      have hU : s_out + 12 * h + idx.val * h + r.val < U ∨ U + 6 * h ≤ s_out + 12 * h + idx.val * h + r.val := by
        rcases hdisj_Uo with hu | hu <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
      rw [hm6_fr _ hU (Or.inr (by omega)), hm4_fr _ hU (Or.inr (by omega))]
      simpa using hm2_bits idx.val h1 r
    · by_cases h2 : idx.val < 12
      · have hslot : seedSlot118 (k₀ + j) idx = 6 * h + (idx.val - 6) * h := by
          unfold seedSlot118; rw [hD, show idx.val / 6 = 1 by omega, show idx.val % 6 = idx.val - 6 by omega]; ring
        have hidx_le : (idx.val - 6 + 1) * h ≤ 6 * h := Nat.mul_le_mul_right h (by omega)
        have hidx_mul : (idx.val - 6) * h + h = (idx.val - 6 + 1) * h := by ring
        rw [hslot, show s_out + (6 * h + (idx.val - 6) * h) + r.val = s_out + 6 * h + (idx.val - 6) * h + r.val by omega]
        have hU : s_out + 6 * h + (idx.val - 6) * h + r.val < U ∨ U + 6 * h ≤ s_out + 6 * h + (idx.val - 6) * h + r.val := by
          rcases hdisj_Uo with hu | hu <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
        rw [hm6_fr _ hU (Or.inr (by omega))]
        have hb4 := hm4_bits (idx.val - 6) (by omega) r
        have hidx : (⟨6 + (idx.val - 6), by omega⟩ : Fin 18) = idx := Fin.ext (by dsimp only; omega)
        rwa [hidx] at hb4
      · have hslot : seedSlot118 (k₀ + j) idx = (idx.val - 12) * h := by
          unfold seedSlot118; rw [hD, show idx.val / 6 = 2 by omega, show idx.val % 6 = idx.val - 12 by omega]; ring
        rw [hslot]
        have hb6 := hm6_bits (idx.val - 12) (by omega) r
        have hidx : (⟨12 + (idx.val - 12), by omega⟩ : Fin 18) = idx := Fin.ext (by dsimp only; omega)
        rwa [hidx] at hb6
  · intro addr hU ho
    rw [hm6_fr addr hU (by rcases ho with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
        hm4_fr addr hU (by rcases ho with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
        hm2_fr addr hU (by rcases ho with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]

#print axioms towerLevel130_spec
end Erdos78CZ16

end

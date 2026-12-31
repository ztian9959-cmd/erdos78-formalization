module

public import Mod2y118_Tower
public import AG_RAMBinField3

@[expose] public section

/-! RAM implementation of a single GUV tower block extractor `towerBlockExt k₀ T j`.
Composes `progHornerEval`, `progBinFieldMul`, `progMemXor`, and `progMemCopy`,
writing the `3^(k₀ + j)` truncated output bits to `out_base` while preserving
all registers outside `{35..45}` and all memory outside `[U, U + 6h) ∪ [out_base, out_base + h)`. -/
namespace Erdos78CZ16

def towerBlockSetup119 : RAMProg :=
  .seq (progAdd 41 33 33)
  (.seq (progAdd 35 29 41)
  (.seq (progAdd 36 35 41)
  (.seq (progAdd 37 31 41)
  (.seq (progAdd 37 37 41)
        (progAdd 38 34 28)))))

def towerBlockMid119 : RAMProg :=
  .seq (progAdd 37 31 33)
  (.seq (progAdd 37 37 33)
        (progBinFieldMul 35 37 29 36 33 40 41 42 43 44 45 28 3 21))

def towerBlockFinish119 : RAMProg :=
  .seq (progAdd 41 33 33)
  (.seq (progMemXor 35 31 41 42 43 21 3)
  (.seq (progAdd 41 33 28)
        (progMemCopy 32 35 41 42 43 3)))

/-- Single-block tower extractor RAM program.
Input registers (all preserved):
- `r3 = 1`, `r21 = 2`, `r28 = 0`
- `r29 = U` (scratch base of size `6*h`: `acc = U`, `prod = U + 2h`, `tmp = U + 4h`)
- `r30 = c_base` (`TowerBlockMem118` base of `3^(T - j)` elements of `BinField (k₀ + j)`)
- `r31 = s_base` (`Triple62` base of size `6*h`: `.2.2` at `s_base`, `.2.1` at `+2h`, `.1` at `+4h`)
- `r32 = out_base` (output `h`-bit slot)
- `r33 = h = 3^(k₀ + j)`
- `r34 = m_cnt = 3^(T - j)`
Scratch registers: `r35..r45`. -/
def towerBlock119 : RAMProg :=
  .seq towerBlockSetup119
  (.seq (progHornerEval 29 30 37 35 36 33 38 39 40 41 42 43 44 45 28 3 21)
  (.seq towerBlockMid119
        towerBlockFinish119))

def towerBlockCost119 (h m_cnt : ℕ) : ℕ :=
  m_cnt * (72 * h * h + 108 * h + 22) + 72 * h * h + 115 * h + 26

private lemma towerBlockExt_eval_eq (k₀ T j : ℕ) (s : BinFieldSeed (k₀ + j))
    (b : TowerBlock k₀ T j) (r : Fin (3 ^ (k₀ + j))) :
    zmod2BoolEquiv (towerBlockExt k₀ T j s b r) =
      binFieldBit (k₀ + j)
        (s.2.1 * (∑ l : Fin (3 ^ (T - j)), b l * s.1 ^ l.val) + s.2.2)
        ⟨r.val, lt_of_lt_of_le r.isLt (three_pow_le_two_mul_three_pow _)⟩ := by
  have hpos : 0 < 3 ^ (T - j) := Nat.pow_pos (by decide)
  have hsum :
      fieldPolyEval
        (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hpos).symm) (Equiv.refl _) b) s.1 =
      ∑ l : Fin (3 ^ (T - j)), b l * s.1 ^ l.val := by
    unfold fieldPolyEval
    refine Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hpos)) _ _ fun x => ?_
    simp [Equiv.arrowCongr_apply]
  unfold towerBlockExt fieldTruncPolyAffineExt
  rw [hsum]
  simp [binFieldTrunc, binFieldBit]

private theorem towerBlockSetup119_spec (R B U s_base h m_cnt : ℕ)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 45 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h28 : rs.getD 28 0 = 0) (h29 : rs.getD 29 0 = U) (h31 : rs.getD 31 0 = s_base)
    (h33 : rs.getD 33 0 = h) (h34 : rs.getD 34 0 = m_cnt)
    (hcap_U : U + 6 * h ≤ B) (hcap_s : s_base + 6 * h ≤ B) :
    ∃ rem rs',
      evalRAMB R B towerBlockSetup119 6 i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 35 0 = U + 2 * h ∧ rs'.getD 36 0 = U + 4 * h ∧
      rs'.getD 37 0 = s_base + 4 * h ∧ rs'.getD 38 0 = m_cnt ∧
      ∀ q, q < 35 ∨ 45 < q → rs'.getD q 0 = rs.getD q 0 := by
  have e1 := evalRAMB_add (d:=41) (a:=33) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h33] at e1
  let s1 := rs.set 41 (h + h)
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 41 (h + h) (by omega)
  have hs1_41 : s1.getD 41 0 = h + h := getD_set_eq_of_lt _ _ _ (by omega)
  have e2 := evalRAMB_add (d:=35) (a:=29) (b:=41) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans h29, hs1_41] at e2
  let s2 := s1.set 35 (U + (h + h))
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 35 (U + (h + h)) (by omega)
  have hs2_35 : s2.getD 35 0 = U + (h + h) := getD_set_eq_of_lt _ _ _ (by omega)
  have hs2_41 : s2.getD 41 0 = h + h := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs1_41
  have e3 := evalRAMB_add (d:=36) (a:=35) (b:=41) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b2
  rw [hs2_35, hs2_41] at e3
  let s3 := s2.set 36 (U + (h + h) + (h + h))
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 36 (U + (h + h) + (h + h)) (by omega)
  have hs3_36 : s3.getD 36 0 = U + (h + h) + (h + h) := getD_set_eq_of_lt _ _ _ (by omega)
  have hs3_35 : s3.getD 35 0 = U + (h + h) := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs2_35
  have hs3_41 : s3.getD 41 0 = h + h := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs2_41
  have e4 := evalRAMB_add (d:=37) (a:=31) (b:=41) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b3
  have hs3_31 : s3.getD 31 0 = s_base := by
    dsimp only [s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
        getD_set_ne_of_ne _ _ _ _ (by decide), h31]
  rw [hs3_31, hs3_41] at e4
  let s4 := s3.set 37 (s_base + (h + h))
  have l4 : s4.length = R + 1 := by simp [s4, l3]
  have b4 : RegsBound R B s4 := regsBound_set b3 37 (s_base + (h + h)) (by omega)
  have hs4_37 : s4.getD 37 0 = s_base + (h + h) := getD_set_eq_of_lt _ _ _ (by omega)
  have hs4_41 : s4.getD 41 0 = h + h := (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs3_41
  have e5 := evalRAMB_add (d:=37) (a:=37) (b:=41) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b4
  rw [hs4_37, hs4_41] at e5
  let s5 := s4.set 37 (s_base + (h + h) + (h + h))
  have l5 : s5.length = R + 1 := by simp [s5, l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 37 (s_base + (h + h) + (h + h)) (by omega)
  have hs5_37 : s5.getD 37 0 = s_base + (h + h) + (h + h) := getD_set_eq_of_lt _ _ _ (by omega)
  have ks5 : ∀ q, q < 35 ∨ 45 < q → s5.getD q 0 = rs.getD q 0 := by
    intro q hq
    dsimp only [s5, s4, s3, s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega),
        getD_set_ne_of_ne _ _ _ _ (by omega)]
  have e6 := evalRAMB_add (d:=38) (a:=34) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b5
  rw [(ks5 34 (by omega)).trans h34, (ks5 28 (by omega)).trans h28, Nat.add_zero] at e6
  let s6 := s5.set 38 m_cnt
  have l6 : s6.length = R + 1 := by simp [s6, l5]
  have b6 : RegsBound R B s6 := regsBound_set b5 38 m_cnt (h34 ▸ (hb ⟨34, by omega⟩ : rs.getD 34 0 ≤ B))
  refine ⟨_, s6, seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))), l6, b6, ?_, ?_, ?_, ?_, ?_⟩
  · have : s6.getD 35 0 = U + (h + h) := by
      dsimp only [s6, s5, s4]
      rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
          getD_set_ne_of_ne _ _ _ _ (by decide), hs3_35]
    omega
  · have : s6.getD 36 0 = U + (h + h) + (h + h) := by
      dsimp only [s6, s5, s4]
      rw [getD_set_ne_of_ne _ _ _ _ (by decide), getD_set_ne_of_ne _ _ _ _ (by decide),
          getD_set_ne_of_ne _ _ _ _ (by decide), hs3_36]
    omega
  · have : s6.getD 37 0 = s_base + (h + h) + (h + h) :=
      (getD_set_ne_of_ne _ _ _ _ (by decide)).trans hs5_37
    omega
  · exact getD_set_eq_of_lt _ _ _ (by omega)
  · intro q hq; exact (getD_set_ne_of_ne _ _ _ _ (by omega)).trans (ks5 q hq)

private theorem towerBlockMid119_spec (R B U s_base k : ℕ)
    (a b : BinField k) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 45 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB2 : 2 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h29 : rs.getD 29 0 = U) (h31 : rs.getD 31 0 = s_base) (h33 : rs.getD 33 0 = 3 ^ k)
    (h35 : rs.getD 35 0 = U + 2 * 3 ^ k) (h36 : rs.getD 36 0 = U + 4 * 3 ^ k)
    (hdisj_Us : U + 6 * 3 ^ k ≤ s_base ∨ s_base + 6 * 3 ^ k ≤ U)
    (hcap_U : U + 6 * 3 ^ k ≤ B) (hcap_s : s_base + 6 * 3 ^ k ≤ B)
    (hma : MemBinField m (s_base + 2 * 3 ^ k) k a) (hmb : MemBinField m U k b) :
    ∃ rem rs' m',
      evalRAMB R B towerBlockMid119 (72 * 3 ^ k * 3 ^ k + 72 * 3 ^ k + 12) i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (∀ q, q < 37 ∨ 45 < q → rs'.getD q 0 = rs.getD q 0) ∧
      MemBinField m' (U + 2 * 3 ^ k) k (a * b) ∧
      ∀ addr, (addr < U + 2 * 3 ^ k ∨ U + 6 * 3 ^ k ≤ addr) → m'.getD addr false = m.getD addr false := by
  set h := 3 ^ k
  have e1 := evalRAMB_add (d:=37) (a:=31) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h31, h33] at e1
  let s1 := rs.set 37 (s_base + h)
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 37 (s_base + h) (by omega)
  have e2 := evalRAMB_add (d:=37) (a:=37) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_eq_of_lt _ _ _ (by omega), (getD_set_ne_of_ne _ _ _ _ (by decide)).trans h33] at e2
  let s2 := s1.set 37 (s_base + h + h)
  have l2 : s2.length = R + 1 := by simp [s2, l1]
  have b2 : RegsBound R B s2 := regsBound_set b1 37 (s_base + h + h) (by omega)
  have ks2 : ∀ q, q < 37 ∨ 45 < q → s2.getD q 0 = rs.getD q 0 := by
    intro q hq
    dsimp only [s2, s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by omega)]
  have hs2_37 : s2.getD 37 0 = s_base + 2 * h := by
    have : s2.getD 37 0 = s_base + h + h := getD_set_eq_of_lt _ _ _ (by omega)
    omega
  obtain ⟨_, s3, m3, e3, _, l3, b3, k3, hm3, hm3_out⟩ :=
    progBinFieldMul_spec R B 35 37 29 36 33 40 41 42 43 44 45 28 3 21
      (by omega) (by decide) (fun q => q < 40 ∨ 45 < q) (by decide)
      (U + 2 * h) (s_base + 2 * h) U (U + 4 * h) k (72 * h * h + 72 * h + 10) a b
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (Or.inr (by omega)) (Or.inl (by omega))
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (Or.inr (by omega))
      i s2 m l2 b2 (by omega) hB2
      ⟨(ks2 35 (by omega)).trans h35, hs2_37, (ks2 29 (by omega)).trans h29,
       (ks2 36 (by omega)).trans h36, (ks2 33 (by omega)).trans h33,
       (ks2 28 (by omega)).trans h28, (ks2 3 (by omega)).trans h3, (ks2 21 (by omega)).trans h21⟩
      hma hmb le_rfl
  refine ⟨_, s3, m3, budget50 (seq50 e1 (seq50 e2 e3)) (by omega), l3, b3, ?_, hm3, ?_⟩
  · intro q hq; exact (k3 q (by omega)).trans (ks2 q hq)
  · intro addr ha; exact hm3_out addr (by omega) (by omega)

private theorem towerBlockFinish119_spec (R B U s_base out_base k : ℕ)
    (a b : BinField k) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 45 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB2 : 2 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h31 : rs.getD 31 0 = s_base) (h32 : rs.getD 32 0 = out_base)
    (h33 : rs.getD 33 0 = 3 ^ k) (h35 : rs.getD 35 0 = U + 2 * 3 ^ k)
    (hdisj_Us : U + 6 * 3 ^ k ≤ s_base ∨ s_base + 6 * 3 ^ k ≤ U)
    (hdisj_Uo : U + 6 * 3 ^ k ≤ out_base ∨ out_base + 3 ^ k ≤ U)
    (hcap_U : U + 6 * 3 ^ k ≤ B) (hcap_s : s_base + 6 * 3 ^ k ≤ B) (hcap_o : out_base + 3 ^ k ≤ B)
    (hma : MemBinField m (U + 2 * 3 ^ k) k a) (hmb : MemBinField m s_base k b) :
    ∃ rem rs' m',
      evalRAMB R B towerBlockFinish119 (29 * 3 ^ k + 4) i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (∀ q, q < 41 ∨ 43 < q → rs'.getD q 0 = rs.getD q 0) ∧
      (∀ r : Fin (3 ^ k), m'.getD (out_base + r.val) false =
        binFieldBit k (a + b) ⟨r.val, lt_of_lt_of_le r.isLt (three_pow_le_two_mul_three_pow _)⟩) ∧
      ∀ addr, (addr < U + 2 * 3 ^ k ∨ U + 4 * 3 ^ k ≤ addr) →
              (addr < out_base ∨ out_base + 3 ^ k ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  set h := 3 ^ k
  have e1 := evalRAMB_add (d:=41) (a:=33) (b:=33) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h33] at e1
  let s1 := rs.set 41 (h + h)
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 41 (h + h) (by omega)
  obtain ⟨_, s2, m2, e2, _, l2, b2, _, k2, hm2_xor, hm2_out⟩ :=
    progMemXor_spec R B 35 31 41 42 43 21 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fun q => q < 41 ∨ 43 < q) (by decide) (by decide) (by decide)
      (U + 2 * h) s_base (2 * h) (11 * (2 * h) + 1)
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      i s1 m l1 b1 (by omega) hB2
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h35)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h31)
      (by have : s1.getD 41 0 = h + h := getD_set_eq_of_lt _ _ _ (by omega); omega)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h21)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h3)
      le_rfl
  have e3 := evalRAMB_add (d:=41) (a:=33) (b:=28) (f:=0) (i:=i) (m:=m2)
    (by omega) (by omega) (by omega) b2
  rw [(k2 33 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h33),
      (k2 28 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h28),
      Nat.add_zero] at e3
  let s3 := s2.set 41 h
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 41 h (by omega)
  obtain ⟨_, s4, m4, e4, _, l4, b4, _, k4, hm4_cp, hm4_out⟩ :=
    progMemCopy_spec R B 32 35 41 42 43 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun q => q < 41 ∨ 43 < q) (by decide) (by decide) (by decide)
      out_base (U + 2 * h) h (7 * h + 1)
      (by rcases hdisj_Uo with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      i s3 m2 l3 b3 (by omega) (by omega)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k2 32 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h32)))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k2 35 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h35)))
      (getD_set_eq_of_lt _ _ _ (by omega))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans ((k2 3 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h3)))
      le_rfl
  refine ⟨_, s4, m4, budget50 (seq50 e1 (seq50 e2 (seq50 e3 e4))) (by omega), l4, b4, ?_, ?_, ?_⟩
  · intro q hq
    exact (k4 q hq).trans <| (getD_set_ne_of_ne _ _ _ _ (by omega)).trans <|
      (k2 q hq).trans (getD_set_ne_of_ne _ _ _ _ (by omega))
  · intro r
    rw [hm4_cp r.val r.isLt, hm2_xor r.val (by omega)]
    have hidx : r.val < 2 * h := by omega
    rw [hma ⟨r.val, hidx⟩, hmb ⟨r.val, hidx⟩, ← binFieldBit_add]
  · intro addr hU ho
    rw [hm4_out addr ho, hm2_out addr (by omega)]

theorem towerBlock119_spec (R B U c_base s_base out_base k₀ T j f : ℕ)
    (hj : j ≤ T) (s : BinFieldSeed (k₀ + j)) (b : TowerBlock k₀ T j)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 45 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB2 : 2 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2) (h28 : rs.getD 28 0 = 0)
    (h29 : rs.getD 29 0 = U) (h30 : rs.getD 30 0 = c_base)
    (h31 : rs.getD 31 0 = s_base) (h32 : rs.getD 32 0 = out_base)
    (h33 : rs.getD 33 0 = 3 ^ (k₀ + j)) (h34 : rs.getD 34 0 = 3 ^ (T - j))
    (hdisj_Uc : U + 6 * 3 ^ (k₀ + j) ≤ c_base ∨ c_base + 2 * 3 ^ (k₀ + T) ≤ U)
    (hdisj_Us : U + 6 * 3 ^ (k₀ + j) ≤ s_base ∨ s_base + 6 * 3 ^ (k₀ + j) ≤ U)
    (hdisj_Uo : U + 6 * 3 ^ (k₀ + j) ≤ out_base ∨ out_base + 3 ^ (k₀ + j) ≤ U)
    (hcap_U : U + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_c : c_base + 2 * 3 ^ (k₀ + T) ≤ B)
    (hcap_s : s_base + 6 * 3 ^ (k₀ + j) ≤ B)
    (hcap_o : out_base + 3 ^ (k₀ + j) ≤ B)
    (hm_b : TowerBlockMem118 m c_base k₀ T j b)
    (hm_s : Triple62 m s_base (k₀ + j) s)
    (hf : towerBlockCost119 (3 ^ (k₀ + j)) (3 ^ (T - j)) ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B towerBlock119 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ q, q < 35 ∨ 45 < q → rs'.getD q 0 = rs.getD q 0) ∧
      (∀ r : Fin (3 ^ (k₀ + j)),
        m'.getD (out_base + r.val) false = zmod2BoolEquiv (towerBlockExt k₀ T j s b r)) ∧
      (∀ addr, (addr < U ∨ U + 6 * 3 ^ (k₀ + j) ≤ addr) →
               (addr < out_base ∨ out_base + 3 ^ (k₀ + j) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  set h := 3 ^ (k₀ + j)
  set m_cnt := 3 ^ (T - j)
  have hmc_w : m_cnt * (2 * h) = 2 * 3 ^ (k₀ + T) := by
    have hpow : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by
      rw [← pow_add]; congr 1; omega
    calc m_cnt * (2 * h) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by ring
      _ = 2 * 3 ^ (k₀ + T) := by rw [hpow]
  -- 1. Setup
  obtain ⟨_, s1, e1, l1, b1, hs1_35, hs1_36, hs1_37, hs1_38, k1⟩ :=
    towerBlockSetup119_spec R B U s_base h m_cnt i rs m hR hl hb h28 h29 h31 h33 h34 hcap_U hcap_s
  -- 2. Horner
  have hms1 : MemBinField m (s_base + 4 * h) (k₀ + j) s.1 := by
    have h4 : 2 * 3 ^ (k₀ + j) + 2 * 3 ^ (k₀ + j) = 4 * h := by omega
    simpa [h4] using hm_s.1
  obtain ⟨_, s2, m2, e2, _, l2, b2, k2, hm2_acc, hm2_out⟩ :=
    progHornerEval_spec R B 29 30 37 35 36 33 38 39 40 41 42 43 44 45 28 3 21
      (by omega) (by decide) (fun q => q < 37 ∨ 45 < q) (by decide)
      U c_base (s_base + 4 * h) (U + 2 * h) (U + 4 * h) (k₀ + j) m_cnt
      (m_cnt * (72 * h * h + 108 * h + 22) + 14 * h + 4) b s.1
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_Us with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rw [hmc_w]; rcases hdisj_Uc with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rw [hmc_w]; rcases hdisj_Uc with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rw [hmc_w]; rcases hdisj_Uc with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      i s1 m l1 b1 (by rw [hmc_w]; omega) hB2
      ⟨(k1 29 (by omega)).trans h29, (k1 30 (by omega)).trans h30, hs1_37, hs1_35, hs1_36,
       (k1 33 (by omega)).trans h33, hs1_38, (k1 28 (by omega)).trans h28,
       (k1 3 (by omega)).trans h3, (k1 21 (by omega)).trans h21⟩
      hm_b hms1 le_rfl
  -- 3. Multiply by s.2.1
  have hm2_s21 : MemBinField m2 (s_base + 2 * h) (k₀ + j) s.2.1 := by
    intro idx
    have haddr : s_base + 2 * h + idx.val < U ∨ U + 6 * h ≤ s_base + 2 * h + idx.val := by
      rcases hdisj_Us with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    rw [hm2_out _ (by omega) (by omega) (by omega)]
    exact hm_s.2.1 idx
  obtain ⟨_, s3, m3, e3, l3, b3, k3, hm3_prod, hm3_out⟩ :=
    towerBlockMid119_spec R B U s_base (k₀ + j) s.2.1 (∑ l : Fin m_cnt, b l * s.1 ^ l.val)
      i s2 m2 hR l2 b2 hB2
      ((k2 3 (by omega)).trans ((k1 3 (by omega)).trans h3))
      ((k2 21 (by omega)).trans ((k1 21 (by omega)).trans h21))
      ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28))
      ((k2 29 (by omega)).trans ((k1 29 (by omega)).trans h29))
      ((k2 31 (by omega)).trans ((k1 31 (by omega)).trans h31))
      ((k2 33 (by omega)).trans ((k1 33 (by omega)).trans h33))
      ((k2 35 (by omega)).trans hs1_35)
      ((k2 36 (by omega)).trans hs1_36)
      hdisj_Us hcap_U hcap_s hm2_s21 hm2_acc
  -- 4. XOR s.2.2 and copy first h bits to out_base
  have hm3_s22 : MemBinField m3 s_base (k₀ + j) s.2.2 := by
    intro idx
    have haddr : s_base + idx.val < U ∨ U + 6 * h ≤ s_base + idx.val := by
      rcases hdisj_Us with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    rw [hm3_out _ (by omega), hm2_out _ (by omega) (by omega) (by omega)]
    exact hm_s.2.2 idx
  obtain ⟨_, s4, m4, e4, l4, b4, k4, hm4_out_bits, hm4_out⟩ :=
    towerBlockFinish119_spec R B U s_base out_base (k₀ + j)
      (s.2.1 * ∑ l : Fin m_cnt, b l * s.1 ^ l.val) s.2.2
      i s3 m3 hR l3 b3 hB2
      ((k3 3 (by omega)).trans ((k2 3 (by omega)).trans ((k1 3 (by omega)).trans h3)))
      ((k3 21 (by omega)).trans ((k2 21 (by omega)).trans ((k1 21 (by omega)).trans h21)))
      ((k3 28 (by omega)).trans ((k2 28 (by omega)).trans ((k1 28 (by omega)).trans h28)))
      ((k3 31 (by omega)).trans ((k2 31 (by omega)).trans ((k1 31 (by omega)).trans h31)))
      ((k3 32 (by omega)).trans ((k2 32 (by omega)).trans ((k1 32 (by omega)).trans h32)))
      ((k3 33 (by omega)).trans ((k2 33 (by omega)).trans ((k1 33 (by omega)).trans h33)))
      ((k3 35 (by omega)).trans ((k2 35 (by omega)).trans hs1_35))
      hdisj_Us hdisj_Uo hcap_U hcap_s hcap_o hm3_prod hm3_s22
  refine ⟨_, s4, m4,
    budget50 (seq50 e1 (seq50 e2 (seq50 e3 e4))) (by unfold towerBlockCost119 at hf; dsimp only [h, m_cnt] at hf ⊢; omega),
    l4, b4, ?_, ?_, ?_⟩
  · intro q hq
    exact (k4 q (by omega)).trans ((k3 q (by omega)).trans ((k2 q (by omega)).trans (k1 q hq)))
  · intro r
    rw [hm4_out_bits r, towerBlockExt_eval_eq]
  · intro addr hU ho
    rw [hm4_out addr (by omega) ho, hm3_out addr (by omega),
        hm2_out addr (by omega) (by omega) (by omega)]

#print axioms towerBlock119_spec
end Erdos78CZ16

end

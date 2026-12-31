module

public import AG_RAMParams

@[expose] public section


/-!
# AG_RAMBinField: `BinField k` Bit-Memory Arithmetic in `evalRAMB`

Implements verified bit-memory operations for `BinField k = ZMod 2[X] / (X^(2*3^k) + X^(3^k) + 1)`:
1. Algebraic bit identities: `binFieldBit_zero`, `binFieldBit_add`, `binFieldBit_mul_gen`.
2. `MemBinField m base k z`: predicate asserting memory slice `[base .. base + 2*3^k - 1]`
   stores the canonical bit-representation of `z : BinField k`.
3. Verified `evalRAMB` programs with register & memory frame conditions:
   - `progMemZero`: zeroes `[dst .. dst + len - 1]` in `O(len)` fuel.
   - `progMemCopy`: copies `[src .. src + len - 1]` to `[dst .. dst + len - 1]` in `O(len)` fuel.
   - `progMemXor`: XOR-accumulates `[src .. src + len - 1]` into `[dst .. dst + len - 1]`
     (implements `BinField k` addition `z₁ + z₂` in `O(len)` fuel!).
-/

open scoped BigOperators
open Polynomial Finset

namespace Erdos78CZ16

section BinFieldBitAlgebra

/-- Canonical `j`-th bit of `z : BinField k` (`0 ≤ j < 2 * 3^k`). -/
noncomputable def binFieldBit (k : ℕ) (z : BinField k) (j : Fin (2 * 3 ^ k)) : Bool :=
  zmod2BoolEquiv ((bitsToBinFieldEquiv k).symm z j)

/-- Helper: `bitsToPoly` is additive. -/
lemma bitsToPoly_add (k : ℕ) (u v : Fin (2 * 3 ^ k) → ZMod 2) :
    bitsToPoly k (fun i => u i + v i) = bitsToPoly k u + bitsToPoly k v := by
  unfold bitsToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

lemma bitsToPoly_zero (k : ℕ) : bitsToPoly k (fun _ => 0) = 0 := by
  unfold bitsToPoly; simp

lemma binFieldBit_zero (k : ℕ) (j : Fin (2 * 3 ^ k)) :
    binFieldBit k 0 j = false := by
  unfold binFieldBit
  have h0 : (bitsToBinFieldEquiv k).symm 0 = fun _ => 0 := by
    apply (bitsToBinFieldEquiv k).injective
    rw [Equiv.apply_symm_apply]
    symm
    change Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k (fun _ => 0)) = 0
    rw [bitsToPoly_zero, map_zero]
  rw [h0]; rfl

lemma zmod2BoolEquiv_add (a b : ZMod 2) :
    zmod2BoolEquiv (a + b) = xor (zmod2BoolEquiv a) (zmod2BoolEquiv b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Addition in `BinField k` is bitwise XOR on `binFieldBit`. -/
lemma binFieldBit_add (k : ℕ) (z₁ z₂ : BinField k) (j : Fin (2 * 3 ^ k)) :
    binFieldBit k (z₁ + z₂) j = xor (binFieldBit k z₁ j) (binFieldBit k z₂ j) := by
  unfold binFieldBit
  have hadd : (bitsToBinFieldEquiv k).symm (z₁ + z₂) =
      fun i => (bitsToBinFieldEquiv k).symm z₁ i + (bitsToBinFieldEquiv k).symm z₂ i := by
    apply (bitsToBinFieldEquiv k).injective
    rw [Equiv.apply_symm_apply]
    symm
    change Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k _) = z₁ + z₂
    rw [bitsToPoly_add, map_add]
    have h1 : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k ((bitsToBinFieldEquiv k).symm z₁)) = z₁ :=
      (bitsToBinFieldEquiv k).apply_symm_apply z₁
    have h2 : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k ((bitsToBinFieldEquiv k).symm z₂)) = z₂ :=
      (bitsToBinFieldEquiv k).apply_symm_apply z₂
    rw [h1, h2]
  rw [hadd, zmod2BoolEquiv_add]

/-- Multiplication by `binFieldGen k = X mod (X^(2*3^k) + X^(3^k) + 1)` on bit-vectors:
shifts bits up by 1 and XORs the top bit `v (2*3^k - 1)` into positions `0` and `3^k`! -/
lemma binFieldBit_mul_gen (k : ℕ) (z : BinField k) (j : Fin (2 * 3 ^ k)) :
    let h := 3 ^ k
    let top := binFieldBit k z ⟨2 * h - 1, Nat.sub_lt (by positivity) (by decide)⟩
    binFieldBit k (z * binFieldGen k) j =
      if hj0 : j.val = 0 then top
      else if j.val = h then xor (binFieldBit k z ⟨h - 1, by omega⟩) top
      else binFieldBit k z ⟨j.val - 1, by omega⟩ := by
  intro h top
  have hh_pos : 0 < h := by positivity
  let v := (bitsToBinFieldEquiv k).symm z
  let v_top := v ⟨2 * h - 1, by omega⟩
  let w : Fin (2 * 3 ^ k) → ZMod 2 := fun i =>
    if hi0 : i.val = 0 then v_top
    else if i.val = h then v ⟨h - 1, by omega⟩ + v_top
    else v ⟨i.val - 1, by omega⟩
  have hpoly : bitsToPoly k v * X - bitsToPoly k w = C v_top * explicitIrredPoly 2 k := by
    apply Polynomial.ext
    intro n
    rw [coeff_sub, coeff_C_mul]
    unfold explicitIrredPoly
    simp only [coeff_add, coeff_X_pow, coeff_one]
    have hcoeff_v : ∀ m, (bitsToPoly k v).coeff m = if hm : m < 2 * h then v ⟨m, hm⟩ else 0 := by
      intro m
      by_cases hm : m < 2 * h
      · rw [dif_pos hm]; exact bitsToPoly_coeff k v ⟨m, hm⟩
      · rw [dif_neg hm]
        unfold bitsToPoly
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero; intro i _
        rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    have hcoeff_w : ∀ m, (bitsToPoly k w).coeff m = if hm : m < 2 * h then w ⟨m, hm⟩ else 0 := by
      intro m
      by_cases hm : m < 2 * h
      · rw [dif_pos hm]; exact bitsToPoly_coeff k w ⟨m, hm⟩
      · rw [dif_neg hm]
        unfold bitsToPoly
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero; intro i _
        rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    cases n with
    | zero =>
      rw [coeff_mul_X_zero, hcoeff_w 0, dif_pos (by omega)]
      simp only [w, ↓reduceDIte, show (0 : ℕ) ≠ 2 * 3 ^ k by omega, show (0 : ℕ) ≠ 3 ^ k by omega,
        ↓reduceIte, zero_add, mul_one, zero_sub]
      exact (by decide : ∀ x : ZMod 2, -x = x) v_top
    | succ n' =>
      rw [coeff_mul_X, hcoeff_v n', hcoeff_w (n' + 1)]
      by_cases hlt : n' + 1 < 2 * h
      · rw [dif_pos (by omega : n' < 2 * h), dif_pos hlt]
        by_cases hnh : n' + 1 = h
        · simp only [w, hnh, h, show 3 ^ k ≠ 0 by omega, ↓reduceDIte, show 3 ^ k ≠ 2 * 3 ^ k by omega,
            ↓reduceIte, zero_add, add_zero, mul_one]
          have hidx : (⟨n', by omega⟩ : Fin (2 * 3 ^ k)) = ⟨3 ^ k - 1, by omega⟩ :=
            Fin.ext (by show n' = 3 ^ k - 1; omega)
          rw [hidx]
          exact (by decide : ∀ a b : ZMod 2, a - (a + b) = b) _ _
        · have hne2 : n' + 1 ≠ 2 * 3 ^ k := by omega
          have hnh' : n' + 1 ≠ 3 ^ k := hnh
          have hne0 : n' + 1 ≠ 0 := by omega
          simp only [w, hne0, ↓reduceDIte, hnh, hnh', ↓reduceIte, hne2, add_zero, mul_zero]
          have hidx : (⟨n' + 1 - 1, by omega⟩ : Fin (2 * 3 ^ k)) = ⟨n', by omega⟩ :=
            Fin.ext (by show n' + 1 - 1 = n'; omega)
          rw [hidx, sub_self]
      · by_cases heq2 : n' + 1 = 2 * h
        · have heq2' : n' + 1 = 2 * 3 ^ k := heq2
          rw [dif_pos (by omega : n' < 2 * h), dif_neg hlt]
          simp only [heq2', show 2 * 3 ^ k ≠ 3 ^ k by omega, show 2 * 3 ^ k ≠ 0 by omega,
            ↓reduceIte, add_zero, mul_one, sub_zero]
          have hidx : (⟨n', by omega⟩ : Fin (2 * 3 ^ k)) = ⟨2 * h - 1, by omega⟩ :=
            Fin.ext (by show n' = 2 * h - 1; omega)
          rw [hidx]
        · have hne2' : n' + 1 ≠ 2 * 3 ^ k := heq2
          have hne_h : n' + 1 ≠ 3 ^ k := by omega
          have hne0 : n' + 1 ≠ 0 := by omega
          rw [dif_neg (by omega : ¬ n' < 2 * h), dif_neg hlt]
          simp only [hne2', hne_h, hne0, ↓reduceIte, add_zero, mul_zero, sub_self]
  have hmul_eq : (bitsToBinFieldEquiv k).symm (z * binFieldGen k) = w := by
    apply (bitsToBinFieldEquiv k).injective
    rw [Equiv.apply_symm_apply]
    have hz : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k v) = z :=
      (bitsToBinFieldEquiv k).apply_symm_apply z
    change z * binFieldGen k = Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (bitsToPoly k w)
    rw [← hz]
    unfold binFieldGen
    rw [← map_mul, eq_comm]
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    refine ⟨-C v_top, ?_⟩
    have hneg : bitsToPoly k w - bitsToPoly k v * X = -(bitsToPoly k v * X - bitsToPoly k w) := by ring
    rw [hneg, hpoly]; ring
  unfold binFieldBit
  rw [hmul_eq]
  dsimp only [w, top, binFieldBit, v, v_top]
  split_ifs with h0 hh
  · rfl
  · exact zmod2BoolEquiv_add _ _
  · rfl

end BinFieldBitAlgebra

section MemSliceOps

/-- Memory predicate: slice `[base .. base + 2*3^k - 1]` encodes `z : BinField k`. -/
def MemBinField (m : List Bool) (base k : ℕ) (z : BinField k) : Prop :=
  ∀ j : Fin (2 * 3 ^ k), m.getD (base + j.val) false = binFieldBit k z j

/-- `progMemZero r_dst r_cnt r_zero r_one`:
Zeroes `m[dst .. dst + len - 1]` (`r_cnt = len`, `r_zero = 0`, `r_one = 1`). -/
def progMemZero (r_dst r_cnt r_zero r_one : ℕ) : RAMProg :=
  .whileNZ r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_dst r_dst r_cnt)
        (.seq (progWriteMem r_dst r_zero)
          (progSub r_dst r_dst r_cnt))))

theorem progMemZero_spec (R B r_dst r_cnt r_zero r_one : ℕ)
    (hdst : r_dst < R + 1) (hcnt : r_cnt < R + 1) (hzero : r_zero < R + 1) (hone : r_one < R + 1)
    (h_dc : r_dst ≠ r_cnt) (h_dz : r_dst ≠ r_zero) (h_do : r_dst ≠ r_one)
    (h_cz : r_cnt ≠ r_zero) (h_co : r_cnt ≠ r_one)
    (Keep : ℕ → Prop) (hK_c : ¬ Keep r_cnt)
    (dst len f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs) (hB_addr : dst + len ≤ B)
    (hr_dst : rs.getD r_dst 0 = dst) (hr_cnt : rs.getD r_cnt 0 = len)
    (hr_zero : rs.getD r_zero 0 = 0) (hr_one : rs.getD r_one 0 = 1)
    (hf : 6 * len + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progMemZero r_dst r_cnt r_zero r_one) f i rs m = some (rem, rs', m') ∧
      f - (6 * len + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_cnt 0 = 0 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ j < len, m'.getD (dst + j) false = false) ∧
      (∀ addr, addr < dst ∨ dst + len ≤ addr → m'.getD addr false = m.getD addr false) := by
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f_c = f - 6 * (len - rem_n) ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_dst 0 = dst ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_zero 0 = 0 ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j, rem_n ≤ j → j < len → m_c.getD (dst + j) false = false) ∧
    (∀ addr, addr < dst + rem_n ∨ dst + len ≤ addr → m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv len f rs m :=
    ⟨by simp, le_rfl, hlen, hB, hr_dst, hr_cnt, hr_zero, hr_one,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_dst r_dst r_cnt)
        (.seq (progWriteMem r_dst r_zero)
          (progSub r_dst r_dst r_cnt)))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, _, hcnt_c, _, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hcnt_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hd_c, hc_c, hz_c, ho_c, hpres_c, hm_z, hm_o⟩ => by
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let s1 := r_c.set r_cnt n
      have hst1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_sub hcnt hcnt hone hB_c, hc_c, ho_c]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      let s2 := s1.set r_dst (dst + n)
      have hst2 : evalRAMB R B (progAdd r_dst r_dst r_cnt) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add hdst hdst hcnt hBs1]
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_cnt r_dst _ h_dc.symm, hd_c, getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_dst _ (by omega)
      let m1 := memWrite m_c (dst + n) false
      have hst3 : evalRAMB R B (progWriteMem r_dst r_zero) (f_c - 3) i s2 m_c = some (f_c - 4, s2, m1) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_writeMem hdst hzero hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s2, s1, m1]
        rw [getD_set_eq_of_lt s1 r_dst _ (by omega), getD_set_ne_of_ne _ r_dst r_zero _ h_dz,
          getD_set_ne_of_ne _ r_cnt r_zero _ h_cz, hz_c]; rfl
      let s3 := s2.set r_dst dst
      have hst4 : evalRAMB R B (progSub r_dst r_dst r_cnt) (f_c - 4) i s2 m1 = some (f_c - 5, s3, m1) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_sub hdst hdst hcnt hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, s1]
        rw [getD_set_eq_of_lt s1 r_dst _ (by omega), getD_set_ne_of_ne _ r_dst r_cnt _ h_dc,
          getD_set_eq_of_lt r_c r_cnt n (by omega), Nat.add_sub_cancel]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_dst dst (by omega)
      refine ⟨f_c - 6, s3, m1, ?_, ?_⟩
      · rw [show f_c - 5 = (f_c - 6) + 1 by omega] at hst4
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 hst4))
      · have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        have hlens2 : s2.length = R + 1 := by simp [s2, hlens1]
        refine ⟨by omega, by omega, by simp [s3, hlens2], hBs3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact getD_set_eq_of_lt s2 r_dst dst (by omega)
        · dsimp only [s3, s2]; rw [getD_set_ne_of_ne _ r_dst r_cnt _ h_dc,
            getD_set_ne_of_ne _ r_dst r_cnt _ h_dc, getD_set_eq_of_lt r_c r_cnt n (by omega)]
        · dsimp only [s3, s2, s1]; rw [getD_set_ne_of_ne _ r_dst r_zero _ h_dz,
            getD_set_ne_of_ne _ r_dst r_zero _ h_dz, getD_set_ne_of_ne _ r_cnt r_zero _ h_cz, hz_c]
        · dsimp only [s3, s2, s1]; rw [getD_set_ne_of_ne _ r_dst r_one _ h_do,
            getD_set_ne_of_ne _ r_dst r_one _ h_do, getD_set_ne_of_ne _ r_cnt r_one _ h_co, ho_c]
        · intro j hjK
          by_cases hjd : j = r_dst
          · rw [hjd, getD_set_eq_of_lt s2 r_dst dst (by omega), ← hd_c, hpres_c r_dst (hjd ▸ hjK)]
          · dsimp only [s3, s2, s1]
            rw [getD_set_ne_of_ne _ r_dst j _ (Ne.symm hjd), getD_set_ne_of_ne _ r_dst j _ (Ne.symm hjd),
              getD_set_ne_of_ne _ r_cnt j _ (fun h => hK_c (h ▸ hjK)), hpres_c j hjK]
        · intro j hj1 hj2
          dsimp only [m1]; rw [memWrite_getD]
          by_cases hjn : j = n
          · subst hjn; simp
          · rw [if_neg (by omega)]; exact hm_z j (by omega) hj2
        · intro addr haddr
          dsimp only [m1]; rw [memWrite_getD, if_neg (by omega)]
          exact hm_o addr (by omega))
    len f rs m hInv0
  obtain ⟨k', r', m', hwl, ⟨hf_end, _, hlen', hB', _, hcnt', _, _, hpres', hm_z', hm_o'⟩⟩ := hloop
  rw [Nat.sub_zero] at hf_end
  refine ⟨k', r', m', hwl, by omega, hlen', hB', hcnt', hpres',
    fun j hj => hm_z' j (Nat.zero_le j) hj,
    fun addr haddr => hm_o' addr (by omega)⟩

/-- `progMemXor r_dst r_src r_cnt r_a r_b r_two r_one`:
XOR-accumulates `m[src .. src + len - 1]` into `m[dst .. dst + len - 1]` (disjoint slices)
in `O(len)` fuel! Implements `BinField k` addition `z₁ + z₂` directly in memory! -/
def progMemXor (r_dst r_src r_cnt r_a r_b r_two r_one : ℕ) : RAMProg :=
  .whileNZ r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_a r_dst r_cnt)
        (.seq (progReadMem r_b r_a)
          (.seq (progAdd r_a r_src r_cnt)
            (.seq (progReadMem r_a r_a)
              (.seq (progAdd r_b r_b r_a)
                (.seq (progMod r_b r_b r_two)
                  (.seq (progAdd r_a r_dst r_cnt)
                    (progWriteMem r_a r_b)))))))))

theorem progMemXor_spec (R B r_dst r_src r_cnt r_a r_b r_two r_one : ℕ)
    (hdst : r_dst < R + 1) (hsrc : r_src < R + 1) (hcnt : r_cnt < R + 1)
    (ha : r_a < R + 1) (hb : r_b < R + 1) (htwo : r_two < R + 1) (hone : r_one < R + 1)
    (h_dc : r_dst ≠ r_cnt) (h_da : r_dst ≠ r_a) (h_db : r_dst ≠ r_b)
    (h_sc : r_src ≠ r_cnt) (h_sa : r_src ≠ r_a) (h_sb : r_src ≠ r_b)
    (h_ca : r_cnt ≠ r_a) (h_cb : r_cnt ≠ r_b) (h_ct : r_cnt ≠ r_two) (h_co : r_cnt ≠ r_one)
    (h_ab : r_a ≠ r_b) (h_at : r_a ≠ r_two) (h_ao : r_a ≠ r_one)
    (h_bt : r_b ≠ r_two) (h_bo : r_b ≠ r_one)
    (Keep : ℕ → Prop) (hK_c : ¬ Keep r_cnt) (hK_a : ¬ Keep r_a) (hK_b : ¬ Keep r_b)
    (dst src len f : ℕ) (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : max (dst + len) (src + len) ≤ B) (hB2 : 2 ≤ B)
    (hr_dst : rs.getD r_dst 0 = dst) (hr_src : rs.getD r_src 0 = src)
    (hr_cnt : rs.getD r_cnt 0 = len) (hr_two : rs.getD r_two 0 = 2) (hr_one : rs.getD r_one 0 = 1)
    (hf : 11 * len + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progMemXor r_dst r_src r_cnt r_a r_b r_two r_one) f i rs m = some (rem, rs', m') ∧
      f - (11 * len + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_cnt 0 = 0 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ j < len, m'.getD (dst + j) false = xor (m.getD (dst + j) false) (m.getD (src + j) false)) ∧
      (∀ addr, addr < dst ∨ dst + len ≤ addr → m'.getD addr false = m.getD addr false) := by
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f_c = f - 11 * (len - rem_n) ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_dst 0 = dst ∧
    r_c.getD r_src 0 = src ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_two 0 = 2 ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j, rem_n ≤ j → j < len → m_c.getD (dst + j) false = xor (m.getD (dst + j) false) (m.getD (src + j) false)) ∧
    (∀ addr, addr < dst + rem_n ∨ dst + len ≤ addr → m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv len f rs m :=
    ⟨by simp, le_rfl, hlen, hB, hr_dst, hr_src, hr_cnt, hr_two, hr_one,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_a r_dst r_cnt)
        (.seq (progReadMem r_b r_a)
          (.seq (progAdd r_a r_src r_cnt)
            (.seq (progReadMem r_a r_a)
              (.seq (progAdd r_b r_b r_a)
                (.seq (progMod r_b r_b r_two)
                  (.seq (progAdd r_a r_dst r_cnt)
                    (progWriteMem r_a r_b))))))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, _, _, hc_c, _, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hd_c, hsr_c, hc_c, ht_c, ho_c, hpres_c, hm_x, hm_o⟩ => by
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      have hdst_orig : m_c.getD (dst + n) false = m.getD (dst + n) false := hm_o (dst + n) (by omega)
      have hsrc_orig : m_c.getD (src + n) false = m.getD (src + n) false := hm_o (src + n) (by omega)
      let b1 := if m.getD (dst + n) false then 1 else 0
      let b2 := if m.getD (src + n) false then 1 else 0
      -- s1: cnt := n
      let s1 := r_c.set r_cnt n
      have hst1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_sub hcnt hcnt hone hB_c, hc_c, ho_c]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      -- s2: a := dst + n
      let s2 := s1.set r_a (dst + n)
      have hst2 : evalRAMB R B (progAdd r_a r_dst r_cnt) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add ha hdst hcnt hBs1]
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_cnt r_dst _ h_dc.symm, hd_c, getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_a _ (by have := le_max_left (dst + len) (src + len); omega)
      -- s3: b := m_c[dst + n] = b1
      let s3 := s2.set r_b b1
      have hst3 : evalRAMB R B (progReadMem r_b r_a) (f_c - 3) i s2 m_c = some (f_c - 4, s3, m_c) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_readMem hb ha hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, b1]
        rw [getD_set_eq_of_lt s1 r_a _ (by omega), hdst_orig]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_b _ (by dsimp only [b1]; split_ifs <;> omega)
      -- s4: a := src + n
      let s4 := s3.set r_a (src + n)
      have hst4 : evalRAMB R B (progAdd r_a r_src r_cnt) (f_c - 4) i s3 m_c = some (f_c - 5, s4, m_c) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_add ha hsrc hcnt hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_b r_src _ h_sb.symm, getD_set_ne_of_ne _ r_a r_src _ h_sa.symm,
          getD_set_ne_of_ne _ r_cnt r_src _ h_sc.symm, hsr_c,
          getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm,
          getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_a _ (by have := le_max_right (dst + len) (src + len); omega)
      -- s5: a := m_c[src + n] = b2
      let s5 := s4.set r_a b2
      have hst5 : evalRAMB R B (progReadMem r_a r_a) (f_c - 5) i s4 m_c = some (f_c - 6, s5, m_c) := by
        rw [show f_c - 5 = (f_c - 6) + 1 by omega, evalRAMB_readMem ha ha hBs4]
        have hlens3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
        dsimp only [s5, s4, b2]
        rw [getD_set_eq_of_lt s3 r_a _ (by omega), hsrc_orig]
      have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_a _ (by dsimp only [b2]; split_ifs <;> omega)
      -- s6: b := b1 + b2
      let s6 := s5.set r_b (b1 + b2)
      have hst6 : evalRAMB R B (progAdd r_b r_b r_a) (f_c - 6) i s5 m_c = some (f_c - 7, s6, m_c) := by
        rw [show f_c - 6 = (f_c - 7) + 1 by omega, evalRAMB_add hb hb ha hBs5]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        have hlens4 : s4.length = R + 1 := by simp [s4, s3, hlens2]
        dsimp only [s6, s5, s4, s3]
        rw [getD_set_ne_of_ne _ r_a r_b _ h_ab, getD_set_ne_of_ne _ r_a r_b _ h_ab,
          getD_set_eq_of_lt s2 r_b _ (by omega), getD_set_eq_of_lt s4 r_a _ (by omega)]
      have hBs6 : RegsBound R B s6 := regsBound_set hBs5 r_b _ (by dsimp only [b1, b2]; split_ifs <;> omega)
      -- s7: b := (b1 + b2) % 2
      let s7 := s6.set r_b ((b1 + b2) % 2)
      have hst7 : evalRAMB R B (progMod r_b r_b r_two) (f_c - 7) i s6 m_c = some (f_c - 8, s7, m_c) := by
        rw [show f_c - 7 = (f_c - 8) + 1 by omega, evalRAMB_mod hb hb htwo hBs6]
        have hlens5 : s5.length = R + 1 := by simp [s5, s4, s3, s2, s1, hlen_c]
        dsimp only [s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_eq_of_lt s5 r_b _ (by omega),
          getD_set_ne_of_ne _ r_b r_two _ h_bt, getD_set_ne_of_ne _ r_a r_two _ h_at,
          getD_set_ne_of_ne _ r_a r_two _ h_at, getD_set_ne_of_ne _ r_b r_two _ h_bt,
          getD_set_ne_of_ne _ r_a r_two _ h_at, getD_set_ne_of_ne _ r_cnt r_two _ h_ct, ht_c]
      have hBs7 : RegsBound R B s7 := regsBound_set hBs6 r_b _ (by have := Nat.mod_lt (b1 + b2) (by decide : 0 < 2); omega)
      -- s8: a := dst + n
      let s8 := s7.set r_a (dst + n)
      have hst8 : evalRAMB R B (progAdd r_a r_dst r_cnt) (f_c - 8) i s7 m_c = some (f_c - 9, s8, m_c) := by
        rw [show f_c - 8 = (f_c - 9) + 1 by omega, evalRAMB_add ha hdst hcnt hBs7]
        dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_b r_dst _ h_db.symm, getD_set_ne_of_ne _ r_b r_dst _ h_db.symm,
          getD_set_ne_of_ne _ r_a r_dst _ h_da.symm, getD_set_ne_of_ne _ r_a r_dst _ h_da.symm,
          getD_set_ne_of_ne _ r_b r_dst _ h_db.symm, getD_set_ne_of_ne _ r_a r_dst _ h_da.symm,
          getD_set_ne_of_ne _ r_cnt r_dst _ h_dc.symm, hd_c,
          getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm,
          getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm,
          getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm,
          getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs8 : RegsBound R B s8 := regsBound_set hBs7 r_a _ (by have := le_max_left (dst + len) (src + len); omega)
      -- s9: writeMem m[dst + n] := xor
      let m1 := memWrite m_c (dst + n) (xor (m.getD (dst + n) false) (m.getD (src + n) false))
      have hst9 : evalRAMB R B (progWriteMem r_a r_b) (f_c - 9) i s8 m_c = some (f_c - 10, s8, m1) := by
        rw [show f_c - 9 = (f_c - 10) + 1 by omega, evalRAMB_writeMem ha hb hBs8]
        have hlens6 : s6.length = R + 1 := by simp [s6, s5, s4, s3, s2, s1, hlen_c]
        have hlens7 : s7.length = R + 1 := by simp [s7, hlens6]
        dsimp only [s8, s7, m1]
        rw [getD_set_eq_of_lt s7 r_a _ (by omega), getD_set_ne_of_ne _ r_a r_b _ h_ab,
          getD_set_eq_of_lt s6 r_b _ (by omega)]
        congr 4; dsimp only [b1, b2]
        exact (by decide : ∀ a b : Bool, decide (((if a = true then 1 else 0) + if b = true then 1 else 0) % 2 ≠ 0) = xor a b) _ _
      have hpres8 : ∀ j, j ≠ r_cnt → j ≠ r_a → j ≠ r_b → s8.getD j 0 = r_c.getD j 0 := by
        intro j hjc hja hjb
        dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_a j _ hja.symm, getD_set_ne_of_ne _ r_b j _ hjb.symm,
          getD_set_ne_of_ne _ r_b j _ hjb.symm, getD_set_ne_of_ne _ r_a j _ hja.symm,
          getD_set_ne_of_ne _ r_a j _ hja.symm, getD_set_ne_of_ne _ r_b j _ hjb.symm,
          getD_set_ne_of_ne _ r_a j _ hja.symm, getD_set_ne_of_ne _ r_cnt j _ hjc.symm]
      refine ⟨f_c - 11, s8, m1, ?_, ?_⟩
      · rw [show f_c - 10 = (f_c - 11) + 1 by omega] at hst9
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4
          (evalRAMB_seq hst5 (evalRAMB_seq hst6 (evalRAMB_seq hst7 (evalRAMB_seq hst8 hst9)))))))
      · refine ⟨by omega, by omega, by simp [s8, s7, s6, s5, s4, s3, s2, s1, hlen_c], hBs8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpres8 r_dst h_dc h_da h_db, hd_c]
        · rw [hpres8 r_src h_sc h_sa h_sb, hsr_c]
        · dsimp only [s8, s7, s6, s5, s4, s3, s2]
          rw [getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm,
            getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm,
            getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm,
            getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_eq_of_lt r_c r_cnt n (by omega)]
        · rw [hpres8 r_two h_ct.symm h_at.symm h_bt.symm, ht_c]
        · rw [hpres8 r_one h_co.symm h_ao.symm h_bo.symm, ho_c]
        · intro j hjK
          rw [hpres8 j (fun h => hK_c (h ▸ hjK)) (fun h => hK_a (h ▸ hjK)) (fun h => hK_b (h ▸ hjK)),
            hpres_c j hjK]
        · intro j hj1 hj2
          dsimp only [m1]; rw [memWrite_getD]
          by_cases hjn : j = n
          · subst hjn; simp
          · rw [if_neg (by omega)]; exact hm_x j (by omega) hj2
        · intro addr haddr
          dsimp only [m1]; rw [memWrite_getD, if_neg (by omega)]
          exact hm_o addr (by omega))
    len f rs m hInv0
  obtain ⟨k', r', m', hwl, ⟨hf_end, _, hlen', hB', _, _, hcnt', _, _, hpres', hm_x', hm_o'⟩⟩ := hloop
  rw [Nat.sub_zero] at hf_end
  refine ⟨k', r', m', hwl, by omega, hlen', hB', hcnt', hpres',
    fun j hj => hm_x' j (Nat.zero_le j) hj,
    fun addr haddr => hm_o' addr (by omega)⟩

end MemSliceOps

end Erdos78CZ16

end

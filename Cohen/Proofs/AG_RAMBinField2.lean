module

public import AG_RAMBinField

@[expose] public section


/-!
# AG_RAMBinField2: `BinField k` Copy, `MulX`, and General Multiplication in `evalRAMB`

Builds on `AG_RAMBinField` (`progMemZero`, `progMemXor`, `binFieldBit_mul_gen`) to provide:
1. `progMemCopy`: copies `[src .. src + len - 1]` to `[dst .. dst + len - 1]` (disjoint) in `O(len)` fuel.
2. `progBinFieldMulX`: in-place multiplies `MemBinField m buf k z` by `binFieldGen k` in `O(3^k)` fuel.
3. `progBinFieldMul`: multiplies `MemBinField m base_a k a` and `MemBinField m base_b k b`
   into `MemBinField m' base_dst k (a * b)` (using one `2*3^k`-bit scratch `base_tmp`) in `O((3^k)^2)` fuel.
-/

open scoped BigOperators
open Polynomial Finset

namespace Erdos78CZ16

section MemCopy

/-- `progMemCopy r_dst r_src r_cnt r_a r_b r_one`:
copies `m[src .. src + len - 1]` into `m[dst .. dst + len - 1]` (disjoint slices) in `O(len)` fuel. -/
def progMemCopy (r_dst r_src r_cnt r_a r_b r_one : ℕ) : RAMProg :=
  .whileNZ r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_a r_src r_cnt)
        (.seq (progReadMem r_b r_a)
          (.seq (progAdd r_a r_dst r_cnt)
            (progWriteMem r_a r_b)))))

theorem progMemCopy_spec (R B r_dst r_src r_cnt r_a r_b r_one : ℕ)
    (hdst : r_dst < R + 1) (hsrc : r_src < R + 1) (hcnt : r_cnt < R + 1)
    (ha : r_a < R + 1) (hb : r_b < R + 1) (hone : r_one < R + 1)
    (h_dc : r_dst ≠ r_cnt) (h_da : r_dst ≠ r_a) (h_db : r_dst ≠ r_b)
    (h_sc : r_src ≠ r_cnt) (h_sa : r_src ≠ r_a) (h_sb : r_src ≠ r_b)
    (h_ca : r_cnt ≠ r_a) (h_cb : r_cnt ≠ r_b) (h_co : r_cnt ≠ r_one)
    (h_ab : r_a ≠ r_b) (h_ao : r_a ≠ r_one) (h_bo : r_b ≠ r_one)
    (Keep : ℕ → Prop) (hK_c : ¬ Keep r_cnt) (hK_a : ¬ Keep r_a) (hK_b : ¬ Keep r_b)
    (dst src len f : ℕ) (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : max (dst + len) (src + len) ≤ B) (hB1 : 1 ≤ B)
    (hr_dst : rs.getD r_dst 0 = dst) (hr_src : rs.getD r_src 0 = src)
    (hr_cnt : rs.getD r_cnt 0 = len) (hr_one : rs.getD r_one 0 = 1)
    (hf : 7 * len + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progMemCopy r_dst r_src r_cnt r_a r_b r_one) f i rs m = some (rem, rs', m') ∧
      f - (7 * len + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_cnt 0 = 0 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ j < len, m'.getD (dst + j) false = m.getD (src + j) false) ∧
      (∀ addr, addr < dst ∨ dst + len ≤ addr → m'.getD addr false = m.getD addr false) := by
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f_c = f - 7 * (len - rem_n) ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_dst 0 = dst ∧
    r_c.getD r_src 0 = src ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j, rem_n ≤ j → j < len → m_c.getD (dst + j) false = m.getD (src + j) false) ∧
    (∀ addr, addr < dst + rem_n ∨ dst + len ≤ addr → m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv len f rs m :=
    ⟨by simp, le_rfl, hlen, hB, hr_dst, hr_src, hr_cnt, hr_one,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_a r_src r_cnt)
        (.seq (progReadMem r_b r_a)
          (.seq (progAdd r_a r_dst r_cnt)
            (progWriteMem r_a r_b))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, _, _, hc_c, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hd_c, hsr_c, hc_c, ho_c, hpres_c, hm_cp, hm_o⟩ => by
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      have hsrc_orig : m_c.getD (src + n) false = m.getD (src + n) false := hm_o (src + n) (by omega)
      let b0 := if m.getD (src + n) false then 1 else 0
      let s1 := r_c.set r_cnt n
      have hst1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_sub hcnt hcnt hone hB_c, hc_c, ho_c]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      let s2 := s1.set r_a (src + n)
      have hst2 : evalRAMB R B (progAdd r_a r_src r_cnt) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add ha hsrc hcnt hBs1]
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_cnt r_src _ h_sc.symm, hsr_c, getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_a _ (by have := le_max_right (dst + len) (src + len); omega)
      let s3 := s2.set r_b b0
      have hst3 : evalRAMB R B (progReadMem r_b r_a) (f_c - 3) i s2 m_c = some (f_c - 4, s3, m_c) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_readMem hb ha hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, b0]
        rw [getD_set_eq_of_lt s1 r_a _ (by omega), hsrc_orig]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_b _ (by dsimp only [b0]; split_ifs <;> omega)
      let s4 := s3.set r_a (dst + n)
      have hst4 : evalRAMB R B (progAdd r_a r_dst r_cnt) (f_c - 4) i s3 m_c = some (f_c - 5, s4, m_c) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_add ha hdst hcnt hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_b r_dst _ h_db.symm, getD_set_ne_of_ne _ r_a r_dst _ h_da.symm,
          getD_set_ne_of_ne _ r_cnt r_dst _ h_dc.symm, hd_c,
          getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm,
          getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_a _ (by have := le_max_left (dst + len) (src + len); omega)
      let m1 := memWrite m_c (dst + n) (m.getD (src + n) false)
      have hst5 : evalRAMB R B (progWriteMem r_a r_b) (f_c - 5) i s4 m_c = some (f_c - 6, s4, m1) := by
        rw [show f_c - 5 = (f_c - 6) + 1 by omega, evalRAMB_writeMem ha hb hBs4]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        have hlens3 : s3.length = R + 1 := by simp [s3, hlens2]
        dsimp only [s4, s3, m1]
        rw [getD_set_eq_of_lt s3 r_a _ (by omega), getD_set_ne_of_ne _ r_a r_b _ h_ab,
          getD_set_eq_of_lt s2 r_b _ (by omega)]
        congr 4; dsimp only [b0]
        exact (by decide : ∀ b : Bool, decide ((if b = true then 1 else 0) ≠ 0) = b) _
      have hpres4 : ∀ j, j ≠ r_cnt → j ≠ r_a → j ≠ r_b → s4.getD j 0 = r_c.getD j 0 := by
        intro j hjc hja hjb
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_a j _ hja.symm, getD_set_ne_of_ne _ r_b j _ hjb.symm,
          getD_set_ne_of_ne _ r_a j _ hja.symm, getD_set_ne_of_ne _ r_cnt j _ hjc.symm]
      refine ⟨f_c - 7, s4, m1, ?_, ?_⟩
      · rw [show f_c - 6 = (f_c - 7) + 1 by omega] at hst5
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4 hst5)))
      · refine ⟨by omega, by omega, by simp [s4, s3, s2, s1, hlen_c], hBs4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpres4 r_dst h_dc h_da h_db, hd_c]
        · rw [hpres4 r_src h_sc h_sa h_sb, hsr_c]
        · dsimp only [s4, s3, s2]
          rw [getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_ne_of_ne _ r_b r_cnt _ h_cb.symm,
            getD_set_ne_of_ne _ r_a r_cnt _ h_ca.symm, getD_set_eq_of_lt r_c r_cnt n (by omega)]
        · rw [hpres4 r_one h_co.symm h_ao.symm h_bo.symm, ho_c]
        · intro j hjK
          rw [hpres4 j (fun h => hK_c (h ▸ hjK)) (fun h => hK_a (h ▸ hjK)) (fun h => hK_b (h ▸ hjK)),
            hpres_c j hjK]
        · intro j hj1 hj2
          dsimp only [m1]; rw [memWrite_getD]
          by_cases hjn : j = n
          · subst hjn; simp
          · rw [if_neg (by omega)]; exact hm_cp j (by omega) hj2
        · intro addr haddr
          dsimp only [m1]; rw [memWrite_getD, if_neg (by omega)]
          exact hm_o addr (by omega))
    len f rs m hInv0
  obtain ⟨k', r', m', hwl, ⟨hf_end, _, hlen', hB', _, _, hcnt', _, hpres', hm_cp', hm_o'⟩⟩ := hloop
  rw [Nat.sub_zero] at hf_end
  refine ⟨k', r', m', hwl, by omega, hlen', hB', hcnt', hpres',
    fun j hj => hm_cp' j (Nat.zero_le j) hj,
    fun addr haddr => hm_o' addr (by omega)⟩

end MemCopy

section BinFieldMulX

/-- `progBinFieldMulX r_buf r_h r_cnt r_a r_b r_top r_two r_one`:
in-place multiplies the `BinField k` element stored at `[buf .. buf + 2*h - 1]` (where `h = 3^k`)
by `binFieldGen k = X mod (X^(2*h) + X^h + 1)` in `O(h)` fuel!
Precondition: `r_buf = buf`, `r_h = h = 3^k`, `r_two = 2`, `r_one = 1`.
Modifies only `r_cnt, r_a, r_b, r_top` and memory slice `[buf .. buf + 2*h - 1]`. -/
def progBinFieldMulX (r_buf r_h r_cnt r_a r_b r_top r_two r_one : ℕ) : RAMProg :=
  -- cnt := 2 * h - 1
  .seq (progAdd r_cnt r_h r_h)
    (.seq (progSub r_cnt r_cnt r_one)
      -- top := m[buf + 2*h - 1]
      (.seq (progAdd r_a r_buf r_cnt)
        (.seq (progReadMem r_top r_a)
          -- shift loop: for j = 2*h - 1 down to 1: m[buf + j] := m[buf + j - 1]
          (.seq
            (.whileNZ r_cnt
              (.seq (progAdd r_a r_buf r_cnt)
                (.seq (progSub r_cnt r_cnt r_one)
                  (.seq (progAdd r_b r_buf r_cnt)
                    (.seq (progReadMem r_b r_b)
                      (progWriteMem r_a r_b))))))
            -- m[buf + 0] := top
            (.seq (progWriteMem r_buf r_top)
              -- m[buf + h] := m[buf + h] xor top
              (.seq (progAdd r_a r_buf r_h)
                (.seq (progReadMem r_b r_a)
                  (.seq (progAdd r_b r_b r_top)
                    (.seq (progMod r_b r_b r_two)
                      (progWriteMem r_a r_b))))))))))

theorem progBinFieldMulX_spec (R B r_buf r_h r_cnt r_a r_b r_top r_two r_one : ℕ)
    (hbuf : r_buf < R + 1) (hh : r_h < R + 1) (hcnt : r_cnt < R + 1)
    (ha : r_a < R + 1) (hb : r_b < R + 1) (htop : r_top < R + 1)
    (htwo : r_two < R + 1) (hone : r_one < R + 1)
    (h_bu_c : r_buf ≠ r_cnt) (h_bu_a : r_buf ≠ r_a) (h_bu_b : r_buf ≠ r_b) (h_bu_t : r_buf ≠ r_top)
    (h_h_c : r_h ≠ r_cnt) (h_h_a : r_h ≠ r_a) (h_h_b : r_h ≠ r_b) (h_h_t : r_h ≠ r_top)
    (h_c_a : r_cnt ≠ r_a) (h_c_b : r_cnt ≠ r_b) (h_c_t : r_cnt ≠ r_top)
    (h_c_2 : r_cnt ≠ r_two) (h_c_1 : r_cnt ≠ r_one)
    (h_a_b : r_a ≠ r_b) (h_a_t : r_a ≠ r_top) (h_a_2 : r_a ≠ r_two) (h_a_1 : r_a ≠ r_one)
    (h_b_t : r_b ≠ r_top) (h_b_2 : r_b ≠ r_two) (h_b_1 : r_b ≠ r_one)
    (h_t_2 : r_top ≠ r_two) (h_t_1 : r_top ≠ r_one)
    (Keep : ℕ → Prop) (hK_c : ¬ Keep r_cnt) (hK_a : ¬ Keep r_a)
    (hK_b : ¬ Keep r_b) (hK_t : ¬ Keep r_top)
    (buf k f : ℕ) (z : BinField k)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : buf + 2 * 3 ^ k ≤ B) (hB2 : 2 ≤ B)
    (hr_buf : rs.getD r_buf 0 = buf) (hr_h : rs.getD r_h 0 = 3 ^ k)
    (hr_two : rs.getD r_two 0 = 2) (hr_one : rs.getD r_one 0 = 1)
    (hm_z : MemBinField m buf k z)
    (hf : 14 * 3 ^ k + 12 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progBinFieldMulX r_buf r_h r_cnt r_a r_b r_top r_two r_one) f i rs m = some (rem, rs', m') ∧
      f - (14 * 3 ^ k + 12) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' buf k (z * binFieldGen k) ∧
      (∀ addr, addr < buf ∨ buf + 2 * 3 ^ k ≤ addr → m'.getD addr false = m.getD addr false) := by
  set h := 3 ^ k
  have hh_pos : 0 < h := by positivity
  let top_bool := m.getD (buf + (2 * h - 1)) false
  let top_nat := if top_bool then 1 else 0
  have htop_eq : top_bool = binFieldBit k z ⟨2 * h - 1, Nat.sub_lt (by omega) (by decide)⟩ :=
    hm_z ⟨2 * h - 1, Nat.sub_lt (by omega) (by decide)⟩
  -- Prelude: 4 steps
  let p1 := rs.set r_cnt (2 * h)
  have hp1 : evalRAMB R B (progAdd r_cnt r_h r_h) f i rs m = some (f - 1, p1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]
    rw [evalRAMB_add hcnt hh hh hB, hr_h]; simp [p1, two_mul]
  have hBp1 : RegsBound R B p1 := regsBound_set hB r_cnt _ (by omega)
  let p2 := p1.set r_cnt (2 * h - 1)
  have hp2 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f - 1) i p1 m = some (f - 2, p2, m) := by
    rw [show f - 1 = (f - 2) + 1 by omega, evalRAMB_sub hcnt hcnt hone hBp1]
    dsimp only [p2, p1]
    rw [getD_set_eq_of_lt rs r_cnt _ (by omega), getD_set_ne_of_ne _ r_cnt r_one _ h_c_1, hr_one]
  have hBp2 : RegsBound R B p2 := regsBound_set hBp1 r_cnt _ (by omega)
  let p3 := p2.set r_a (buf + (2 * h - 1))
  have hp3 : evalRAMB R B (progAdd r_a r_buf r_cnt) (f - 2) i p2 m = some (f - 3, p3, m) := by
    rw [show f - 2 = (f - 3) + 1 by omega, evalRAMB_add ha hbuf hcnt hBp2]
    have hlenp1 : p1.length = R + 1 := by simp [p1, hlen]
    dsimp only [p3, p2, p1]
    rw [getD_set_ne_of_ne _ r_cnt r_buf _ h_bu_c.symm, getD_set_ne_of_ne _ r_cnt r_buf _ h_bu_c.symm, hr_buf,
      getD_set_eq_of_lt p1 r_cnt _ (by omega)]
  have hBp3 : RegsBound R B p3 := regsBound_set hBp2 r_a _ (by omega)
  let p4 := p3.set r_top top_nat
  have hp4 : evalRAMB R B (progReadMem r_top r_a) (f - 3) i p3 m = some (f - 4, p4, m) := by
    rw [show f - 3 = (f - 4) + 1 by omega, evalRAMB_readMem htop ha hBp3]
    have hlenp2 : p2.length = R + 1 := by simp [p2, p1, hlen]
    dsimp only [p4, p3, top_nat, top_bool]
    rw [getD_set_eq_of_lt p2 r_a _ (by omega)]
  have hBp4 : RegsBound R B p4 := regsBound_set hBp3 r_top _ (by dsimp only [top_nat]; split_ifs <;> omega)
  have hlenp4 : p4.length = R + 1 := by simp [p4, p3, p2, p1, hlen]
  have hpres_p4 : ∀ j, j ≠ r_cnt → j ≠ r_a → j ≠ r_top → p4.getD j 0 = rs.getD j 0 := by
    intro j hjc hja hjt
    dsimp only [p4, p3, p2, p1]
    rw [getD_set_ne_of_ne _ r_top j _ hjt.symm, getD_set_ne_of_ne _ r_a j _ hja.symm,
      getD_set_ne_of_ne _ r_cnt j _ hjc.symm, getD_set_ne_of_ne _ r_cnt j _ hjc.symm]
  -- Shift loop: 7 * (2*h - 1) + 1 fuel
  let f_loop := f - 4
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f_c = f_loop - 7 * ((2 * h - 1) - rem_n) ∧
    rem_n ≤ 2 * h - 1 ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_buf 0 = buf ∧
    r_c.getD r_h 0 = h ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_top 0 = top_nat ∧
    r_c.getD r_two 0 = 2 ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j, rem_n < j → j < 2 * h → m_c.getD (buf + j) false = m.getD (buf + (j - 1)) false) ∧
    (∀ addr, addr ≤ buf + rem_n ∨ buf + 2 * h ≤ addr → m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv (2 * h - 1) f_loop p4 m := by
    refine ⟨by simp, le_rfl, hlenp4, hBp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j h1 h2 => by omega, fun _ _ => rfl⟩
    · rw [hpres_p4 r_buf h_bu_c h_bu_a h_bu_t, hr_buf]
    · rw [hpres_p4 r_h h_h_c h_h_a h_h_t, hr_h]
    · have hlenp1 : p1.length = R + 1 := by simp [p1, hlen]
      dsimp only [p4, p3, p2]
      rw [getD_set_ne_of_ne _ r_top r_cnt _ h_c_t.symm, getD_set_ne_of_ne _ r_a r_cnt _ h_c_a.symm,
        getD_set_eq_of_lt p1 r_cnt _ (by omega)]
    · have hlenp3 : p3.length = R + 1 := by simp [p3, p2, p1, hlen]
      exact getD_set_eq_of_lt p3 r_top _ (by omega)
    · rw [hpres_p4 r_two h_c_2.symm h_a_2.symm h_t_2.symm, hr_two]
    · rw [hpres_p4 r_one h_c_1.symm h_a_1.symm h_t_1.symm, hr_one]
    · intro j hjK
      exact hpres_p4 j (fun h => hK_c (h ▸ hjK)) (fun h => hK_a (h ▸ hjK)) (fun h => hK_t (h ▸ hjK))
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progAdd r_a r_buf r_cnt)
      (.seq (progSub r_cnt r_cnt r_one)
        (.seq (progAdd r_b r_buf r_cnt)
          (.seq (progReadMem r_b r_b)
            (progWriteMem r_a r_b))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, _, _, hc_c, _, _, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hbu_c, hh_c, hc_c, htop_c, h2_c, h1_c, hpres_c, hm_sh, hm_o⟩ => by
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      have hsrc_orig : m_c.getD (buf + n) false = m.getD (buf + n) false := hm_o (buf + n) (by omega)
      let b0 := if m.getD (buf + n) false then 1 else 0
      -- s1: a := buf + (n + 1)
      let s1 := r_c.set r_a (buf + (n + 1))
      have hst1 : evalRAMB R B (progAdd r_a r_buf r_cnt) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_add ha hbuf hcnt hB_c, hbu_c, hc_c]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_a _ (by omega)
      -- s2: cnt := n
      let s2 := s1.set r_cnt n
      have hst2 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_sub hcnt hcnt hone hBs1]
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_a r_cnt _ h_c_a.symm, hc_c,
          getD_set_ne_of_ne _ r_a r_one _ h_a_1, h1_c]; rfl
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_cnt _ (by omega)
      -- s3: b := buf + n
      let s3 := s2.set r_b (buf + n)
      have hst3 : evalRAMB R B (progAdd r_b r_buf r_cnt) (f_c - 3) i s2 m_c = some (f_c - 4, s3, m_c) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_add hb hbuf hcnt hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_cnt r_buf _ h_bu_c.symm, getD_set_ne_of_ne _ r_a r_buf _ h_bu_a.symm, hbu_c,
          getD_set_eq_of_lt s1 r_cnt _ (by omega)]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_b _ (by omega)
      -- s4: b := m_c[buf + n] = b0
      let s4 := s3.set r_b b0
      have hst4 : evalRAMB R B (progReadMem r_b r_b) (f_c - 4) i s3 m_c = some (f_c - 5, s4, m_c) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_readMem hb hb hBs3]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        dsimp only [s4, s3, b0]
        rw [getD_set_eq_of_lt s2 r_b _ (by omega), hsrc_orig]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_b _ (by dsimp only [b0]; split_ifs <;> omega)
      -- s5: m[buf + (n + 1)] := b0
      let m1 := memWrite m_c (buf + (n + 1)) (m.getD (buf + n) false)
      have hst5 : evalRAMB R B (progWriteMem r_a r_b) (f_c - 5) i s4 m_c = some (f_c - 6, s4, m1) := by
        rw [show f_c - 5 = (f_c - 6) + 1 by omega, evalRAMB_writeMem ha hb hBs4]
        have hlens3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
        dsimp only [s4, s3, s2, s1, m1]
        rw [getD_set_ne_of_ne _ r_b r_a _ h_a_b.symm, getD_set_ne_of_ne _ r_b r_a _ h_a_b.symm,
          getD_set_ne_of_ne _ r_cnt r_a _ h_c_a, getD_set_eq_of_lt r_c r_a _ (by omega),
          getD_set_eq_of_lt s3 r_b _ (by omega)]
        congr 4; dsimp only [b0]
        exact (by decide : ∀ b : Bool, decide ((if b = true then 1 else 0) ≠ 0) = b) _
      have hpres4 : ∀ j, j ≠ r_cnt → j ≠ r_a → j ≠ r_b → s4.getD j 0 = r_c.getD j 0 := by
        intro j hjc hja hjb
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_b j _ hjb.symm, getD_set_ne_of_ne _ r_b j _ hjb.symm,
          getD_set_ne_of_ne _ r_cnt j _ hjc.symm, getD_set_ne_of_ne _ r_a j _ hja.symm]
      refine ⟨f_c - 7, s4, m1, ?_, ?_⟩
      · rw [show f_c - 6 = (f_c - 7) + 1 by omega] at hst5
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4 hst5)))
      · refine ⟨by omega, by omega, by simp [s4, s3, s2, s1, hlen_c], hBs4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpres4 r_buf h_bu_c h_bu_a h_bu_b, hbu_c]
        · rw [hpres4 r_h h_h_c h_h_a h_h_b, hh_c]
        · have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
          dsimp only [s4, s3, s2]
          rw [getD_set_ne_of_ne _ r_b r_cnt _ h_c_b.symm, getD_set_ne_of_ne _ r_b r_cnt _ h_c_b.symm,
            getD_set_eq_of_lt s1 r_cnt _ (by omega)]
        · rw [hpres4 r_top h_c_t.symm h_a_t.symm h_b_t.symm, htop_c]
        · rw [hpres4 r_two h_c_2.symm h_a_2.symm h_b_2.symm, h2_c]
        · rw [hpres4 r_one h_c_1.symm h_a_1.symm h_b_1.symm, h1_c]
        · intro j hjK
          rw [hpres4 j (fun h => hK_c (h ▸ hjK)) (fun h => hK_a (h ▸ hjK)) (fun h => hK_b (h ▸ hjK)),
            hpres_c j hjK]
        · intro j hj1 hj2
          dsimp only [m1]; rw [memWrite_getD]
          by_cases hjn : j = n + 1
          · subst hjn; simp
          · rw [if_neg (by omega)]; exact hm_sh j (by omega) hj2
        · intro addr haddr
          dsimp only [m1]; rw [memWrite_getD, if_neg (by omega)]
          exact hm_o addr (by omega))
    (2 * h - 1) f_loop p4 m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hfl_eq, _, hlen_l, hB_l, hbu_l, hh_l, _, htop_l, h2_l, _, hpres_l, hm_sh_l, hm_o_l⟩⟩ := hloop
  rw [Nat.sub_zero] at hfl_eq
  -- Epilogue: 6 steps
  -- e1: m[buf + 0] := top
  let m_e1 := memWrite ml buf top_bool
  have he1 : evalRAMB R B (progWriteMem r_buf r_top) fl i rl ml = some (fl - 1, rl, m_e1) := by
    conv_lhs => rw [show fl = (fl - 1) + 1 by omega]
    rw [evalRAMB_writeMem hbuf htop hB_l, hbu_l, htop_l]
    congr 4
    exact (by decide : ∀ b : Bool, decide ((if b = true then 1 else 0) ≠ 0) = b) _
  -- e2: a := buf + h
  let e2 := rl.set r_a (buf + h)
  have he2 : evalRAMB R B (progAdd r_a r_buf r_h) (fl - 1) i rl m_e1 = some (fl - 2, e2, m_e1) := by
    rw [show fl - 1 = (fl - 2) + 1 by omega, evalRAMB_add ha hbuf hh hB_l, hbu_l, hh_l]
  have hBe2 : RegsBound R B e2 := regsBound_set hB_l r_a _ (by omega)
  -- e3: b := m_e1[buf + h]
  have hm_e1_h : m_e1.getD (buf + h) false = m.getD (buf + (h - 1)) false := by
    dsimp only [m_e1]; rw [memWrite_getD, if_neg (by omega)]
    exact hm_sh_l h (by omega) (by omega)
  let bh := if m.getD (buf + (h - 1)) false then 1 else 0
  let e3 := e2.set r_b bh
  have he3 : evalRAMB R B (progReadMem r_b r_a) (fl - 2) i e2 m_e1 = some (fl - 3, e3, m_e1) := by
    rw [show fl - 2 = (fl - 3) + 1 by omega, evalRAMB_readMem hb ha hBe2]
    dsimp only [e3, e2, bh]
    rw [getD_set_eq_of_lt rl r_a _ (by omega), hm_e1_h]
  have hBe3 : RegsBound R B e3 := regsBound_set hBe2 r_b _ (by dsimp only [bh]; split_ifs <;> omega)
  -- e4: b := bh + top_nat
  let e4 := e3.set r_b (bh + top_nat)
  have he4 : evalRAMB R B (progAdd r_b r_b r_top) (fl - 3) i e3 m_e1 = some (fl - 4, e4, m_e1) := by
    rw [show fl - 3 = (fl - 4) + 1 by omega, evalRAMB_add hb hb htop hBe3]
    have hlene2 : e2.length = R + 1 := by simp [e2, hlen_l]
    dsimp only [e4, e3, e2]
    rw [getD_set_eq_of_lt e2 r_b _ (by omega), getD_set_ne_of_ne _ r_b r_top _ h_b_t,
      getD_set_ne_of_ne _ r_a r_top _ h_a_t, htop_l]
  have hBe4 : RegsBound R B e4 := regsBound_set hBe3 r_b _ (by dsimp only [bh, top_nat]; split_ifs <;> omega)
  -- e5: b := (bh + top_nat) % 2
  let e5 := e4.set r_b ((bh + top_nat) % 2)
  have he5 : evalRAMB R B (progMod r_b r_b r_two) (fl - 4) i e4 m_e1 = some (fl - 5, e5, m_e1) := by
    rw [show fl - 4 = (fl - 5) + 1 by omega, evalRAMB_mod hb hb htwo hBe4]
    have hlene3 : e3.length = R + 1 := by simp [e3, e2, hlen_l]
    dsimp only [e5, e4, e3, e2]
    rw [getD_set_eq_of_lt e3 r_b _ (by omega),
      getD_set_ne_of_ne _ r_b r_two _ h_b_2, getD_set_ne_of_ne _ r_b r_two _ h_b_2,
      getD_set_ne_of_ne _ r_a r_two _ h_a_2, h2_l]
  have hBe5 : RegsBound R B e5 := regsBound_set hBe4 r_b _ (by have := Nat.mod_lt (bh + top_nat) (by decide : 0 < 2); omega)
  -- e6: m_e2 := m_e1[buf + h := xor]
  let m_e2 := memWrite m_e1 (buf + h) (xor (m.getD (buf + (h - 1)) false) top_bool)
  have he6 : evalRAMB R B (progWriteMem r_a r_b) (fl - 5) i e5 m_e1 = some (fl - 6, e5, m_e2) := by
    rw [show fl - 5 = (fl - 6) + 1 by omega, evalRAMB_writeMem ha hb hBe5]
    have hlene4 : e4.length = R + 1 := by simp [e4, e3, e2, hlen_l]
    dsimp only [e5, e4, e3, e2, m_e2]
    rw [getD_set_ne_of_ne _ r_b r_a _ h_a_b.symm, getD_set_ne_of_ne _ r_b r_a _ h_a_b.symm,
      getD_set_ne_of_ne _ r_b r_a _ h_a_b.symm, getD_set_eq_of_lt rl r_a _ (by omega),
      getD_set_eq_of_lt e4 r_b _ (by omega)]
    congr 4; dsimp only [bh, top_nat]
    exact (by decide : ∀ a b : Bool, decide (((if a = true then 1 else 0) + if b = true then 1 else 0) % 2 ≠ 0) = xor a b) _ _
  refine ⟨fl - 6, e5, m_e2, ?_, by omega, by simp [e5, e4, e3, e2, hlen_l], hBe5, ?_, ?_, ?_⟩
  · exact evalRAMB_seq hp1 (evalRAMB_seq hp2 (evalRAMB_seq hp3 (evalRAMB_seq hp4
      (evalRAMB_seq hwl (evalRAMB_seq he1 (evalRAMB_seq he2 (evalRAMB_seq he3
        (evalRAMB_seq he4 (evalRAMB_seq he5 he6)))))))))
  · intro j hjK
    dsimp only [e5, e4, e3, e2]
    rw [getD_set_ne_of_ne _ r_b j _ (fun h => hK_b (h ▸ hjK)),
      getD_set_ne_of_ne _ r_b j _ (fun h => hK_b (h ▸ hjK)),
      getD_set_ne_of_ne _ r_b j _ (fun h => hK_b (h ▸ hjK)),
      getD_set_ne_of_ne _ r_a j _ (fun h => hK_a (h ▸ hjK)), hpres_l j hjK]
  · intro j
    rw [binFieldBit_mul_gen]
    dsimp only [m_e2, m_e1]
    rw [memWrite_getD]
    by_cases hjh : j.val = h
    · rw [if_pos (by omega), dif_neg (by omega), if_pos hjh]
      rw [← htop_eq, ← hm_z ⟨h - 1, by omega⟩]
    · rw [if_neg (by omega), memWrite_getD]
      by_cases hj0 : j.val = 0
      · rw [if_pos (by omega), dif_pos hj0, htop_eq]
      · rw [if_neg (by omega), dif_neg hj0, if_neg hjh]
        rw [hm_sh_l j.val (by omega) j.isLt, ← hm_z ⟨j.val - 1, by omega⟩]
  · intro addr haddr
    dsimp only [m_e2, m_e1]
    rw [memWrite_getD, if_neg (by omega), memWrite_getD, if_neg (by omega)]
    exact hm_o_l addr (by omega)

end BinFieldMulX

section BinFieldMul

/-- Algebraic decomposition of `a * b` in `BinField k` as a sum over the bits of `b`. -/
lemma binField_mul_eq_sum (k : ℕ) (a b : BinField k) :
    a * b = ∑ j : Fin (2 * 3 ^ k),
      if binFieldBit k b j then a * binFieldGen k ^ j.val else 0 := by
  have hb : b = Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k})
      (bitsToPoly k ((bitsToBinFieldEquiv k).symm b)) :=
    ((bitsToBinFieldEquiv k).apply_symm_apply b).symm
  conv_lhs => rw [hb]
  unfold bitsToPoly
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]
  have hgen : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) Polynomial.X = binFieldGen k := rfl
  rw [hgen]
  unfold binFieldBit
  generalize (bitsToBinFieldEquiv k).symm b j = c
  fin_cases c
  · change a * (Ideal.Quotient.mk _ (Polynomial.C (0 : ZMod 2)) * binFieldGen k ^ j.val) = _
    simp [zmod2BoolEquiv]; rfl
  · change a * (Ideal.Quotient.mk _ (Polynomial.C (1 : ZMod 2)) * binFieldGen k ^ j.val) = _
    simp [zmod2BoolEquiv]; rfl

/-- `progBinFieldMul`: computes `a * b` over `BinField k` (`h = 3^k`, width `2*h`) into `dst`,
given `a` at `r_a_base`, `b` at `r_b_base`, and disjoint `2*h`-bit scratch `r_tmp_base`.
Uses 14 distinct registers:
`r_dst, r_a_base, r_b_base, r_tmp_base, r_h, r_idx, r_cnt, r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two`.
Fuel: `O((3^k)^2)` (specifically `≤ 76 * (3^k)^2 + 40 * 3^k + 20`). -/
def progBinFieldMul
    (r_dst r_a_base r_b_base r_tmp_base r_h r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two : ℕ) :
    RAMProg :=
  -- 1. Zero dst: cnt := 2*h; progMemZero r_dst r_cnt r_zero r_one
  .seq (progAdd r_cnt r_h r_h)
    (.seq (progMemZero r_dst r_cnt r_zero r_one)
      -- 2. Copy a -> tmp: cnt := 2*h; progMemCopy r_tmp_base r_a_base r_cnt r_s1 r_s2 r_one
      (.seq (progAdd r_cnt r_h r_h)
        (.seq (progMemCopy r_tmp_base r_a_base r_cnt r_s1 r_s2 r_one)
          -- 3. Loop idx = 0 .. 2*h - 1 (countdown in r_idx from 2*h to 0, bit position = 2*h - r_idx)
          -- Wait: we keep bit position in r_s3? No, even simpler:
          -- Store current bit position `pos` in `r_bit` (starts at 0, increments by 1),
          -- and countdown `r_idx` starts at `2*h` and decrements by 1!
          (.seq (progConst r_bit 0)
            (.seq (progAdd r_idx r_h r_h)
              (.whileNZ r_idx
                (.seq (progAdd r_s1 r_b_base r_bit)
                  (.seq (progReadMem r_s1 r_s1)
                    (.seq
                      (.ite0 r_s1 .skip
                        (.seq (progAdd r_cnt r_h r_h)
                          (progMemXor r_dst r_tmp_base r_cnt r_s1 r_s2 r_two r_one)))
                      (.seq (progBinFieldMulX r_tmp_base r_h r_cnt r_s1 r_s2 r_s3 r_two r_one)
                        (.seq (progAdd r_bit r_bit r_one)
                          (progSub r_idx r_idx r_one))))))))))))

lemma mem_disj_add {a b w j : ℕ} (h : a + w ≤ b ∨ b + w ≤ a) (hj : j < w) :
    a + j < b ∨ b + w ≤ a + j := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

set_option maxHeartbeats 400000 in
/-- Specification of `progBinFieldMul`: computes `a * b` in `BinField k` into `[dst .. dst + 2*3^k - 1]`,
touching only `[dst .. dst + 2*3^k - 1]` and `[tmp .. tmp + 2*3^k - 1]` in memory,
and only `r_idx, r_cnt, r_s1, r_s2, r_s3, r_bit` in registers! -/
theorem progBinFieldMul_spec
    (R B r_dst r_a_base r_b_base r_tmp_base r_h r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two : ℕ)
    (hregs_lt : r_dst < R + 1 ∧ r_a_base < R + 1 ∧ r_b_base < R + 1 ∧ r_tmp_base < R + 1 ∧
      r_h < R + 1 ∧ r_idx < R + 1 ∧ r_cnt < R + 1 ∧ r_s1 < R + 1 ∧ r_s2 < R + 1 ∧
      r_s3 < R + 1 ∧ r_bit < R + 1 ∧ r_zero < R + 1 ∧ r_one < R + 1 ∧ r_two < R + 1)
    (hnd : ([r_dst, r_a_base, r_b_base, r_tmp_base, r_h, r_idx, r_cnt,
      r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_idx ∧ ¬ Keep r_cnt ∧ ¬ Keep r_s1 ∧ ¬ Keep r_s2 ∧ ¬ Keep r_s3 ∧ ¬ Keep r_bit)
    (dst a_base b_base tmp_base k f : ℕ) (a b : BinField k)
    (hdisj_da : dst + 2 * 3 ^ k ≤ a_base ∨ a_base + 2 * 3 ^ k ≤ dst)
    (hdisj_db : dst + 2 * 3 ^ k ≤ b_base ∨ b_base + 2 * 3 ^ k ≤ dst)
    (hdisj_dt : dst + 2 * 3 ^ k ≤ tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ dst)
    (hdisj_ta : tmp_base + 2 * 3 ^ k ≤ a_base ∨ a_base + 2 * 3 ^ k ≤ tmp_base)
    (hdisj_tb : tmp_base + 2 * 3 ^ k ≤ b_base ∨ b_base + 2 * 3 ^ k ≤ tmp_base)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : dst + 2 * 3 ^ k ≤ B ∧ a_base + 2 * 3 ^ k ≤ B ∧
      b_base + 2 * 3 ^ k ≤ B ∧ tmp_base + 2 * 3 ^ k ≤ B)
    (hB2 : 2 ≤ B)
    (hr_in : rs.getD r_dst 0 = dst ∧ rs.getD r_a_base 0 = a_base ∧
      rs.getD r_b_base 0 = b_base ∧ rs.getD r_tmp_base 0 = tmp_base ∧
      rs.getD r_h 0 = 3 ^ k ∧ rs.getD r_zero 0 = 0 ∧ rs.getD r_one 0 = 1 ∧ rs.getD r_two 0 = 2)
    (hm_a : MemBinField m a_base k a) (hm_b : MemBinField m b_base k b)
    (hf : 72 * 3 ^ k * 3 ^ k + 72 * 3 ^ k + 10 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progBinFieldMul r_dst r_a_base r_b_base r_tmp_base r_h
        r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two) f i rs m = some (rem, rs', m') ∧
      f - (72 * 3 ^ k * 3 ^ k + 72 * 3 ^ k + 10) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' dst k (a * b) ∧
      (∀ addr, (addr < dst ∨ dst + 2 * 3 ^ k ≤ addr) →
               (addr < tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  set h := 3 ^ k
  have hh_pos : 0 < h := by positivity
  -- Extract pairwise distinctness from Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h_d_a, h_d_b, h_d_t, h_d_h, h_d_i, h_d_c, h_d_1, h_d_2, h_d_3, h_d_bit, h_d_z, h_d_o, h_d_two⟩,
    ⟨h_a_b, h_a_t, h_a_h, h_a_i, h_a_c, h_a_1, h_a_2, h_a_3, h_a_bit, h_a_z, h_a_o, h_a_two⟩,
    ⟨h_b_t, h_b_h, h_b_i, h_b_c, h_b_1, h_b_2, h_b_3, h_b_bit, h_b_z, h_b_o, h_b_two⟩,
    ⟨h_t_h, h_t_i, h_t_c, h_t_1, h_t_2, h_t_3, h_t_bit, h_t_z, h_t_o, h_t_two⟩,
    ⟨h_h_i, h_h_c, h_h_1, h_h_2, h_h_3, h_h_bit, h_h_z, h_h_o, h_h_two⟩,
    ⟨h_i_c, h_i_1, h_i_2, h_i_3, h_i_bit, h_i_z, h_i_o, h_i_two⟩,
    ⟨h_c_1, h_c_2, h_c_3, h_c_bit, h_c_z, h_c_o, h_c_two⟩,
    ⟨h_1_2, h_1_3, h_1_bit, h_1_z, h_1_o, h_1_two⟩,
    ⟨h_2_3, h_2_bit, h_2_z, h_2_o, h_2_two⟩,
    ⟨h_3_bit, h_3_z, h_3_o, h_3_two⟩,
    ⟨h_bit_z, h_bit_o, h_bit_two⟩,
    ⟨h_z_o, h_z_two⟩, h_o_two, _⟩
  rcases hregs_lt with ⟨hdst, ha_b, hb_b, htmp, hh, hidx, hcnt, hs1, hs2, hs3, hbit, hzero, hone, htwo⟩
  rcases hK_scr with ⟨hK_i, hK_c, hK_1, hK_2, hK_3, hK_bit⟩
  rcases hB_addr with ⟨hB_d, hB_a, hB_b, hB_t⟩
  rcases hr_in with ⟨hr_dst, hr_a, hr_b, hr_t, hr_h, hr_z, hr_o, hr_two⟩
  -- Helper Keep predicate for preserving all non-scratch registers + Keep
  let KeepMain : ℕ → Prop := fun j =>
    j = r_dst ∨ j = r_a_base ∨ j = r_b_base ∨ j = r_tmp_base ∨ j = r_h ∨
    j = r_zero ∨ j = r_one ∨ j = r_two ∨ Keep j
  -- Step 1: cnt := 2*h, then progMemZero r_dst r_cnt r_zero r_one
  let r1 := rs.set r_cnt (2 * h)
  have hst1 : evalRAMB R B (progAdd r_cnt r_h r_h) f i rs m = some (f - 1, r1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]
    rw [evalRAMB_add hcnt hh hh hB, hr_h]; simp [r1, two_mul]
  have hBr1 : RegsBound R B r1 := regsBound_set hB r_cnt _ (by omega)
  have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
  have hpres1 : ∀ j, KeepMain j → r1.getD j 0 = rs.getD j 0 := by
    intro j hj
    have hjc : j ≠ r_cnt := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
      · exact h_d_c
      · exact h_a_c
      · exact h_b_c
      · exact h_t_c
      · exact h_h_c
      · exact h_c_z.symm
      · exact h_c_o.symm
      · exact h_c_two.symm
      · exact fun h => hK_c (h ▸ hK)
    exact getD_set_ne_of_ne rs r_cnt j _ hjc.symm
  obtain ⟨f2, r2, m2, hst2, hf2, hlen2, hB2_r, _, hpres2, hm2_z, hm2_o⟩ :=
    progMemZero_spec R B r_dst r_cnt r_zero r_one hdst hcnt hzero hone
      h_d_c h_d_z h_d_o h_c_z h_c_o KeepMain
      (by simp only [KeepMain, h_d_c.symm, h_a_c.symm, h_b_c.symm, h_t_c.symm, h_h_c.symm, h_c_z, h_c_o, h_c_two, hK_c, or_self, not_false_eq_true])
      dst (2 * h) (f - 1) i r1 m hlen1 hBr1 hB_d
      (by rw [hpres1 r_dst (Or.inl rfl), hr_dst])
      (getD_set_eq_of_lt rs r_cnt _ (by omega))
      (by rw [hpres1 r_zero (by simp [KeepMain]), hr_z])
      (by rw [hpres1 r_one (by simp [KeepMain]), hr_o])
      (by omega)
  -- Step 2: cnt := 2*h, then progMemCopy r_tmp_base r_a_base r_cnt r_s1 r_s2 r_one
  let r3 := r2.set r_cnt (2 * h)
  have hst3 : evalRAMB R B (progAdd r_cnt r_h r_h) f2 i r2 m2 = some (f2 - 1, r3, m2) := by
    conv_lhs => rw [show f2 = (f2 - 1) + 1 by omega]
    rw [evalRAMB_add hcnt hh hh hB2_r,
      hpres2 r_h (by simp [KeepMain]), hpres1 r_h (by simp [KeepMain]), hr_h]; simp [r3, two_mul]
  have hBr3 : RegsBound R B r3 := regsBound_set hB2_r r_cnt _ (by omega)
  have hlen3 : r3.length = R + 1 := by simp [r3, hlen2]
  have hpres3 : ∀ j, KeepMain j → r3.getD j 0 = rs.getD j 0 := by
    intro j hj
    have hjc : j ≠ r_cnt := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
      · exact h_d_c
      · exact h_a_c
      · exact h_b_c
      · exact h_t_c
      · exact h_h_c
      · exact h_c_z.symm
      · exact h_c_o.symm
      · exact h_c_two.symm
      · exact fun h => hK_c (h ▸ hK)
    rw [getD_set_ne_of_ne r2 r_cnt j _ hjc.symm, hpres2 j hj, hpres1 j hj]
  obtain ⟨f4, r4, m4, hst4, hf4, hlen4, hB4_r, _, hpres4, hm4_cp, hm4_o⟩ :=
    progMemCopy_spec R B r_tmp_base r_a_base r_cnt r_s1 r_s2 r_one htmp ha_b hcnt hs1 hs2 hone
      h_t_c h_t_1 h_t_2 h_a_c h_a_1 h_a_2 h_c_1 h_c_2 h_c_o h_1_2 h_1_o h_2_o
      KeepMain
      (by simp only [KeepMain, h_d_c.symm, h_a_c.symm, h_b_c.symm, h_t_c.symm, h_h_c.symm, h_c_z, h_c_o, h_c_two, hK_c, or_self, not_false_eq_true])
      (by simp only [KeepMain, h_d_1.symm, h_a_1.symm, h_b_1.symm, h_t_1.symm, h_h_1.symm, h_1_z, h_1_o, h_1_two, hK_1, or_self, not_false_eq_true])
      (by simp only [KeepMain, h_d_2.symm, h_a_2.symm, h_b_2.symm, h_t_2.symm, h_h_2.symm, h_2_z, h_2_o, h_2_two, hK_2, or_self, not_false_eq_true])
      tmp_base a_base (2 * h) (f2 - 1) hdisj_ta i r3 m2 hlen3 hBr3 (max_le hB_t hB_a) (by omega)
      (by rw [hpres3 r_tmp_base (by simp [KeepMain]), hr_t])
      (by rw [hpres3 r_a_base (by simp [KeepMain]), hr_a])
      (getD_set_eq_of_lt r2 r_cnt _ (by omega))
      (by rw [hpres3 r_one (by simp [KeepMain]), hr_o])
      (by omega)
  -- Step 3: bit := 0, idx := 2*h
  let r5 := r4.set r_bit 0
  have hst5 : evalRAMB R B (progConst r_bit 0) f4 i r4 m4 = some (f4 - 1, r5, m4) := by
    conv_lhs => rw [show f4 = (f4 - 1) + 1 by omega]
    exact evalRAMB_const hbit hB4_r
  have hBr5 : RegsBound R B r5 := regsBound_set hB4_r r_bit 0 (by omega)
  let r6 := r5.set r_idx (2 * h)
  have hst6 : evalRAMB R B (progAdd r_idx r_h r_h) (f4 - 1) i r5 m4 = some (f4 - 2, r6, m4) := by
    conv_lhs => rw [show f4 - 1 = (f4 - 2) + 1 by omega]
    rw [evalRAMB_add hidx hh hh hBr5]
    dsimp only [r6, r5]
    rw [getD_set_ne_of_ne _ r_bit r_h _ h_h_bit.symm, hpres4 r_h (by simp [KeepMain]),
      hpres3 r_h (by simp [KeepMain]), hr_h, two_mul]
  have hBr6 : RegsBound R B r6 := regsBound_set hBr5 r_idx _ (by omega)
  have hlen6 : r6.length = R + 1 := by simp [r6, r5, hlen4]
  have hpres6 : ∀ j, KeepMain j → r6.getD j 0 = rs.getD j 0 := by
    intro j hj
    have hji : j ≠ r_idx := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
      · exact h_d_i
      · exact h_a_i
      · exact h_b_i
      · exact h_t_i
      · exact h_h_i
      · exact h_i_z.symm
      · exact h_i_o.symm
      · exact h_i_two.symm
      · exact fun h => hK_i (h ▸ hK)
    have hjbit : j ≠ r_bit := by
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
      · exact h_d_bit
      · exact h_a_bit
      · exact h_b_bit
      · exact h_t_bit
      · exact h_h_bit
      · exact h_bit_z.symm
      · exact h_bit_o.symm
      · exact h_bit_two.symm
      · exact fun h => hK_bit (h ▸ hK)
    dsimp only [r6, r5]
    rw [getD_set_ne_of_ne _ r_idx j _ hji.symm, getD_set_ne_of_ne _ r_bit j _ hjbit.symm,
      hpres4 j hj, hpres3 j hj]
  -- Initial memory invariants at m4: dst holds 0, tmp holds a, outside dst & tmp equals m
  have hm4_dst : MemBinField m4 dst k 0 := by
    intro j
    rw [hm4_o (dst + j.val) (mem_disj_add hdisj_dt j.isLt), hm2_z j.val j.isLt, binFieldBit_zero]
  have hm4_tmp : MemBinField m4 tmp_base k a := by
    intro j
    rw [hm4_cp j.val j.isLt, hm2_o (a_base + j.val) (mem_disj_add hdisj_da.symm j.isLt), hm_a j]
  have hm4_out : ∀ addr, (addr < dst ∨ dst + 2 * h ≤ addr) →
      (addr < tmp_base ∨ tmp_base + 2 * h ≤ addr) → m4.getD addr false = m.getD addr false := by
    intro addr hd ht; rw [hm4_o addr ht, hm2_o addr hd]
  -- Main loop invariant: after `t = 2*h - rem_n` iterations,
  -- dst holds partial sum `∑_{j < t} (if bit b j then a * X^j else 0)`, tmp holds `a * X^t`!
  let stepFuel := 36 * h + 23
  let partialSum : ℕ → BinField k := fun t =>
    ∑ j : Fin (2 * h), if j.val < t ∧ binFieldBit k b j then a * binFieldGen k ^ j.val else 0
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f4 - 2 - stepFuel * (2 * h - rem_n) ≤ f_c ∧
    rem_n ≤ 2 * h ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_idx 0 = rem_n ∧
    r_c.getD r_bit 0 = 2 * h - rem_n ∧
    (∀ j, KeepMain j → r_c.getD j 0 = rs.getD j 0) ∧
    MemBinField m_c dst k (partialSum (2 * h - rem_n)) ∧
    MemBinField m_c tmp_base k (a * binFieldGen k ^ (2 * h - rem_n)) ∧
    (∀ addr, (addr < dst ∨ dst + 2 * h ≤ addr) →
             (addr < tmp_base ∨ tmp_base + 2 * h ≤ addr) →
             m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv (2 * h) (f4 - 2) r6 m4 := by
    refine ⟨by simp, le_rfl, hlen6, hBr6, ?_, ?_, hpres6, ?_, ?_, hm4_out⟩
    · have hlen5 : r5.length = R + 1 := by simp [r5, hlen4]
      exact getD_set_eq_of_lt r5 r_idx _ (by omega)
    · dsimp only [r6, r5]
      rw [getD_set_ne_of_ne _ r_idx r_bit _ h_i_bit, getD_set_eq_of_lt r4 r_bit 0 (by omega), Nat.sub_self]
    · have hps0 : partialSum 0 = 0 := by simp [partialSum]
      rw [Nat.sub_self, hps0]; exact hm4_dst
    · rw [Nat.sub_self, pow_zero, mul_one]; exact hm4_tmp
  let KeepLoop : ℕ → Prop := fun j => j = r_idx ∨ j = r_bit ∨ KeepMain j
  have hloop := evalRAMB_whileNZ_bounded R B r_idx
    (.seq (progAdd r_s1 r_b_base r_bit)
      (.seq (progReadMem r_s1 r_s1)
        (.seq
          (.ite0 r_s1 .skip
            (.seq (progAdd r_cnt r_h r_h)
              (progMemXor r_dst r_tmp_base r_cnt r_s1 r_s2 r_two r_one)))
          (.seq (progBinFieldMulX r_tmp_base r_h r_cnt r_s1 r_s2 r_s3 r_two r_one)
            (.seq (progAdd r_bit r_bit r_one)
              (progSub r_idx r_idx r_one)))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, hi_c, _, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hidx, hi_c], by
        rw [Nat.sub_zero] at hf_c
        have hstep_le : stepFuel * (2 * h) = 72 * h * h + 46 * h := by dsimp only [stepFuel]; ring
        omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hi_c, hbit_c, hpres_c, hm_d, hm_t, hm_out⟩ => by
      have hne : r_c.getD (r_idx % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hidx, hi_c]; omega
      have hfc_ge : stepFuel + 1 ≤ f_c := by
        have hmul : stepFuel * (2 * h - (n + 1)) + stepFuel ≤ stepFuel * (2 * h) := by
          have : (2 * h - (n + 1)) + 1 ≤ 2 * h := by omega
          calc stepFuel * (2 * h - (n + 1)) + stepFuel
              = stepFuel * ((2 * h - (n + 1)) + 1) := by ring
            _ ≤ stepFuel * (2 * h) := Nat.mul_le_mul_left stepFuel this
        have hstep_le : stepFuel * (2 * h) = 72 * h * h + 46 * h := by dsimp only [stepFuel]; ring
        omega
      refine ⟨hne, by omega, ?_⟩
      set t := 2 * h - (n + 1)
      have ht_lt : t < 2 * h := by omega
      have ht_succ : 2 * h - n = t + 1 := by omega
      let b_bit := binFieldBit k b ⟨t, ht_lt⟩
      have hm_b_t : m_c.getD (b_base + t) false = b_bit := by
        rw [hm_out (b_base + t) (mem_disj_add hdisj_db.symm ht_lt) (mem_disj_add hdisj_tb.symm ht_lt),
          hm_b ⟨t, ht_lt⟩]
      -- Step A: s1 := b_base + t
      let s1 := r_c.set r_s1 (b_base + t)
      have hstA : evalRAMB R B (progAdd r_s1 r_b_base r_bit) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_add hs1 hb_b hbit hB_c,
          hpres_c r_b_base (by simp [KeepMain]), hr_b, hbit_c]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_s1 _ (by omega)
      -- Step B: s1 := m_c[b_base + t]
      let b_nat := if b_bit then 1 else 0
      let s2 := s1.set r_s1 b_nat
      have hstB : evalRAMB R B (progReadMem r_s1 r_s1) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_readMem hs1 hs1 hBs1]
        dsimp only [s2, s1, b_nat]
        rw [getD_set_eq_of_lt r_c r_s1 _ (by omega), hm_b_t]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_s1 _ (by dsimp only [b_nat]; split_ifs <;> omega)
      have hlen_s2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
      have hpres_s2 : ∀ j, KeepLoop j → s2.getD j 0 = r_c.getD j 0 := by
        intro j hj
        have hj1 : j ≠ r_s1 := by
          rcases hj with rfl | rfl | hjM
          · exact h_i_1
          · exact h_1_bit.symm
          · rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
            · exact h_d_1
            · exact h_a_1
            · exact h_b_1
            · exact h_t_1
            · exact h_h_1
            · exact h_1_z.symm
            · exact h_1_o.symm
            · exact h_1_two.symm
            · exact fun h => hK_1 (h ▸ hK)
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_s1 j _ hj1.symm, getD_set_ne_of_ne _ r_s1 j _ hj1.symm]
      -- Step C: ite0 r_s1 skip (cnt := 2*h; progMemXor dst tmp ...)
      have hps_step : partialSum (t + 1) =
          if b_bit then partialSum t + a * binFieldGen k ^ t else partialSum t := by
        dsimp only [partialSum]
        split_ifs with hbb
        · have hsingle : a * binFieldGen k ^ t =
              ∑ j : Fin (2 * h), if j.val = t then a * binFieldGen k ^ j.val else 0 := by
            rw [Finset.sum_eq_single ⟨t, ht_lt⟩]
            · simp
            · intro j _ hjne; rw [if_neg (fun heq => hjne (Fin.ext heq))]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          conv_rhs => rw [hsingle]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjt : j.val = t
          · have hjeq : j = ⟨t, ht_lt⟩ := Fin.ext hjt
            subst hjeq
            have hlt' : t < t + 1 := Nat.lt_succ_self _
            have hbj : binFieldBit k b ⟨t, ht_lt⟩ = true := hbb
            simp [hlt', hbj]
          · have hiff : j.val < t + 1 ↔ j.val < t := by omega
            simp [hjt, hiff]
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjt : j.val = t
          · have hbj : binFieldBit k b j = false := by
              have : j = ⟨t, ht_lt⟩ := Fin.ext hjt
              rw [this]; exact Bool.eq_false_iff.mpr hbb
            simp [hbj]
          · have hiff : j.val < t + 1 ↔ j.val < t := by omega
            simp [hiff]
      have hstepC : ∃ f_c1 r_c1 m_c1,
          evalRAMB R B (.ite0 r_s1 .skip
            (.seq (progAdd r_cnt r_h r_h)
              (progMemXor r_dst r_tmp_base r_cnt r_s1 r_s2 r_two r_one))) (f_c - 3) i s2 m_c =
            some (f_c1, r_c1, m_c1) ∧
          f_c - 3 - (22 * h + 5) ≤ f_c1 ∧
          r_c1.length = R + 1 ∧
          RegsBound R B r_c1 ∧
          (∀ j, KeepLoop j → r_c1.getD j 0 = r_c.getD j 0) ∧
          MemBinField m_c1 dst k (partialSum (t + 1)) ∧
          MemBinField m_c1 tmp_base k (a * binFieldGen k ^ t) ∧
          (∀ addr, (addr < dst ∨ dst + 2 * h ≤ addr) →
                   (addr < tmp_base ∨ tmp_base + 2 * h ≤ addr) →
                   m_c1.getD addr false = m.getD addr false) := by
        have hlen_s1 : s1.length = R + 1 := by simp [s1, hlen_c]
        have hs2_val : s2.getD r_s1 0 = b_nat := getD_set_eq_of_lt s1 r_s1 _ (by omega)
        cases hb_case : b_bit with
        | false =>
          have hs2_0 : s2.getD r_s1 0 = 0 := by rw [hs2_val]; simp [b_nat, hb_case]
          refine ⟨f_c - 4, s2, m_c, ?_, by omega, hlen_s2, hBs2, hpres_s2, ?_, hm_t, hm_out⟩
          · conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
            rw [evalRAMB_ite0_zero (by rw [Nat.mod_eq_of_lt hs1]; exact hs2_0)]; rfl
          · rw [hps_step, hb_case]; simp [hm_d]
        | true =>
          have hs2_1 : s2.getD r_s1 0 ≠ 0 := by rw [hs2_val]; simp [b_nat, hb_case]
          let s3 := s2.set r_cnt (2 * h)
          have hstC1 : evalRAMB R B (progAdd r_cnt r_h r_h) (f_c - 4) i s2 m_c = some (f_c - 5, s3, m_c) := by
            conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
            rw [evalRAMB_add hcnt hh hh hBs2,
              hpres_s2 r_h (Or.inr (Or.inr (by simp [KeepMain]))),
              hpres_c r_h (by simp [KeepMain]), hr_h]; simp [s3, two_mul]
          have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_cnt _ (by omega)
          have hlen_s3 : s3.length = R + 1 := by simp [s3, hlen_s2]
          have hpres_s3 : ∀ j, KeepLoop j → s3.getD j 0 = r_c.getD j 0 := by
            intro j hj
            have hjc : j ≠ r_cnt := by
              rcases hj with rfl | rfl | hjM
              · exact h_i_c
              · exact h_c_bit.symm
              · rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
                · exact h_d_c
                · exact h_a_c
                · exact h_b_c
                · exact h_t_c
                · exact h_h_c
                · exact h_c_z.symm
                · exact h_c_o.symm
                · exact h_c_two.symm
                · exact fun h => hK_c (h ▸ hK)
            rw [getD_set_ne_of_ne s2 r_cnt j _ hjc.symm, hpres_s2 j hj]
          obtain ⟨fx, rx, mx, hstX, hfx, hlenx, hBx, _, hpresx, hmx_xor, hmx_o⟩ :=
            progMemXor_spec R B r_dst r_tmp_base r_cnt r_s1 r_s2 r_two r_one
              hdst htmp hcnt hs1 hs2 htwo hone
              h_d_c h_d_1 h_d_2 h_t_c h_t_1 h_t_2 h_c_1 h_c_2 h_c_two h_c_o h_1_2 h_1_two h_1_o h_2_two h_2_o
              KeepLoop
              (by simp only [KeepLoop, KeepMain, h_i_c.symm, h_c_bit, h_d_c.symm, h_a_c.symm, h_b_c.symm, h_t_c.symm, h_h_c.symm, h_c_z, h_c_o, h_c_two, hK_c, or_self, not_false_eq_true])
              (by simp only [KeepLoop, KeepMain, h_i_1.symm, h_1_bit, h_d_1.symm, h_a_1.symm, h_b_1.symm, h_t_1.symm, h_h_1.symm, h_1_z, h_1_o, h_1_two, hK_1, or_self, not_false_eq_true])
              (by simp only [KeepLoop, KeepMain, h_i_2.symm, h_2_bit, h_d_2.symm, h_a_2.symm, h_b_2.symm, h_t_2.symm, h_h_2.symm, h_2_z, h_2_o, h_2_two, hK_2, or_self, not_false_eq_true])
              dst tmp_base (2 * h) (f_c - 5) hdisj_dt i s3 m_c hlen_s3 hBs3 (max_le hB_d hB_t) hB2
              (by rw [hpres_s3 r_dst (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_dst (by simp [KeepMain]), hr_dst])
              (by rw [hpres_s3 r_tmp_base (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_tmp_base (by simp [KeepMain]), hr_t])
              (getD_set_eq_of_lt s2 r_cnt _ (by omega))
              (by rw [hpres_s3 r_two (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_two (by simp [KeepMain]), hr_two])
              (by rw [hpres_s3 r_one (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_one (by simp [KeepMain]), hr_o])
              (by omega)
          refine ⟨fx - 1, rx, mx, ?_, by omega, hlenx, hBx, fun j hj => by rw [hpresx j hj, hpres_s3 j hj], ?_, ?_, ?_⟩
          · conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
            rw [evalRAMB_ite0_nz (by rw [Nat.mod_eq_of_lt hs1]; exact hs2_1)]
            rw [show fx = (fx - 1) + 1 by omega] at hstX
            exact evalRAMB_seq hstC1 hstX
          · rw [hps_step, hb_case, if_pos rfl]
            intro j
            rw [hmx_xor j.val j.isLt, hm_d j, hm_t j, ← binFieldBit_add]
          · intro j
            rw [hmx_o (tmp_base + j.val) (mem_disj_add hdisj_dt.symm j.isLt), hm_t j]
          · intro addr hd ht
            rw [hmx_o addr hd, hm_out addr hd ht]
      obtain ⟨f_c1, r_c1, m_c1, hstC, hf_c1, hlen_c1, hB_c1, hpres_c1, hm_d1, hm_t1, hm_out1⟩ := hstepC
      -- Step D: progBinFieldMulX on tmp_base
      obtain ⟨f_c2, r_c2, m_c2, hstD, hf_c2, hlen_c2, hB_c2, hpres_c2, hm_t2, hm_c2_o⟩ :=
        progBinFieldMulX_spec R B r_tmp_base r_h r_cnt r_s1 r_s2 r_s3 r_two r_one
          htmp hh hcnt hs1 hs2 hs3 htwo hone
          h_t_c h_t_1 h_t_2 h_t_3 h_h_c h_h_1 h_h_2 h_h_3
          h_c_1 h_c_2 h_c_3 h_c_two h_c_o h_1_2 h_1_3 h_1_two h_1_o h_2_3 h_2_two h_2_o h_3_two h_3_o
          KeepLoop
          (by simp only [KeepLoop, KeepMain, h_i_c.symm, h_c_bit, h_d_c.symm, h_a_c.symm, h_b_c.symm, h_t_c.symm, h_h_c.symm, h_c_z, h_c_o, h_c_two, hK_c, or_self, not_false_eq_true])
          (by simp only [KeepLoop, KeepMain, h_i_1.symm, h_1_bit, h_d_1.symm, h_a_1.symm, h_b_1.symm, h_t_1.symm, h_h_1.symm, h_1_z, h_1_o, h_1_two, hK_1, or_self, not_false_eq_true])
          (by simp only [KeepLoop, KeepMain, h_i_2.symm, h_2_bit, h_d_2.symm, h_a_2.symm, h_b_2.symm, h_t_2.symm, h_h_2.symm, h_2_z, h_2_o, h_2_two, hK_2, or_self, not_false_eq_true])
          (by simp only [KeepLoop, KeepMain, h_i_3.symm, h_3_bit, h_d_3.symm, h_a_3.symm, h_b_3.symm, h_t_3.symm, h_h_3.symm, h_3_z, h_3_o, h_3_two, hK_3, or_self, not_false_eq_true])
          tmp_base k f_c1 (a * binFieldGen k ^ t) i r_c1 m_c1 hlen_c1 hB_c1 hB_t hB2
          (by rw [hpres_c1 r_tmp_base (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_tmp_base (by simp [KeepMain]), hr_t])
          (by rw [hpres_c1 r_h (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_h (by simp [KeepMain]), hr_h])
          (by rw [hpres_c1 r_two (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_two (by simp [KeepMain]), hr_two])
          (by rw [hpres_c1 r_one (Or.inr (Or.inr (by simp [KeepMain]))), hpres_c r_one (by simp [KeepMain]), hr_o])
          hm_t1 (by omega)
      -- Step E: bit := bit + 1, idx := idx - 1
      let r_e1 := r_c2.set r_bit (t + 1)
      have hstE1 : evalRAMB R B (progAdd r_bit r_bit r_one) f_c2 i r_c2 m_c2 = some (f_c2 - 1, r_e1, m_c2) := by
        conv_lhs => rw [show f_c2 = (f_c2 - 1) + 1 by omega]
        rw [evalRAMB_add hbit hbit hone hB_c2,
          hpres_c2 r_bit (Or.inr (Or.inl rfl)), hpres_c1 r_bit (Or.inr (Or.inl rfl)), hbit_c,
          hpres_c2 r_one (Or.inr (Or.inr (by simp [KeepMain]))),
          hpres_c1 r_one (Or.inr (Or.inr (by simp [KeepMain]))),
          hpres_c r_one (by simp [KeepMain]), hr_o]
      have hBe1 : RegsBound R B r_e1 := regsBound_set hB_c2 r_bit _ (by omega)
      let r_e2 := r_e1.set r_idx n
      have hstE2 : evalRAMB R B (progSub r_idx r_idx r_one) (f_c2 - 1) i r_e1 m_c2 = some (f_c2 - 2, r_e2, m_c2) := by
        conv_lhs => rw [show f_c2 - 1 = (f_c2 - 2) + 1 by omega]
        rw [evalRAMB_sub hidx hidx hone hBe1]
        dsimp only [r_e2, r_e1]
        rw [getD_set_ne_of_ne _ r_bit r_idx _ h_i_bit.symm,
          hpres_c2 r_idx (Or.inl rfl), hpres_c1 r_idx (Or.inl rfl), hi_c,
          getD_set_ne_of_ne _ r_bit r_one _ h_bit_o,
          hpres_c2 r_one (Or.inr (Or.inr (by simp [KeepMain]))),
          hpres_c1 r_one (Or.inr (Or.inr (by simp [KeepMain]))),
          hpres_c r_one (by simp [KeepMain]), hr_o]; rfl
      have hBe2 : RegsBound R B r_e2 := regsBound_set hBe1 r_idx _ (by omega)
      refine ⟨f_c2 - 3, r_e2, m_c2, ?_, ?_⟩
      · rw [show f_c2 - 2 = (f_c2 - 3) + 1 by omega] at hstE2
        exact evalRAMB_seq hstA (evalRAMB_seq hstB (evalRAMB_seq hstC
          (evalRAMB_seq hstD (evalRAMB_seq hstE1 hstE2))))
      · have hlen_e1 : r_e1.length = R + 1 := by simp [r_e1, hlen_c2]
        refine ⟨?_, by omega, by simp [r_e2, hlen_e1], hBe2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h1 : f4 - 2 - stepFuel * (2 * h - n) = f4 - 2 - stepFuel * (2 * h - (n + 1)) - stepFuel := by
            rw [show stepFuel * (2 * h - n) = stepFuel * (2 * h - (n + 1)) + stepFuel by rw [ht_succ]; ring]
            exact Nat.sub_add_eq _ _ _
          rw [h1]
          have h2 : f_c - stepFuel ≤ f_c2 - 3 := by
            change f_c1 - (14 * h + 12) ≤ f_c2 at hf_c2
            dsimp only [stepFuel]
            omega
          exact le_trans (Nat.sub_le_sub_right hf_c stepFuel) h2
        · exact getD_set_eq_of_lt r_e1 r_idx _ (by omega)
        · dsimp only [r_e2, r_e1]
          rw [getD_set_ne_of_ne _ r_idx r_bit _ h_i_bit, getD_set_eq_of_lt r_c2 r_bit _ (by omega), ht_succ]
        · intro j hjM
          have hji : j ≠ r_idx := by
            rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
            · exact h_d_i
            · exact h_a_i
            · exact h_b_i
            · exact h_t_i
            · exact h_h_i
            · exact h_i_z.symm
            · exact h_i_o.symm
            · exact h_i_two.symm
            · exact fun h => hK_i (h ▸ hK)
          have hjbit : j ≠ r_bit := by
            rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hK
            · exact h_d_bit
            · exact h_a_bit
            · exact h_b_bit
            · exact h_t_bit
            · exact h_h_bit
            · exact h_bit_z.symm
            · exact h_bit_o.symm
            · exact h_bit_two.symm
            · exact fun h => hK_bit (h ▸ hK)
          dsimp only [r_e2, r_e1]
          rw [getD_set_ne_of_ne _ r_idx j _ hji.symm, getD_set_ne_of_ne _ r_bit j _ hjbit.symm,
            hpres_c2 j (Or.inr (Or.inr hjM)), hpres_c1 j (Or.inr (Or.inr hjM)), hpres_c j hjM]
        · rw [ht_succ]
          intro j
          rw [hm_c2_o (dst + j.val) (mem_disj_add hdisj_dt j.isLt), hm_d1 j]
        · rw [ht_succ, pow_succ, ← mul_assoc]; exact hm_t2
        · intro addr hd ht
          rw [hm_c2_o addr ht, hm_out1 addr hd ht])
    (2 * h) (f4 - 2) r6 m4 hInv0
  obtain ⟨f_end, r_end, m_end, hwl, ⟨hf_end, _, hlen_end, hB_end, _, _, hpres_end, hm_d_end, _, hm_out_end⟩⟩ := hloop
  rw [Nat.sub_zero] at hf_end hm_d_end
  have hps_full : partialSum (2 * h) = a * b := by
    rw [binField_mul_eq_sum]
    dsimp only [partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [hps_full] at hm_d_end
  have hstep_le : stepFuel * (2 * h) = 72 * h * h + 46 * h := by dsimp only [stepFuel]; ring
  refine ⟨f_end, r_end, m_end, ?_, by omega, hlen_end, hB_end,
    fun j hjK => hpres_end j (by simp [KeepMain, hjK]), hm_d_end, hm_out_end⟩
  exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3
    (evalRAMB_seq hst4 (evalRAMB_seq hst5 (evalRAMB_seq hst6 hwl)))))

end BinFieldMul

end Erdos78CZ16

end

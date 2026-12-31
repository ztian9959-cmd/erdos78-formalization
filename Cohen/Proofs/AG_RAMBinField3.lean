module

public import AG_RAMBinField2

@[expose] public section


/-!
# AG_RAMBinField3: `BinField k` Horner Polynomial Evaluation & Binary Inner Product

Builds on `AG_RAMBinField2` (`progMemCopy`, `progBinFieldMul`) to provide the two universal
algebraic subroutines used across the entire Cohen construction:
1. `progMemDot`: computes `binDotBool` (mod-2 inner product of two `len`-bit slices) in `O(len)` fuel.
   Used by `rshCode` in `trevisanExt` (`W, V, Q, G`).
2. `progHornerEval`: computes `fieldPolyEval c x = ∑ j : Fin (deg + 1), c j * x ^ j.val`
   over `BinField k` in `O((deg + 1) * (3^k)^2)` fuel.
   Reused by ALL FOUR algebraic extractors: `trevisanDesignBinField`, `rshCode`, `pointAdvice`,
   `towerBlockExt`, and `pvEval`!
-/

open scoped BigOperators
open Polynomial Finset

namespace Erdos78CZ16

section MemDot

/-- `progMemDot r_res r_a_base r_b_base r_cnt r_s1 r_s2 r_two r_one`:
computes the mod-2 inner product of `m[a_base .. a_base + len - 1]` and
`m[b_base .. b_base + len - 1]` into `r_res` (`0` or `1`), in `O(len)` fuel! -/
def progMemDot (r_res r_a_base r_b_base r_cnt r_s1 r_s2 r_two r_one : ℕ) : RAMProg :=
  .seq (progConst r_res 0)
    (.whileNZ r_cnt
      (.seq (progSub r_cnt r_cnt r_one)
        (.seq (progAdd r_s1 r_a_base r_cnt)
          (.seq (progReadMem r_s1 r_s1)
            (.seq (progAdd r_s2 r_b_base r_cnt)
              (.seq (progReadMem r_s2 r_s2)
                (.seq (progMul r_s1 r_s1 r_s2)
                  (.seq (progAdd r_res r_res r_s1)
                    (progMod r_res r_res r_two)))))))))

/-- Helper: parity of a `ZMod 2` inner product matches iterative `(acc + b1*b2) % 2`. -/
lemma binDotBool_eq_nat (len : ℕ) (v u : Fin len → ZMod 2) :
    (if binDotBool v u then 1 else 0) =
      (∑ j : Fin len, (if zmod2BoolEquiv (v j) then 1 else 0) *
                      (if zmod2BoolEquiv (u j) then 1 else 0)) % 2 := by
  unfold binDotBool
  have hcast : (∑ j : Fin len, v j * u j) =
      ((∑ j : Fin len, (if zmod2BoolEquiv (v j) then 1 else 0) *
                       (if zmod2BoolEquiv (u j) then 1 else 0) : ℕ) : ZMod 2) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize v j = a; generalize u j = b
    fin_cases a <;> fin_cases b <;> decide
  rw [hcast]
  generalize (∑ j : Fin len, (if zmod2BoolEquiv (v j) then 1 else 0) *
                              (if zmod2BoolEquiv (u j) then 1 else 0)) = S
  rw [← ZMod.natCast_mod S 2]
  have hlt : S % 2 < 2 := Nat.mod_lt S (by decide)
  interval_cases (S % 2) <;> decide

theorem progMemDot_spec (R B r_res r_a_base r_b_base r_cnt r_s1 r_s2 r_two r_one : ℕ)
    (hregs_lt : r_res < R + 1 ∧ r_a_base < R + 1 ∧ r_b_base < R + 1 ∧ r_cnt < R + 1 ∧
      r_s1 < R + 1 ∧ r_s2 < R + 1 ∧ r_two < R + 1 ∧ r_one < R + 1)
    (hnd : ([r_res, r_a_base, r_b_base, r_cnt, r_s1, r_s2, r_two, r_one] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_res ∧ ¬ Keep r_cnt ∧ ¬ Keep r_s1 ∧ ¬ Keep r_s2)
    (a_base b_base len f : ℕ)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : max (a_base + len) (b_base + len) ≤ B) (hB2 : 2 ≤ B)
    (hr_in : rs.getD r_a_base 0 = a_base ∧ rs.getD r_b_base 0 = b_base ∧
      rs.getD r_cnt 0 = len ∧ rs.getD r_two 0 = 2 ∧ rs.getD r_one 0 = 1)
    (hf : 10 * len + 2 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progMemDot r_res r_a_base r_b_base r_cnt r_s1 r_s2 r_two r_one) f i rs m =
        some (rem, rs', m) ∧
      f - (10 * len + 2) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_res 0 =
        (∑ j : Fin len,
          (if m.getD (a_base + j.val) false then 1 else 0) *
          (if m.getD (b_base + j.val) false then 1 else 0)) % 2 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h_r_a, h_r_b, h_r_c, h_r_1, h_r_2, h_r_two, h_r_o⟩,
    ⟨h_a_b, h_a_c, h_a_1, h_a_2, h_a_two, h_a_o⟩,
    ⟨h_b_c, h_b_1, h_b_2, h_b_two, h_b_o⟩,
    ⟨h_c_1, h_c_2, h_c_two, h_c_o⟩,
    ⟨h_1_2, h_1_two, h_1_o⟩,
    ⟨h_2_two, h_2_o⟩, h_two_o, _⟩
  rcases hregs_lt with ⟨hres, ha_b, hb_b, hcnt, hs1, hs2, htwo, hone⟩
  rcases hK_scr with ⟨hK_r, hK_c, hK_1, hK_2⟩
  rcases hr_in with ⟨hr_a, hr_b, hr_c, hr_two, hr_o⟩
  let r0 := rs.set r_res 0
  have hst0 : evalRAMB R B (progConst r_res 0) f i rs m = some (f - 1, r0, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]
    exact evalRAMB_const hres hB
  have hBr0 : RegsBound R B r0 := regsBound_set hB r_res 0 (by omega)
  let term : ℕ → ℕ := fun j =>
    (if m.getD (a_base + j) false then 1 else 0) * (if m.getD (b_base + j) false then 1 else 0)
  let partDot : ℕ → ℕ := fun rem_n =>
    (∑ j ∈ Finset.Ico rem_n len, term j) % 2
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    m_c = m ∧
    f_c = (f - 1) - 10 * (len - rem_n) ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_a_base 0 = a_base ∧
    r_c.getD r_b_base 0 = b_base ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_res 0 = partDot rem_n ∧
    r_c.getD r_two 0 = 2 ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv len (f - 1) r0 m := by
    refine ⟨rfl, by simp, le_rfl, by simp [r0, hlen], hBr0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne_of_ne rs r_res r_a_base _ h_r_a, hr_a]
    · rw [getD_set_ne_of_ne rs r_res r_b_base _ h_r_b, hr_b]
    · rw [getD_set_ne_of_ne rs r_res r_cnt _ h_r_c, hr_c]
    · rw [getD_set_eq_of_lt rs r_res 0 (by omega)]; simp [partDot]
    · rw [getD_set_ne_of_ne rs r_res r_two _ h_r_two, hr_two]
    · rw [getD_set_ne_of_ne rs r_res r_one _ h_r_o, hr_o]
    · intro j hjK; exact getD_set_ne_of_ne rs r_res j _ (fun h => hK_r (h ▸ hjK))
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_s1 r_a_base r_cnt)
        (.seq (progReadMem r_s1 r_s1)
          (.seq (progAdd r_s2 r_b_base r_cnt)
            (.seq (progReadMem r_s2 r_s2)
              (.seq (progMul r_s1 r_s1 r_s2)
                (.seq (progAdd r_res r_res r_s1)
                  (progMod r_res r_res r_two)))))))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, hc_c, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, ha_c, hb_c, hc_c, hres_c, h2_c, h1_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let ba := if m.getD (a_base + n) false then 1 else 0
      let bb := if m.getD (b_base + n) false then 1 else 0
      -- s1: cnt := n
      let s1 := r_c.set r_cnt n
      have hst1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_sub hcnt hcnt hone hB_c, hc_c, h1_c]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_cnt n (by have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      -- s2: r_s1 := a_base + n
      let s2 := s1.set r_s1 (a_base + n)
      have hst2 : evalRAMB R B (progAdd r_s1 r_a_base r_cnt) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add hs1 ha_b hcnt hBs1]
        dsimp only [s2, s1]
        rw [getD_set_ne_of_ne _ r_cnt r_a_base _ h_a_c.symm, ha_c, getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_s1 _ (by have := le_max_left (a_base + len) (b_base + len); omega)
      -- s3: r_s1 := ba
      let s3 := s2.set r_s1 ba
      have hst3 : evalRAMB R B (progReadMem r_s1 r_s1) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_readMem hs1 hs1 hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, ba]; rw [getD_set_eq_of_lt s1 r_s1 _ (by omega)]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_s1 _ (by dsimp only [ba]; split_ifs <;> omega)
      -- s4: r_s2 := b_base + n
      let s4 := s3.set r_s2 (b_base + n)
      have hst4 : evalRAMB R B (progAdd r_s2 r_b_base r_cnt) (f_c - 4) i s3 m = some (f_c - 5, s4, m) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_add hs2 hb_b hcnt hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_s1 r_b_base _ h_b_1.symm, getD_set_ne_of_ne _ r_s1 r_b_base _ h_b_1.symm,
          getD_set_ne_of_ne _ r_cnt r_b_base _ h_b_c.symm, hb_c,
          getD_set_ne_of_ne _ r_s1 r_cnt _ h_c_1.symm, getD_set_ne_of_ne _ r_s1 r_cnt _ h_c_1.symm,
          getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_s2 _ (by have := le_max_right (a_base + len) (b_base + len); omega)
      -- s5: r_s2 := bb
      let s5 := s4.set r_s2 bb
      have hst5 : evalRAMB R B (progReadMem r_s2 r_s2) (f_c - 5) i s4 m = some (f_c - 6, s5, m) := by
        rw [show f_c - 5 = (f_c - 6) + 1 by omega, evalRAMB_readMem hs2 hs2 hBs4]
        have hlens3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
        dsimp only [s5, s4, bb]; rw [getD_set_eq_of_lt s3 r_s2 _ (by omega)]
      have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_s2 _ (by dsimp only [bb]; split_ifs <;> omega)
      -- s6: r_s1 := ba * bb
      let s6 := s5.set r_s1 (ba * bb)
      have hst6 : evalRAMB R B (progMul r_s1 r_s1 r_s2) (f_c - 6) i s5 m = some (f_c - 7, s6, m) := by
        rw [show f_c - 6 = (f_c - 7) + 1 by omega, evalRAMB_mul hs1 hs1 hs2 hBs5]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        have hlens4 : s4.length = R + 1 := by simp [s4, s3, hlens2]
        dsimp only [s6, s5, s4, s3]
        rw [getD_set_ne_of_ne _ r_s2 r_s1 _ h_1_2.symm, getD_set_ne_of_ne _ r_s2 r_s1 _ h_1_2.symm,
          getD_set_eq_of_lt s2 r_s1 _ (by omega), getD_set_eq_of_lt s4 r_s2 _ (by omega)]
      have hBs6 : RegsBound R B s6 := regsBound_set hBs5 r_s1 _ (by dsimp only [ba, bb]; split_ifs <;> omega)
      -- s7: r_res := partDot (n + 1) + ba * bb
      let s7 := s6.set r_res (partDot (n + 1) + ba * bb)
      have hst7 : evalRAMB R B (progAdd r_res r_res r_s1) (f_c - 7) i s6 m = some (f_c - 8, s7, m) := by
        rw [show f_c - 7 = (f_c - 8) + 1 by omega, evalRAMB_add hres hres hs1 hBs6]
        have hlens5 : s5.length = R + 1 := by simp [s5, s4, s3, s2, s1, hlen_c]
        dsimp only [s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_s1 r_res _ h_r_1.symm, getD_set_ne_of_ne _ r_s2 r_res _ h_r_2.symm,
          getD_set_ne_of_ne _ r_s2 r_res _ h_r_2.symm, getD_set_ne_of_ne _ r_s1 r_res _ h_r_1.symm,
          getD_set_ne_of_ne _ r_s1 r_res _ h_r_1.symm, getD_set_ne_of_ne _ r_cnt r_res _ h_r_c.symm,
          hres_c, getD_set_eq_of_lt s5 r_s1 _ (by omega)]
      have hBs7 : RegsBound R B s7 := regsBound_set hBs6 r_res _ (by
        have hpd : partDot (n + 1) < 2 := Nat.mod_lt _ (by decide)
        dsimp only [ba, bb]; split_ifs <;> omega)
      -- s8: r_res := (partDot (n + 1) + ba * bb) % 2 = partDot n
      have hpd_step : (partDot (n + 1) + ba * bb) % 2 = partDot n := by
        dsimp only [partDot]
        rw [Nat.mod_add_mod, add_comm]
        have hico : Finset.Ico n len = insert n (Finset.Ico (n + 1) len) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp)]
      let s8 := s7.set r_res (partDot n)
      have hst8 : evalRAMB R B (progMod r_res r_res r_two) (f_c - 8) i s7 m = some (f_c - 9, s8, m) := by
        rw [show f_c - 8 = (f_c - 9) + 1 by omega, evalRAMB_mod hres hres htwo hBs7]
        have hlens6 : s6.length = R + 1 := by simp [s6, s5, s4, s3, s2, s1, hlen_c]
        dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_eq_of_lt s6 r_res _ (by omega),
          getD_set_ne_of_ne _ r_res r_two _ h_r_two, getD_set_ne_of_ne _ r_s1 r_two _ h_1_two,
          getD_set_ne_of_ne _ r_s2 r_two _ h_2_two, getD_set_ne_of_ne _ r_s2 r_two _ h_2_two,
          getD_set_ne_of_ne _ r_s1 r_two _ h_1_two, getD_set_ne_of_ne _ r_s1 r_two _ h_1_two,
          getD_set_ne_of_ne _ r_cnt r_two _ h_c_two, h2_c, hpd_step]
      have hBs8 : RegsBound R B s8 := regsBound_set hBs7 r_res _ (by
        have := Nat.mod_lt (∑ j ∈ Finset.Ico n len, term j) (by decide : 0 < 2); omega)
      have hpres8 : ∀ j, j ≠ r_res → j ≠ r_cnt → j ≠ r_s1 → j ≠ r_s2 → s8.getD j 0 = r_c.getD j 0 := by
        intro j hjr hjc hj1 hj2
        dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_res j _ hjr.symm, getD_set_ne_of_ne _ r_res j _ hjr.symm,
          getD_set_ne_of_ne _ r_s1 j _ hj1.symm, getD_set_ne_of_ne _ r_s2 j _ hj2.symm,
          getD_set_ne_of_ne _ r_s2 j _ hj2.symm, getD_set_ne_of_ne _ r_s1 j _ hj1.symm,
          getD_set_ne_of_ne _ r_s1 j _ hj1.symm, getD_set_ne_of_ne _ r_cnt j _ hjc.symm]
      refine ⟨f_c - 10, s8, m, ?_, ?_⟩
      · rw [show f_c - 9 = (f_c - 10) + 1 by omega] at hst8
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4
          (evalRAMB_seq hst5 (evalRAMB_seq hst6 (evalRAMB_seq hst7 hst8))))))
      · have hlens7 : s7.length = R + 1 := by simp [s7, s6, s5, s4, s3, s2, s1, hlen_c]
        refine ⟨rfl, by omega, by omega, by simp [s8, hlens7], hBs8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpres8 r_a_base h_r_a.symm h_a_c h_a_1 h_a_2, ha_c]
        · rw [hpres8 r_b_base h_r_b.symm h_b_c h_b_1 h_b_2, hb_c]
        · dsimp only [s8, s7, s6, s5, s4, s3, s2]
          rw [getD_set_ne_of_ne _ r_res r_cnt _ h_r_c, getD_set_ne_of_ne _ r_res r_cnt _ h_r_c,
            getD_set_ne_of_ne _ r_s1 r_cnt _ h_c_1.symm, getD_set_ne_of_ne _ r_s2 r_cnt _ h_c_2.symm,
            getD_set_ne_of_ne _ r_s2 r_cnt _ h_c_2.symm, getD_set_ne_of_ne _ r_s1 r_cnt _ h_c_1.symm,
            getD_set_ne_of_ne _ r_s1 r_cnt _ h_c_1.symm, getD_set_eq_of_lt r_c r_cnt n (by omega)]
        · exact getD_set_eq_of_lt s7 r_res _ (by omega)
        · rw [hpres8 r_two h_r_two.symm h_c_two.symm h_1_two.symm h_2_two.symm, h2_c]
        · rw [hpres8 r_one h_r_o.symm h_c_o.symm h_1_o.symm h_2_o.symm, h1_c]
        · intro j hjK
          rw [hpres8 j (fun h => hK_r (h ▸ hjK)) (fun h => hK_c (h ▸ hjK))
            (fun h => hK_1 (h ▸ hjK)) (fun h => hK_2 (h ▸ hjK)), hpres_c j hjK])
    len (f - 1) r0 m hInv0
  obtain ⟨f_end, r_end, m_end, hwl, ⟨hm_end, hf_end, _, hlen_end, hB_end, _, _, _, hres_end, _, _, hpres_end⟩⟩ := hloop
  cases hm_end
  rw [Nat.sub_zero] at hf_end
  refine ⟨f_end, r_end, evalRAMB_seq hst0 hwl, by omega, hlen_end, hB_end, ?_, hpres_end⟩
  rw [hres_end]
  dsimp only [partDot, term]
  congr 1
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]

end MemDot

section HornerEval

/-- Algebraic Horner recurrence (top-down): `hornerStep c x m t` evaluates the top `t`
coefficients `c (m - t), ..., c (m - 1)` of a degree-`< m` polynomial at `x`. -/
def hornerStep {F : Type*} [Semiring F] (c : ℕ → F) (x : F) (m : ℕ) : ℕ → F
  | 0 => 0
  | t + 1 => hornerStep c x m t * x + c (m - 1 - t)

lemma hornerStep_eq_sum {F : Type*} [Semiring F] (c : ℕ → F) (x : F) (m : ℕ) :
    ∀ t ≤ m, hornerStep c x m t = ∑ j ∈ Finset.range t, c (m - t + j) * x ^ j := by
  intro t
  induction t with
  | zero => intro _; simp [hornerStep]
  | succ t ih =>
    intro htm
    rw [hornerStep, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    rw [pow_zero, mul_one, show m - (t + 1) + 0 = m - 1 - t by omega]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_succ, show m - (t + 1) + (j + 1) = m - t + j by omega]

lemma hornerStep_full {F : Type*} [Semiring F] (c : ℕ → F) (x : F) (m : ℕ) :
    hornerStep c x m m = ∑ j : Fin m, c j.val * x ^ j.val := by
  rw [hornerStep_eq_sum c x m m le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by rw [Nat.sub_self, zero_add]

/-- `progHornerEval`: evaluates `∑ j : Fin m, c j * x ^ j.val` over `BinField k` (`h = 3^k`)
into `r_acc`, reading `c_j` from `r_c_base + j * (2*h)` and `x` from `r_x_base`,
using `2*h`-bit scratch buffers `r_prod_base` and `r_tmp_base`.
Uses 17 distinct registers. Fuel: `O(m * (3^k)^2)`. -/
def progHornerEval
    (r_acc r_c_base r_x_base r_prod_base r_tmp_base r_h r_deg r_ptr
     r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two : ℕ) : RAMProg :=
  -- 1. Zero acc
  .seq (progAdd r_cnt r_h r_h)
    (.seq (progMemZero r_acc r_cnt r_zero r_one)
      -- 2. Top-down Horner loop
      (.whileNZ r_deg
        (.seq (progSub r_deg r_deg r_one)
          (.seq (progBinFieldMul r_prod_base r_acc r_x_base r_tmp_base r_h
              r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two)
            (.seq (progAdd r_cnt r_h r_h)
              (.seq (progMemCopy r_acc r_prod_base r_cnt r_s1 r_s2 r_one)
                (.seq (progAdd r_cnt r_h r_h)
                  (.seq (progMul r_ptr r_deg r_cnt)
                    (.seq (progAdd r_ptr r_c_base r_ptr)
                      (progMemXor r_acc r_ptr r_cnt r_s1 r_s2 r_two r_one))))))))))

lemma mem_disj_block {a c w m n j : ℕ} (h : a + w ≤ c ∨ c + m * w ≤ a)
    (hn : n < m) (hj : j < w) :
    c + n * w + j < a ∨ a + w ≤ c + n * w + j := by
  have h1 : (n + 1) * w ≤ m * w := Nat.mul_le_mul_right w hn
  have h2 : n * w + w = (n + 1) * w := by ring
  rcases h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

set_option maxHeartbeats 400000 in
theorem progHornerEval_spec
    (R B r_acc r_c_base r_x_base r_prod_base r_tmp_base r_h r_deg r_ptr
     r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two : ℕ)
    (hregs_lt : r_acc < R + 1 ∧ r_c_base < R + 1 ∧ r_x_base < R + 1 ∧ r_prod_base < R + 1 ∧
      r_tmp_base < R + 1 ∧ r_h < R + 1 ∧ r_deg < R + 1 ∧ r_ptr < R + 1 ∧
      r_idx < R + 1 ∧ r_cnt < R + 1 ∧ r_s1 < R + 1 ∧ r_s2 < R + 1 ∧
      r_s3 < R + 1 ∧ r_bit < R + 1 ∧ r_zero < R + 1 ∧ r_one < R + 1 ∧ r_two < R + 1)
    (hnd : ([r_acc, r_c_base, r_x_base, r_prod_base, r_tmp_base, r_h, r_deg, r_ptr,
      r_idx, r_cnt, r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_deg ∧ ¬ Keep r_ptr ∧ ¬ Keep r_idx ∧ ¬ Keep r_cnt ∧
      ¬ Keep r_s1 ∧ ¬ Keep r_s2 ∧ ¬ Keep r_s3 ∧ ¬ Keep r_bit)
    (acc c_base x_base prod_base tmp_base k m_cnt f : ℕ)
    (c : Fin m_cnt → BinField k) (x : BinField k)
    -- Pairwise disjointness of the 3 written buffers {acc, prod_base, tmp_base}
    -- from each other and from the 2 read regions {x_base, [c_base .. c_base + m_cnt * 2*h]}
    (hdisj_ap : acc + 2 * 3 ^ k ≤ prod_base ∨ prod_base + 2 * 3 ^ k ≤ acc)
    (hdisj_at : acc + 2 * 3 ^ k ≤ tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ acc)
    (hdisj_pt : prod_base + 2 * 3 ^ k ≤ tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ prod_base)
    (hdisj_ax : acc + 2 * 3 ^ k ≤ x_base ∨ x_base + 2 * 3 ^ k ≤ acc)
    (hdisj_px : prod_base + 2 * 3 ^ k ≤ x_base ∨ x_base + 2 * 3 ^ k ≤ prod_base)
    (hdisj_tx : tmp_base + 2 * 3 ^ k ≤ x_base ∨ x_base + 2 * 3 ^ k ≤ tmp_base)
    (hdisj_ac : acc + 2 * 3 ^ k ≤ c_base ∨ c_base + m_cnt * (2 * 3 ^ k) ≤ acc)
    (hdisj_pc : prod_base + 2 * 3 ^ k ≤ c_base ∨ c_base + m_cnt * (2 * 3 ^ k) ≤ prod_base)
    (hdisj_tc : tmp_base + 2 * 3 ^ k ≤ c_base ∨ c_base + m_cnt * (2 * 3 ^ k) ≤ tmp_base)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : acc + 2 * 3 ^ k ≤ B ∧ c_base + m_cnt * (2 * 3 ^ k) ≤ B ∧
      x_base + 2 * 3 ^ k ≤ B ∧ prod_base + 2 * 3 ^ k ≤ B ∧ tmp_base + 2 * 3 ^ k ≤ B)
    (hB2 : 2 ≤ B)
    (hr_in : rs.getD r_acc 0 = acc ∧ rs.getD r_c_base 0 = c_base ∧
      rs.getD r_x_base 0 = x_base ∧ rs.getD r_prod_base 0 = prod_base ∧
      rs.getD r_tmp_base 0 = tmp_base ∧ rs.getD r_h 0 = 3 ^ k ∧
      rs.getD r_deg 0 = m_cnt ∧ rs.getD r_zero 0 = 0 ∧ rs.getD r_one 0 = 1 ∧ rs.getD r_two 0 = 2)
    (hm_c : ∀ j : Fin m_cnt, MemBinField m (c_base + j.val * (2 * 3 ^ k)) k (c j))
    (hm_x : MemBinField m x_base k x)
    (hf : m_cnt * (72 * 3 ^ k * 3 ^ k + 108 * 3 ^ k + 22) + 14 * 3 ^ k + 4 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progHornerEval r_acc r_c_base r_x_base r_prod_base r_tmp_base r_h r_deg r_ptr
        r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two) f i rs m = some (rem, rs', m') ∧
      f - (m_cnt * (72 * 3 ^ k * 3 ^ k + 108 * 3 ^ k + 22) + 14 * 3 ^ k + 4) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' acc k (∑ j : Fin m_cnt, c j * x ^ j.val) ∧
      (∀ addr, (addr < acc ∨ acc + 2 * 3 ^ k ≤ addr) →
               (addr < prod_base ∨ prod_base + 2 * 3 ^ k ≤ addr) →
               (addr < tmp_base ∨ tmp_base + 2 * 3 ^ k ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  set h := 3 ^ k
  have hh_pos : 0 < h := by positivity
  let regL : List ℕ := [r_acc, r_c_base, r_x_base, r_prod_base, r_tmp_base, r_h, r_deg, r_ptr,
    r_idx, r_cnt, r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two]
  have hinj : Function.Injective regL.get := List.nodup_iff_injective_get.mp hnd
  have hrne : ∀ (a b : Fin 17), a ≠ b → regL.get a ≠ regL.get b := fun _ _ hab => hinj.ne hab
  have hnd_mul : ([r_prod_base, r_acc, r_x_base, r_tmp_base, r_h, r_idx, r_cnt,
      r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two] : List ℕ).Nodup := by
    rw [List.nodup_iff_injective_get]
    let idxMap : Fin 14 → Fin 17 := fun p =>
      (#[3, 0, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16] : Array (Fin 17))[p]
    have hmap : ([r_prod_base, r_acc, r_x_base, r_tmp_base, r_h, r_idx, r_cnt,
        r_s1, r_s2, r_s3, r_bit, r_zero, r_one, r_two] : List ℕ).get = fun p => regL.get (idxMap p) := by
      funext p; fin_cases p <;> rfl
    rw [hmap]
    exact hinj.comp (by decide : Function.Injective idxMap)
  rcases hregs_lt with ⟨hacc, hcb, hxb, hpb, htb, hh, hdeg, hptr,
    hidx, hcnt, hs1, hs2, hs3, hbit, hzero, hone, htwo⟩
  rcases hK_scr with ⟨hK_deg, hK_ptr, hK_i, hK_c, hK_1, hK_2, hK_3, hK_bit⟩
  rcases hB_addr with ⟨hB_a, hB_cb, hB_x, hB_p, hB_t⟩
  rcases hr_in with ⟨hr_acc, hr_cb, hr_xb, hr_pb, hr_tb, hr_h, hr_deg, hr_z, hr_o, hr_two⟩
  let KeepMain : ℕ → Prop := fun j =>
    j = r_acc ∨ j = r_c_base ∨ j = r_x_base ∨ j = r_prod_base ∨ j = r_tmp_base ∨
    j = r_h ∨ j = r_zero ∨ j = r_one ∨ j = r_two ∨ Keep j
  let KeepLoop : ℕ → Prop := fun j => j = r_deg ∨ KeepMain j
  have hnot_KeepLoop : ∀ (idx : Fin 17), idx ∈ ([7, 8, 9, 10, 11, 12, 13] : List (Fin 17)) →
      ¬ KeepLoop (regL.get idx) := by
    intro idx hmem hKL
    have hnotK : ¬ Keep (regL.get idx) := by
      fin_cases idx <;> simp at hmem <;> assumption
    rcases hKL with h | h | h | h | h | h | h | h | h | h | hK
    · exact hrne idx ⟨6, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨0, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨1, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨2, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨3, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨4, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨5, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨14, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨15, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hrne idx ⟨16, by decide⟩ (by fin_cases idx <;> simp at hmem <;> decide) h
    · exact hnotK hK
  -- Step 1: cnt := 2*h, zero acc
  let r1 := rs.set r_cnt (2 * h)
  have hst1 : evalRAMB R B (progAdd r_cnt r_h r_h) f i rs m = some (f - 1, r1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]
    rw [evalRAMB_add hcnt hh hh hB, hr_h]; simp [r1, two_mul]
  have hBr1 : RegsBound R B r1 := regsBound_set hB r_cnt _ (by omega)
  have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
  have hpres1 : ∀ j, KeepLoop j → r1.getD j 0 = rs.getD j 0 := by
    intro j hj
    exact getD_set_ne_of_ne rs r_cnt j _ (fun heq => hnot_KeepLoop ⟨9, by decide⟩ (by decide) (heq ▸ hj))
  obtain ⟨f2, r2, m2, hst2, hf2, hlen2, hB2_r, _, hpres2, hm2_z, hm2_o⟩ :=
    progMemZero_spec R B r_acc r_cnt r_zero r_one hacc hcnt hzero hone
      (hrne ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide))
      (hrne ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide))
      (hrne ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide))
      (hrne ⟨9, by decide⟩ ⟨14, by decide⟩ (by decide))
      (hrne ⟨9, by decide⟩ ⟨15, by decide⟩ (by decide))
      KeepLoop (hnot_KeepLoop ⟨9, by decide⟩ (by decide))
      acc (2 * h) (f - 1) i r1 m hlen1 hBr1 hB_a
      (by rw [hpres1 r_acc (Or.inr (Or.inl rfl)), hr_acc])
      (getD_set_eq_of_lt rs r_cnt _ (by omega))
      (by rw [hpres1 r_zero (Or.inr (by simp [KeepMain])), hr_z])
      (by rw [hpres1 r_one (Or.inr (by simp [KeepMain])), hr_o])
      (by omega)
  -- Extended coefficient function cExt : ℕ → BinField k
  let cExt : ℕ → BinField k := fun j => if hj : j < m_cnt then c ⟨j, hj⟩ else 0
  let stepFuel := 72 * h * h + 108 * h + 22
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f2 - stepFuel * (m_cnt - rem_n) ≤ f_c ∧
    rem_n ≤ m_cnt ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_deg 0 = rem_n ∧
    (∀ j, KeepMain j → r_c.getD j 0 = rs.getD j 0) ∧
    MemBinField m_c acc k (hornerStep cExt x m_cnt (m_cnt - rem_n)) ∧
    (∀ addr, (addr < acc ∨ acc + 2 * h ≤ addr) →
             (addr < prod_base ∨ prod_base + 2 * h ≤ addr) →
             (addr < tmp_base ∨ tmp_base + 2 * h ≤ addr) →
             m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv m_cnt f2 r2 m2 := by
    refine ⟨by simp, le_rfl, hlen2, hB2_r, ?_, ?_, ?_, ?_⟩
    · rw [hpres2 r_deg (Or.inl rfl), hpres1 r_deg (Or.inl rfl), hr_deg]
    · intro j hj; rw [hpres2 j (Or.inr hj), hpres1 j (Or.inr hj)]
    · rw [Nat.sub_self, hornerStep]
      intro j; rw [hm2_z j.val j.isLt, binFieldBit_zero]
    · intro addr ha _ _; exact hm2_o addr ha
  have hloop := evalRAMB_whileNZ_bounded R B r_deg
    (.seq (progSub r_deg r_deg r_one)
      (.seq (progBinFieldMul r_prod_base r_acc r_x_base r_tmp_base r_h
          r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two)
        (.seq (progAdd r_cnt r_h r_h)
          (.seq (progMemCopy r_acc r_prod_base r_cnt r_s1 r_s2 r_one)
            (.seq (progAdd r_cnt r_h r_h)
              (.seq (progMul r_ptr r_deg r_cnt)
                (.seq (progAdd r_ptr r_c_base r_ptr)
                  (progMemXor r_acc r_ptr r_cnt r_s1 r_s2 r_two r_one)))))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, hd_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hdeg, hd_c], by
        rw [Nat.sub_zero] at hf_c
        have : stepFuel * m_cnt = m_cnt * (72 * h * h + 108 * h + 22) := mul_comm _ _
        omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hd_c, hpres_c, hm_acc, hm_out⟩ => by
      have hne : r_c.getD (r_deg % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hdeg, hd_c]; omega
      have hfc_ge : stepFuel + 1 ≤ f_c := by
        have hmul : stepFuel * (m_cnt - (n + 1)) + stepFuel ≤ stepFuel * m_cnt := by
          have : (m_cnt - (n + 1)) + 1 ≤ m_cnt := by omega
          calc stepFuel * (m_cnt - (n + 1)) + stepFuel
              = stepFuel * ((m_cnt - (n + 1)) + 1) := by ring
            _ ≤ stepFuel * m_cnt := Nat.mul_le_mul_left stepFuel this
        have : stepFuel * m_cnt = m_cnt * (72 * h * h + 108 * h + 22) := mul_comm _ _
        omega
      refine ⟨hne, by omega, ?_⟩
      set t := m_cnt - (n + 1)
      have ht_succ : m_cnt - n = t + 1 := by omega
      have hn_lt : n < m_cnt := by omega
      have hn_eq : m_cnt - 1 - t = n := by omega
      -- Step A: deg := n
      let s1 := r_c.set r_deg n
      have hstA : evalRAMB R B (progSub r_deg r_deg r_one) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_sub hdeg hdeg hone hB_c, hd_c,
          hpres_c r_one (by simp [KeepMain]), hr_o]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_deg n (by
        have := hB_c ⟨r_deg, hdeg⟩; rw [hd_c] at this; omega)
      have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
      have hpres_s1 : ∀ j, KeepMain j → s1.getD j 0 = rs.getD j 0 := by
        intro j hj
        have hjd : r_deg ≠ j := by
          rintro rfl
          rcases hj with h | h | h | h | h | h | h | h | h | hK
          · exact hrne ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨14, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨15, by decide⟩ (by decide) h
          · exact hrne ⟨6, by decide⟩ ⟨16, by decide⟩ (by decide) h
          · exact hK_deg hK
        rw [getD_set_ne_of_ne r_c r_deg j _ hjd, hpres_c j hj]
      -- Step B: progBinFieldMul prod_base := acc * x_base
      have hm_x_c : MemBinField m_c x_base k x := by
        intro j
        rw [hm_out (x_base + j.val) (mem_disj_add hdisj_ax.symm j.isLt)
          (mem_disj_add hdisj_px.symm j.isLt) (mem_disj_add hdisj_tx.symm j.isLt), hm_x j]
      obtain ⟨f_b, r_b, m_b, hstB, hf_b, hlen_b, hB_b, hpres_b, hm_prod, hm_b_o⟩ :=
        progBinFieldMul_spec R B r_prod_base r_acc r_x_base r_tmp_base r_h
          r_idx r_cnt r_s1 r_s2 r_s3 r_bit r_zero r_one r_two
          ⟨hpb, hacc, hxb, htb, hh, hidx, hcnt, hs1, hs2, hs3, hbit, hzero, hone, htwo⟩
          hnd_mul KeepLoop
          ⟨hnot_KeepLoop ⟨8, by decide⟩ (by decide),
           hnot_KeepLoop ⟨9, by decide⟩ (by decide),
           hnot_KeepLoop ⟨10, by decide⟩ (by decide),
           hnot_KeepLoop ⟨11, by decide⟩ (by decide),
           hnot_KeepLoop ⟨12, by decide⟩ (by decide),
           hnot_KeepLoop ⟨13, by decide⟩ (by decide)⟩
          prod_base acc x_base tmp_base k (f_c - 2) (hornerStep cExt x m_cnt t) x
          (hdisj_ap.symm) hdisj_px hdisj_pt (hdisj_at.symm) hdisj_tx
          i s1 m_c hlens1 hBs1 ⟨hB_p, hB_a, hB_x, hB_t⟩ hB2
          ⟨by rw [hpres_s1 r_prod_base (by simp [KeepMain]), hr_pb],
           by rw [hpres_s1 r_acc (by simp [KeepMain]), hr_acc],
           by rw [hpres_s1 r_x_base (by simp [KeepMain]), hr_xb],
           by rw [hpres_s1 r_tmp_base (by simp [KeepMain]), hr_tb],
           by rw [hpres_s1 r_h (by simp [KeepMain]), hr_h],
           by rw [hpres_s1 r_zero (by simp [KeepMain]), hr_z],
           by rw [hpres_s1 r_one (by simp [KeepMain]), hr_o],
           by rw [hpres_s1 r_two (by simp [KeepMain]), hr_two]⟩
          hm_acc hm_x_c (by show 72 * h * h + 72 * h + 10 ≤ f_c - 2; dsimp only [stepFuel] at hfc_ge; omega)
      change f_c - 2 - (72 * h * h + 72 * h + 10) ≤ f_b at hf_b
      -- Step C: cnt := 2*h, progMemCopy acc := prod_base
      let r_c1 := r_b.set r_cnt (2 * h)
      have hstC1 : evalRAMB R B (progAdd r_cnt r_h r_h) f_b i r_b m_b = some (f_b - 1, r_c1, m_b) := by
        conv_lhs => rw [show f_b = (f_b - 1) + 1 by dsimp only [stepFuel] at hfc_ge; omega]
        rw [evalRAMB_add hcnt hh hh hB_b,
          hpres_b r_h (Or.inr (by simp [KeepMain])), hpres_s1 r_h (by simp [KeepMain]), hr_h]
        simp [r_c1, two_mul]
      have hB_c1 : RegsBound R B r_c1 := regsBound_set hB_b r_cnt _ (by omega)
      have hlen_c1 : r_c1.length = R + 1 := by simp [r_c1, hlen_b]
      have hpres_c1 : ∀ j, KeepLoop j → r_c1.getD j 0 = s1.getD j 0 := by
        intro j hj
        rw [getD_set_ne_of_ne r_b r_cnt j _ (fun heq => hnot_KeepLoop ⟨9, by decide⟩ (by decide) (heq ▸ hj)),
          hpres_b j hj]
      obtain ⟨f_c2, r_c2, m_c2, hstC2, hf_c2, hlen_c2, hB_c2, _, hpres_c2, hm_cp, hm_c2_o⟩ :=
        progMemCopy_spec R B r_acc r_prod_base r_cnt r_s1 r_s2 r_one
          hacc hpb hcnt hs1 hs2 hone
          (hrne ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide))
          (hrne ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide))
          (hrne ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨15, by decide⟩ (by decide))
          (hrne ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide))
          (hrne ⟨11, by decide⟩ ⟨15, by decide⟩ (by decide))
          KeepLoop
          (hnot_KeepLoop ⟨9, by decide⟩ (by decide))
          (hnot_KeepLoop ⟨10, by decide⟩ (by decide))
          (hnot_KeepLoop ⟨11, by decide⟩ (by decide))
          acc prod_base (2 * h) (f_b - 1) hdisj_ap i r_c1 m_b hlen_c1 hB_c1 (max_le hB_a hB_p) (by omega)
          (by rw [hpres_c1 r_acc (Or.inr (by simp [KeepMain])), hpres_s1 r_acc (by simp [KeepMain]), hr_acc])
          (by rw [hpres_c1 r_prod_base (Or.inr (by simp [KeepMain])), hpres_s1 r_prod_base (by simp [KeepMain]), hr_pb])
          (getD_set_eq_of_lt r_b r_cnt _ (by omega))
          (by rw [hpres_c1 r_one (Or.inr (by simp [KeepMain])), hpres_s1 r_one (by simp [KeepMain]), hr_o])
          (by dsimp only [stepFuel] at hfc_ge; omega)
      -- Step D: cnt := 2*h, ptr := n * (2*h), ptr := c_base + ptr
      let r_d1 := r_c2.set r_cnt (2 * h)
      have hstD1 : evalRAMB R B (progAdd r_cnt r_h r_h) f_c2 i r_c2 m_c2 = some (f_c2 - 1, r_d1, m_c2) := by
        conv_lhs => rw [show f_c2 = (f_c2 - 1) + 1 by omega]
        rw [evalRAMB_add hcnt hh hh hB_c2,
          hpres_c2 r_h (Or.inr (by simp [KeepMain])), hpres_c1 r_h (Or.inr (by simp [KeepMain])),
          hpres_s1 r_h (by simp [KeepMain]), hr_h]; simp [r_d1, two_mul]
      have hB_d1 : RegsBound R B r_d1 := regsBound_set hB_c2 r_cnt _ (by omega)
      have hlen_d1 : r_d1.length = R + 1 := by simp [r_d1, hlen_c2]
      have hcn_le : c_base + n * (2 * h) + 2 * h ≤ c_base + m_cnt * (2 * h) := by
        have h1 : (n + 1) * (2 * h) ≤ m_cnt * (2 * h) := Nat.mul_le_mul_right (2 * h) (by omega)
        have h2 : n * (2 * h) + 2 * h = (n + 1) * (2 * h) := by ring
        omega
      let r_d2 := r_d1.set r_ptr (n * (2 * h))
      have hstD2 : evalRAMB R B (progMul r_ptr r_deg r_cnt) (f_c2 - 1) i r_d1 m_c2 = some (f_c2 - 2, r_d2, m_c2) := by
        conv_lhs => rw [show f_c2 - 1 = (f_c2 - 2) + 1 by omega]
        rw [evalRAMB_mul hptr hdeg hcnt hB_d1]
        dsimp only [r_d2, r_d1]
        rw [getD_set_ne_of_ne _ r_cnt r_deg _ (hrne ⟨9, by decide⟩ ⟨6, by decide⟩ (by decide)),
          hpres_c2 r_deg (Or.inl rfl), hpres_c1 r_deg (Or.inl rfl),
          getD_set_eq_of_lt r_c r_deg n (by omega),
          getD_set_eq_of_lt r_c2 r_cnt _ (by omega)]
      have hB_d2 : RegsBound R B r_d2 := regsBound_set hB_d1 r_ptr _ (by omega)
      have hlen_d2 : r_d2.length = R + 1 := by simp [r_d2, hlen_d1]
      let r_d3 := r_d2.set r_ptr (c_base + n * (2 * h))
      have hstD3 : evalRAMB R B (progAdd r_ptr r_c_base r_ptr) (f_c2 - 2) i r_d2 m_c2 = some (f_c2 - 3, r_d3, m_c2) := by
        conv_lhs => rw [show f_c2 - 2 = (f_c2 - 3) + 1 by dsimp only [stepFuel] at hfc_ge; omega]
        rw [evalRAMB_add hptr hcb hptr hB_d2]
        dsimp only [r_d3, r_d2, r_d1]
        rw [getD_set_ne_of_ne _ r_ptr r_c_base _ (hrne ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_cnt r_c_base _ (hrne ⟨9, by decide⟩ ⟨1, by decide⟩ (by decide)),
          hpres_c2 r_c_base (Or.inr (by simp [KeepMain])), hpres_c1 r_c_base (Or.inr (by simp [KeepMain])),
          hpres_s1 r_c_base (by simp [KeepMain]), hr_cb,
          getD_set_eq_of_lt r_d1 r_ptr _ (by omega)]
      have hB_d3 : RegsBound R B r_d3 := regsBound_set hB_d2 r_ptr _ (by omega)
      have hlen_d3 : r_d3.length = R + 1 := by simp [r_d3, hlen_d2]
      have hpres_d3 : ∀ j, KeepLoop j → r_d3.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r_d3, r_d2, r_d1]
        rw [getD_set_ne_of_ne _ r_ptr j _ (fun heq => hnot_KeepLoop ⟨7, by decide⟩ (by decide) (heq ▸ hj)),
          getD_set_ne_of_ne _ r_ptr j _ (fun heq => hnot_KeepLoop ⟨7, by decide⟩ (by decide) (heq ▸ hj)),
          getD_set_ne_of_ne _ r_cnt j _ (fun heq => hnot_KeepLoop ⟨9, by decide⟩ (by decide) (heq ▸ hj)),
          hpres_c2 j hj, hpres_c1 j hj]
      -- Step E: progMemXor acc ^= m[c_base + n * (2*h)]
      have hdisj_acn : acc + 2 * h ≤ c_base + n * (2 * h) ∨ c_base + n * (2 * h) + 2 * h ≤ acc := by
        rcases hdisj_ac with h1 | h1 <;> omega
      obtain ⟨f_e, r_e, m_e, hstE, hf_e, hlen_e, hB_e, _, hpres_e, hme_xor, hme_o⟩ :=
        progMemXor_spec R B r_acc r_ptr r_cnt r_s1 r_s2 r_two r_one
          hacc hptr hcnt hs1 hs2 htwo hone
          (hrne ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide))
          (hrne ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide))
          (hrne ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨7, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨16, by decide⟩ (by decide))
          (hrne ⟨9, by decide⟩ ⟨15, by decide⟩ (by decide))
          (hrne ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide))
          (hrne ⟨10, by decide⟩ ⟨16, by decide⟩ (by decide))
          (hrne ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide))
          (hrne ⟨11, by decide⟩ ⟨16, by decide⟩ (by decide))
          (hrne ⟨11, by decide⟩ ⟨15, by decide⟩ (by decide))
          KeepLoop
          (hnot_KeepLoop ⟨9, by decide⟩ (by decide))
          (hnot_KeepLoop ⟨10, by decide⟩ (by decide))
          (hnot_KeepLoop ⟨11, by decide⟩ (by decide))
          acc (c_base + n * (2 * h)) (2 * h) (f_c2 - 3) hdisj_acn i r_d3 m_c2 hlen_d3 hB_d3
          (max_le hB_a (le_trans hcn_le hB_cb)) hB2
          (by rw [hpres_d3 r_acc (Or.inr (by simp [KeepMain])), hpres_s1 r_acc (by simp [KeepMain]), hr_acc])
          (getD_set_eq_of_lt r_d2 r_ptr _ (hlen_d2.symm ▸ hptr))
          (by dsimp only [r_d3, r_d2]; rw [getD_set_ne_of_ne _ r_ptr r_cnt _ (hrne ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)),
                getD_set_ne_of_ne _ r_ptr r_cnt _ (hrne ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide)),
                getD_set_eq_of_lt r_c2 r_cnt _ (hlen_c2.symm ▸ hcnt)])
          (by rw [hpres_d3 r_two (Or.inr (by simp [KeepMain])), hpres_s1 r_two (by simp [KeepMain]), hr_two])
          (by rw [hpres_d3 r_one (Or.inr (by simp [KeepMain])), hpres_s1 r_one (by simp [KeepMain]), hr_o])
          (by dsimp only [stepFuel] at hfc_ge; omega)
      refine ⟨f_e - 1, r_e, m_e, ?_, ?_⟩
      · rw [show f_e = (f_e - 1) + 1 by omega] at hstE
        exact evalRAMB_seq hstA (evalRAMB_seq hstB (evalRAMB_seq hstC1 (evalRAMB_seq hstC2
          (evalRAMB_seq hstD1 (evalRAMB_seq hstD2 (evalRAMB_seq hstD3 hstE))))))
      · refine ⟨?_, by omega, hlen_e, hB_e, ?_, ?_, ?_, ?_⟩
        · have h1 : f2 - stepFuel * (m_cnt - n) = f2 - stepFuel * (m_cnt - (n + 1)) - stepFuel := by
            rw [show stepFuel * (m_cnt - n) = stepFuel * (m_cnt - (n + 1)) + stepFuel by rw [ht_succ]; ring]
            exact Nat.sub_add_eq _ _ _
          rw [h1]
          have h2 : f_c - stepFuel ≤ f_e - 1 := by
            change f_c - 2 - (72 * h * h + 72 * h + 10) ≤ f_b at hf_b
            dsimp only [stepFuel]
            omega
          exact le_trans (Nat.sub_le_sub_right hf_c stepFuel) h2
        · rw [hpres_e r_deg (Or.inl rfl), hpres_d3 r_deg (Or.inl rfl),
            getD_set_eq_of_lt r_c r_deg n (by omega)]
        · intro j hjM
          rw [hpres_e j (Or.inr hjM), hpres_d3 j (Or.inr hjM), hpres_s1 j hjM]
        · rw [ht_succ, hornerStep, hn_eq]
          intro j
          rw [hme_xor j.val j.isLt, hm_cp j.val j.isLt, hm_prod j]
          have hcn_mem : m_c2.getD (c_base + n * (2 * h) + j.val) false = binFieldBit k (cExt n) j := by
            rw [hm_c2_o _ (mem_disj_block hdisj_ac hn_lt j.isLt),
              hm_b_o _ (mem_disj_block hdisj_pc hn_lt j.isLt) (mem_disj_block hdisj_tc hn_lt j.isLt),
              hm_out _ (mem_disj_block hdisj_ac hn_lt j.isLt)
                       (mem_disj_block hdisj_pc hn_lt j.isLt)
                       (mem_disj_block hdisj_tc hn_lt j.isLt)]
            dsimp only [cExt]; rw [dif_pos hn_lt]; exact hm_c ⟨n, hn_lt⟩ j
          rw [hcn_mem, ← binFieldBit_add]
        · intro addr ha hp ht
          rw [hme_o addr ha, hm_c2_o addr ha, hm_b_o addr hp ht, hm_out addr ha hp ht])
    m_cnt f2 r2 m2 hInv0
  obtain ⟨f_end, r_end, m_end, hwl, ⟨hf_end, _, hlen_end, hB_end, _, hpres_end, hm_acc_end, hm_out_end⟩⟩ := hloop
  rw [Nat.sub_zero, hornerStep_full] at hm_acc_end
  rw [Nat.sub_zero] at hf_end
  have hsum_eq : (∑ j : Fin m_cnt, cExt j.val * x ^ j.val) = ∑ j : Fin m_cnt, c j * x ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => by simp [cExt, j.isLt]
  rw [hsum_eq] at hm_acc_end
  have hmul_comm : stepFuel * m_cnt = m_cnt * (72 * h * h + 108 * h + 22) := mul_comm _ _
  refine ⟨f_end, r_end, m_end, evalRAMB_seq hst1 (evalRAMB_seq hst2 hwl), by omega,
    hlen_end, hB_end, fun j hjK => hpres_end j (by simp [KeepMain, hjK]), hm_acc_end, hm_out_end⟩

end HornerEval

end Erdos78CZ16


end

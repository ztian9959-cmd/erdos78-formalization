module

public import AG_RAMInput

@[expose] public section


/-!
# AG_RAMRow: Bit-Serialization Primitives & `explicitTrevisanBitExt` / `explicitRow` in `evalRAMB`

Provides the verified bit-memory <-> register conversion primitives and Trevisan/Row extractors:
1. `progWriteBits`: writes the low `len` bits of `val` into `[dst .. dst + len - 1]` (little-endian)
   in `O(len)` fuel.
2. `progReadBits`: reads `[src .. src + len - 1]` (little-endian) into a `ℕ` register `< 2^len`
   via base-2 Horner in `O(len)` fuel.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section BitMemConvert

/-- `progWriteBits r_ptr r_val r_cnt r_b r_two r_one`:
writes the low `len` bits of `val` (little-endian: `val.testBit j`) into `[dst .. dst + len - 1]`.
Precondition: `r_ptr = dst`, `r_val = val`, `r_cnt = len`, `r_two = 2`, `r_one = 1`.
Modifies only `r_ptr, r_val, r_cnt, r_b` and memory `[dst .. dst + len - 1]`.
Fuel: `≤ 7 * len + 1`. -/
def progWriteBits (r_ptr r_val r_cnt r_b r_two r_one : ℕ) : RAMProg :=
  .whileNZ r_cnt
    (.seq (progMod r_b r_val r_two)
      (.seq (progWriteMem r_ptr r_b)
        (.seq (progDiv r_val r_val r_two)
          (.seq (progAdd r_ptr r_ptr r_one)
            (progSub r_cnt r_cnt r_one)))))

theorem progWriteBits_spec (R B r_ptr r_val r_cnt r_b r_two r_one : ℕ)
    (hregs_lt : r_ptr < R + 1 ∧ r_val < R + 1 ∧ r_cnt < R + 1 ∧
      r_b < R + 1 ∧ r_two < R + 1 ∧ r_one < R + 1)
    (hnd : ([r_ptr, r_val, r_cnt, r_b, r_two, r_one] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_ptr ∧ ¬ Keep r_val ∧ ¬ Keep r_cnt ∧ ¬ Keep r_b)
    (dst val len f : ℕ)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_addr : dst + len ≤ B) (hB2 : 2 ≤ B)
    (hr_in : rs.getD r_ptr 0 = dst ∧ rs.getD r_val 0 = val ∧ rs.getD r_cnt 0 = len ∧
      rs.getD r_two 0 = 2 ∧ rs.getD r_one 0 = 1)
    (hf : 7 * len + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B (progWriteBits r_ptr r_val r_cnt r_b r_two r_one) f i rs m = some (rem, rs', m') ∧
      f - (7 * len + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_val 0 = val / 2 ^ len ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ j < len, m'.getD (dst + j) false = val.testBit j) ∧
      (∀ addr, addr < dst ∨ dst + len ≤ addr → m'.getD addr false = m.getD addr false) := by
  let regL : List ℕ := [r_ptr, r_val, r_cnt, r_b, r_two, r_one]
  have hinj : Function.Injective regL.get := List.nodup_iff_injective_get.mp hnd
  have hrne : ∀ (a b : Fin 6), a ≠ b → regL.get a ≠ regL.get b := fun _ _ hab => hinj.ne hab
  rcases hregs_lt with ⟨hptr, hval, hcnt, hb, htwo, hone⟩
  rcases hK_scr with ⟨hK_p, hK_v, hK_c, hK_b⟩
  rcases hr_in with ⟨hr_p, hr_v, hr_c, hr_two, hr_o⟩
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f - 7 * (len - rem_n) ≤ f_c ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_ptr 0 = dst + (len - rem_n) ∧
    r_c.getD r_val 0 = val / 2 ^ (len - rem_n) ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_two 0 = 2 ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j < len - rem_n, m_c.getD (dst + j) false = val.testBit j) ∧
    (∀ addr, addr < dst ∨ dst + (len - rem_n) ≤ addr → m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv len f rs m :=
    ⟨by simp, le_rfl, hlen, hB, by rw [Nat.sub_self, add_zero]; exact hr_p,
      by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact hr_v, hr_c, hr_two, hr_o,
      fun _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progMod r_b r_val r_two)
      (.seq (progWriteMem r_ptr r_b)
        (.seq (progDiv r_val r_val r_two)
          (.seq (progAdd r_ptr r_ptr r_one)
            (progSub r_cnt r_cnt r_one))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, _, _, hc_c, _, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by rw [Nat.sub_zero] at hf_c; omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, hp_c, hv_c, hc_c, h2_c, h1_c, hpres_c, hm_w, hm_o⟩ => by
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      set t := len - (n + 1)
      have ht_succ : len - n = t + 1 := by omega
      let cur := val / 2 ^ t
      let bit_nat := cur % 2
      -- s1: b := cur % 2
      let s1 := r_c.set r_b bit_nat
      have hst1 : evalRAMB R B (progMod r_b r_val r_two) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_mod hb hval htwo hB_c, hv_c, h2_c]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_b _ (by have := Nat.mod_lt cur (by decide : 0 < 2); omega)
      -- s2: m[dst + t] := decide (cur % 2 ≠ 0) = val.testBit t
      have hbit_eq : decide (bit_nat ≠ 0) = val.testBit t := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        dsimp only [bit_nat, cur]
        have hlt : val / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by decide)
        exact (by decide : ∀ x < 2, decide (x ≠ 0) = decide (x = 1)) _ hlt
      let m1 := memWrite m_c (dst + t) (val.testBit t)
      have hst2 : evalRAMB R B (progWriteMem r_ptr r_b) (f_c - 2) i s1 m_c = some (f_c - 3, s1, m1) := by
        conv_lhs => rw [show f_c - 2 = (f_c - 3) + 1 by omega]
        rw [evalRAMB_writeMem hptr hb hBs1,
          getD_set_ne_of_ne r_c r_b r_ptr _ (hrne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)), hp_c,
          getD_set_eq_of_lt r_c r_b _ (by omega), hbit_eq]
      -- s3: val := cur / 2 = val / 2^(t + 1)
      have hdiv_eq : cur / 2 = val / 2 ^ (t + 1) := by
        dsimp only [cur]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      let s2 := s1.set r_val (val / 2 ^ (t + 1))
      have hst3 : evalRAMB R B (progDiv r_val r_val r_two) (f_c - 3) i s1 m1 = some (f_c - 4, s2, m1) := by
        conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
        rw [evalRAMB_div hval hval htwo hBs1,
          getD_set_ne_of_ne r_c r_b r_val _ (hrne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)), hv_c,
          getD_set_ne_of_ne r_c r_b r_two _ (hrne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)), h2_c, hdiv_eq]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_val _ (by
        have := hB_c ⟨r_val, hval⟩; rw [hv_c] at this
        rw [← hdiv_eq]; exact le_trans (Nat.div_le_self cur 2) this)
      -- s4: ptr := dst + (t + 1)
      let s3 := s2.set r_ptr (dst + (t + 1))
      have hst4 : evalRAMB R B (progAdd r_ptr r_ptr r_one) (f_c - 4) i s2 m1 = some (f_c - 5, s3, m1) := by
        conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
        rw [evalRAMB_add hptr hptr hone hBs2]
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_val r_ptr _ (hrne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_b r_ptr _ (hrne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)), hp_c,
          getD_set_ne_of_ne _ r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_b r_one _ (hrne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)), h1_c,
          add_assoc]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_ptr _ (by omega)
      -- s5: cnt := n
      let s4 := s3.set r_cnt n
      have hst5 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 5) i s3 m1 = some (f_c - 6, s4, m1) := by
        conv_lhs => rw [show f_c - 5 = (f_c - 6) + 1 by omega]
        rw [evalRAMB_sub hcnt hcnt hone hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_ptr r_cnt _ (hrne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_val r_cnt _ (hrne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_b r_cnt _ (hrne ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)), hc_c,
          getD_set_ne_of_ne _ r_ptr r_one _ (hrne ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_b r_one _ (hrne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)), h1_c]; rfl
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      have hlen1 : s1.length = R + 1 := by simp [s1, hlen_c]
      have hlen2 : s2.length = R + 1 := by simp [s2, hlen1]
      have hlen3 : s3.length = R + 1 := by simp [s3, hlen2]
      refine ⟨f_c - 7, s4, m1, ?_, ?_⟩
      · rw [show f_c - 6 = (f_c - 7) + 1 by omega] at hst5
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4 hst5)))
      · refine ⟨by omega, by omega, by simp [s4, hlen3], hBs4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [getD_set_ne_of_ne s3 r_cnt r_ptr _ (hrne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
            getD_set_eq_of_lt s2 r_ptr _ (by omega), ht_succ]
        · rw [getD_set_ne_of_ne s3 r_cnt r_val _ (hrne ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)),
            getD_set_ne_of_ne s2 r_ptr r_val _ (hrne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
            getD_set_eq_of_lt s1 r_val _ (by omega), ht_succ]
        · exact getD_set_eq_of_lt s3 r_cnt _ (by omega)
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_cnt r_two _ (hrne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_ptr r_two _ (hrne ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_val r_two _ (hrne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_b r_two _ (hrne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)), h2_c]
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_cnt r_one _ (hrne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_ptr r_one _ (hrne ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_b r_one _ (hrne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)), h1_c]
        · intro j hjK
          dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_cnt j _ (fun h => hK_c (h ▸ hjK)),
            getD_set_ne_of_ne _ r_ptr j _ (fun h => hK_p (h ▸ hjK)),
            getD_set_ne_of_ne _ r_val j _ (fun h => hK_v (h ▸ hjK)),
            getD_set_ne_of_ne _ r_b j _ (fun h => hK_b (h ▸ hjK)), hpres_c j hjK]
        · intro j hj
          dsimp only [m1]; rw [memWrite_getD]
          by_cases hjt : j = t
          · subst hjt; simp
          · rw [if_neg (by omega)]; exact hm_w j (by omega)
        · intro addr haddr
          dsimp only [m1]; rw [memWrite_getD, if_neg (by omega)]
          exact hm_o addr (by omega))
    len f rs m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hfl, _, hlen_l, hBl, _, hval_l, _, _, _, hpres_l, hm_w_l, hm_o_l⟩⟩ := hloop
  rw [Nat.sub_zero] at hfl hval_l hm_w_l hm_o_l
  exact ⟨fl, rl, ml, hwl, by omega, hlen_l, hBl, hval_l, hpres_l, hm_w_l, hm_o_l⟩

/-- `progReadBits r_src r_val r_cnt r_a r_b r_one`:
reads `[src .. src + len - 1]` (little-endian) into `r_val = ∑_{j < len} (if m[src + j] then 2^j else 0)`
via base-2 Horner in `O(len)` fuel! -/
def progReadBits (r_src r_val r_cnt r_a r_b r_one : ℕ) : RAMProg :=
  .seq (progConst r_val 0)
    (.whileNZ r_cnt
      (.seq (progSub r_cnt r_cnt r_one)
        (.seq (progAdd r_a r_src r_cnt)
          (.seq (progReadMem r_b r_a)
            (.seq (progAdd r_val r_val r_val)
              (progAdd r_val r_val r_b))))))

/-- Helper: top-down Horner sum of bits `m[src + rem .. src + len - 1]` is `< 2 ^ (len - rem)`. -/
lemma hornerBits_lt_two_pow (m : List Bool) (src len : ℕ) :
    ∀ rem ≤ len,
      (∑ j ∈ Finset.Ico rem len, if m.getD (src + j) false then 2 ^ (j - rem) else 0) < 2 ^ (len - rem) := by
  intro rem hle
  obtain ⟨d, hd⟩ : ∃ d, len - rem = d := ⟨len - rem, rfl⟩
  rw [hd]
  induction d generalizing rem with
  | zero =>
    have hrem : rem = len := by omega
    subst hrem; simp
  | succ d ih =>
    have hico : Finset.Ico rem len = insert rem (Finset.Ico (rem + 1) len) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
    have hshift : (∑ j ∈ Finset.Ico (rem + 1) len, if m.getD (src + j) false then 2 ^ (j - rem) else 0) =
        2 * (∑ j ∈ Finset.Ico (rem + 1) len, if m.getD (src + j) false then 2 ^ (j - (rem + 1)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      split_ifs
      · rw [show j - rem = (j - (rem + 1)) + 1 by omega, pow_succ']
      · simp
    rw [hshift]
    have hih := ih (rem + 1) (by omega) (by omega)
    rw [pow_succ']; split_ifs <;> omega

theorem progReadBits_spec (R B r_src r_val r_cnt r_a r_b r_one : ℕ)
    (hregs_lt : r_src < R + 1 ∧ r_val < R + 1 ∧ r_cnt < R + 1 ∧
      r_a < R + 1 ∧ r_b < R + 1 ∧ r_one < R + 1)
    (hnd : ([r_src, r_val, r_cnt, r_a, r_b, r_one] : List ℕ).Nodup)
    (Keep : ℕ → Prop)
    (hK_scr : ¬ Keep r_val ∧ ¬ Keep r_cnt ∧ ¬ Keep r_a ∧ ¬ Keep r_b)
    (src len f : ℕ)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_bound : max (src + len) (2 ^ len) ≤ B)
    (hr_in : rs.getD r_src 0 = src ∧ rs.getD r_cnt 0 = len ∧ rs.getD r_one 0 = 1)
    (hf : 7 * len + 2 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progReadBits r_src r_val r_cnt r_a r_b r_one) f i rs m = some (rem, rs', m) ∧
      f - (7 * len + 2) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_val 0 = (∑ j ∈ Finset.range len, if m.getD (src + j) false then 2 ^ j else 0) ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  let regL : List ℕ := [r_src, r_val, r_cnt, r_a, r_b, r_one]
  have hinj : Function.Injective regL.get := List.nodup_iff_injective_get.mp hnd
  have hrne : ∀ (a b : Fin 6), a ≠ b → regL.get a ≠ regL.get b := fun _ _ hab => hinj.ne hab
  rcases hregs_lt with ⟨hsrc, hval, hcnt, ha, hb, hone⟩
  rcases hK_scr with ⟨hK_v, hK_c, hK_a, hK_b⟩
  rcases hr_in with ⟨hr_s, hr_c, hr_o⟩
  have hB_src : src + len ≤ B := le_trans (le_max_left _ _) hB_bound
  have hB_pow : 2 ^ len ≤ B := le_trans (le_max_right _ _) hB_bound
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow len 2 (by decide)) hB_pow
  let r0 := rs.set r_val 0
  have hst0 : evalRAMB R B (progConst r_val 0) f i rs m = some (f - 1, r0, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega]; exact evalRAMB_const hval hB
  have hBr0 : RegsBound R B r0 := regsBound_set hB r_val 0 (by omega)
  let partVal : ℕ → ℕ := fun rem_n =>
    ∑ j ∈ Finset.Ico rem_n len, if m.getD (src + j) false then 2 ^ (j - rem_n) else 0
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    m_c = m ∧
    f - 1 - 7 * (len - rem_n) ≤ f_c ∧
    rem_n ≤ len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_src 0 = src ∧
    r_c.getD r_val 0 = partVal rem_n ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_one 0 = 1 ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv len (f - 1) r0 m := by
    refine ⟨rfl, by simp, le_rfl, by simp [r0, hlen], hBr0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne_of_ne rs r_val r_src _ (hrne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)), hr_s]
    · rw [getD_set_eq_of_lt rs r_val 0 (by omega)]; simp [partVal]
    · rw [getD_set_ne_of_ne rs r_val r_cnt _ (hrne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)), hr_c]
    · rw [getD_set_ne_of_ne rs r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)), hr_o]
    · intro j hjK; exact getD_set_ne_of_ne rs r_val j _ (fun h => hK_v (h ▸ hjK))
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progSub r_cnt r_cnt r_one)
      (.seq (progAdd r_a r_src r_cnt)
        (.seq (progReadMem r_b r_a)
          (.seq (progAdd r_val r_val r_val)
            (progAdd r_val r_val r_b))))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, hc_c, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hc_c], by rw [Nat.sub_zero] at hf_c; omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, hs_c, hv_c, hc_c, h1_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hc_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let bit_nat := if m.getD (src + n) false then 1 else 0
      -- s1: cnt := n
      let s1 := r_c.set r_cnt n
      have hst1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_sub hcnt hcnt hone hB_c, hc_c, h1_c]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hc_c] at this; omega)
      -- s2: a := src + n
      let s2 := s1.set r_a (src + n)
      have hst2 : evalRAMB R B (progAdd r_a r_src r_cnt) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        conv_lhs => rw [show f_c - 2 = (f_c - 3) + 1 by omega]
        rw [evalRAMB_add ha hsrc hcnt hBs1,
          getD_set_ne_of_ne r_c r_cnt r_src _ (hrne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)), hs_c,
          getD_set_eq_of_lt r_c r_cnt n (by omega)]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_a _ (by omega)
      -- s3: b := m[src + n]
      let s3 := s2.set r_b bit_nat
      have hst3 : evalRAMB R B (progReadMem r_b r_a) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        rw [evalRAMB_readMem hb ha hBs2, getD_set_eq_of_lt s1 r_a _ (by omega)]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_b _ (by dsimp only [bit_nat]; split_ifs <;> omega)
      -- Bound: 2 * partVal (n + 1) + bit_nat = partVal n < 2^(len - n) ≤ 2^len ≤ B
      have hpv_step : 2 * partVal (n + 1) + bit_nat = partVal n := by
        dsimp only [partVal, bit_nat]
        have hico : Finset.Ico n len = insert n (Finset.Ico (n + 1) len) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        split_ifs
        · rw [show j - n = (j - (n + 1)) + 1 by omega, pow_succ']
        · simp
      have hpv_lt : partVal n < 2 ^ len := by
        have h1 : partVal n < 2 ^ (len - n) := hornerBits_lt_two_pow m src len n (by omega)
        have h2 : 2 ^ (len - n) ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      -- s4: val := 2 * partVal (n + 1)
      let s4 := s3.set r_val (2 * partVal (n + 1))
      have hst4 : evalRAMB R B (progAdd r_val r_val r_val) (f_c - 4) i s3 m = some (f_c - 5, s4, m) := by
        conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
        rw [evalRAMB_add hval hval hval hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ r_b r_val _ (hrne ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_a r_val _ (hrne ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)),
          getD_set_ne_of_ne _ r_cnt r_val _ (hrne ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)), hv_c, two_mul]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_val _ (by omega)
      -- s5: val := partVal n
      let s5 := s4.set r_val (partVal n)
      have hst5 : evalRAMB R B (progAdd r_val r_val r_b) (f_c - 5) i s4 m = some (f_c - 6, s5, m) := by
        conv_lhs => rw [show f_c - 5 = (f_c - 6) + 1 by omega]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        have hlens3 : s3.length = R + 1 := by simp [s3, hlens2]
        rw [evalRAMB_add hval hval hb hBs4,
          getD_set_eq_of_lt s3 r_val _ (by omega),
          getD_set_ne_of_ne s3 r_val r_b _ (hrne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)),
          getD_set_eq_of_lt s2 r_b _ (by omega), hpv_step]
      have hBs5 : RegsBound R B s5 := regsBound_set hBs4 r_val _ (by omega)
      have hlen1 : s1.length = R + 1 := by simp [s1, hlen_c]
      have hlen2 : s2.length = R + 1 := by simp [s2, hlen1]
      have hlen3 : s3.length = R + 1 := by simp [s3, hlen2]
      have hlen4 : s4.length = R + 1 := by simp [s4, hlen3]
      refine ⟨f_c - 7, s5, m, ?_, ?_⟩
      · rw [show f_c - 6 = (f_c - 7) + 1 by omega] at hst5
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4 hst5)))
      · refine ⟨rfl, by omega, by omega, by simp [s5, hlen4], hBs5, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s5, s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_val r_src _ (hrne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_val r_src _ (hrne ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_b r_src _ (hrne ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_a r_src _ (hrne ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_cnt r_src _ (hrne ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)), hs_c]
        · exact getD_set_eq_of_lt s4 r_val _ (by omega)
        · dsimp only [s5, s4, s3, s2]
          rw [getD_set_ne_of_ne _ r_val r_cnt _ (hrne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_val r_cnt _ (hrne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_b r_cnt _ (hrne ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_a r_cnt _ (hrne ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)),
            getD_set_eq_of_lt r_c r_cnt n (by omega)]
        · dsimp only [s5, s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_val r_one _ (hrne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_b r_one _ (hrne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_a r_one _ (hrne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)),
            getD_set_ne_of_ne _ r_cnt r_one _ (hrne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)), h1_c]
        · intro j hjK
          dsimp only [s5, s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_val j _ (fun h => hK_v (h ▸ hjK)),
            getD_set_ne_of_ne _ r_val j _ (fun h => hK_v (h ▸ hjK)),
            getD_set_ne_of_ne _ r_b j _ (fun h => hK_b (h ▸ hjK)),
            getD_set_ne_of_ne _ r_a j _ (fun h => hK_a (h ▸ hjK)),
            getD_set_ne_of_ne _ r_cnt j _ (fun h => hK_c (h ▸ hjK)), hpres_c j hjK])
    len (f - 1) r0 m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hml, hfl, _, hlen_l, hBl, _, hval_l, _, _, hpres_l⟩⟩ := hloop
  cases hml; rw [Nat.sub_zero] at hfl
  refine ⟨fl, rl, evalRAMB_seq hst0 hwl, by omega, hlen_l, hBl, ?_, hpres_l⟩
  rw [hval_l]; dsimp only [partVal]
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j _ => by simp

end BitMemConvert

end Erdos78CZ16

end

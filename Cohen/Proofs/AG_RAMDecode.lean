module

public import AG_RAMBridge
public import AG_ExplicitColor

@[expose] public section


/-!
# AG_RAMDecode: Verified `evalRAMB` Arithmetic & Input-Decoding Primitives

Provides reusable, frame-preserving `evalRAMB` subroutines for `explicitAdj`:
1. `progPow`: computes `base ^ exp` in `O(exp)` fuel.
2. `progClog`: computes `(Nat.clog base x, base ^ Nat.clog base x)` in `O(Nat.clog base x)` fuel.
3. `bitEncode_listBool_length`: `(BitstringEncoding.bitEncode (l : List Bool)).length = 3 * l.length`.
4. `progDecodeDelimitLen`: scans `delimit payload ++ rest` from `pos`, returning `(pos + 2 * payload.length + 1, payload.length)` in `O(payload.length)` fuel.
5. `progDecodeLowBits`: reads `k` little-endian bits from `in[pos .. pos + k - 1]`, computing `v % 2^k` for `encodeNat v` in `O(k)` fuel.
-/

open scoped BigOperators
open Computability

namespace Erdos78CZ16

section ArithmeticSubroutines

/-- `progPow r_res r_base r_cnt r_one`: assumes `r_cnt = exp`, `r_base = base`, `r_one = 1`;
computes `r_res := base ^ exp` and sets `r_cnt := 0`. -/
def progPow (r_res r_base r_cnt r_one : ℕ) : RAMProg :=
  .seq (progConst r_res 1)
    (.whileNZ r_cnt (.seq (progMul r_res r_res r_base) (progSub r_cnt r_cnt r_one)))

theorem progPow_spec (R B r_res r_base r_cnt r_one : ℕ)
    (hres : r_res < R + 1) (hbase : r_base < R + 1)
    (hcnt : r_cnt < R + 1) (hone : r_one < R + 1)
    (h_rb : r_res ≠ r_base) (h_rc : r_res ≠ r_cnt) (h_ro : r_res ≠ r_one)
    (h_bc : r_base ≠ r_cnt) (h_co : r_cnt ≠ r_one)
    (Keep : ℕ → Prop) (hK_res : ¬ Keep r_res) (hK_cnt : ¬ Keep r_cnt)
    (base exp f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_pow : ∀ j ≤ exp, base ^ j ≤ B)
    (hr_base : rs.getD r_base 0 = base) (hr_cnt : rs.getD r_cnt 0 = exp)
    (hr_one : rs.getD r_one 0 = 1) (hf : 4 * exp + 2 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progPow r_res r_base r_cnt r_one) f i rs m = some (rem, rs', m) ∧
      f - (4 * exp + 2) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_res 0 = base ^ exp ∧
      rs'.getD r_cnt 0 = 0 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  have hB1 : 1 ≤ B := by simpa using hB_pow 0 (Nat.zero_le exp)
  have h1 : evalRAMB R B (progConst r_res 1) f i rs m = some (f - 1, rs.set r_res 1, m) := by
    cases f with
    | zero => omega
    | succ f => exact evalRAMB_const hres hB
  let rs0 := rs.set r_res 1
  have hlen0 : rs0.length = R + 1 := by simp [rs0, hlen]
  have hB0 : RegsBound R B rs0 := regsBound_set hB r_res 1 hB1
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_e f_c r_c m_c =>
    m_c = m ∧
    f_c = f - 1 - 4 * (exp - rem_e) ∧
    rem_e ≤ exp ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_base 0 = base ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_cnt 0 = rem_e ∧
    r_c.getD r_res 0 = base ^ (exp - rem_e) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv exp (f - 1) rs0 m := by
    refine ⟨rfl, by simp, le_rfl, hlen0, hB0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne_of_ne _ _ _ _ h_rb, hr_base]
    · rw [getD_set_ne_of_ne _ _ _ _ h_ro, hr_one]
    · rw [getD_set_ne_of_ne _ _ _ _ h_rc, hr_cnt]
    · rw [getD_set_eq_of_lt _ _ _ (by omega), Nat.sub_self, pow_zero]
    · intro j hjK; exact getD_set_ne_of_ne _ r_res j _ (fun h => hK_res (h ▸ hjK))
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt
    (.seq (progMul r_res r_res r_base) (progSub r_cnt r_cnt r_one)) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, hcnt_c, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt, hcnt_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, hb_c, ho_c, hcnt_c, hres_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hcnt, hcnt_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let r1 := r_c.set r_res (base ^ (exp - (n + 1)) * base)
      have hs1 : evalRAMB R B (progMul r_res r_res r_base) (f_c - 1) i r_c m =
          some (f_c - 2, r1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_mul hres hres hbase hB_c, hres_c, hb_c]
      have hpow_eq : base ^ (exp - (n + 1)) * base = base ^ (exp - n) := by
        rw [← pow_succ, show exp - (n + 1) + 1 = exp - n by omega]
      have hB1' : RegsBound R B r1 := regsBound_set hB_c r_res _ (by rw [hpow_eq]; exact hB_pow _ (by omega))
      let r2 := r1.set r_cnt n
      have hs2 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 2) i r1 m =
          some (f_c - 3, r2, m) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_sub hcnt hcnt hone hB1']
        dsimp only [r1, r2]
        rw [getD_set_ne_of_ne _ _ _ _ h_rc, getD_set_ne_of_ne _ _ _ _ h_ro, hcnt_c, ho_c]; rfl
      have hB2' : RegsBound R B r2 := regsBound_set hB1' r_cnt n (by
        have := hB_c ⟨r_cnt, hcnt⟩; rw [hcnt_c] at this; omega)
      refine ⟨f_c - 4, r2, m, ?_, ?_⟩
      · rw [show f_c - 3 = (f_c - 4) + 1 by omega] at hs2
        exact evalRAMB_seq hs1 hs2
      · have hlen1 : r1.length = R + 1 := by simp [r1, hlen_c]
        refine ⟨rfl, by omega, by omega, by simp [r2, hlen1], hB2', ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [r2, r1]
          rw [getD_set_ne_of_ne _ _ _ _ h_bc.symm, getD_set_ne_of_ne _ _ _ _ h_rb, hb_c]
        · dsimp only [r2, r1]
          rw [getD_set_ne_of_ne _ _ _ _ h_co, getD_set_ne_of_ne _ _ _ _ h_ro, ho_c]
        · exact getD_set_eq_of_lt r1 r_cnt n (by omega)
        · dsimp only [r2, r1]
          rw [getD_set_ne_of_ne _ _ _ _ h_rc.symm, getD_set_eq_of_lt r_c r_res _ (by omega), hpow_eq]
        · intro j hjK
          dsimp only [r2, r1]
          rw [getD_set_ne_of_ne _ r_cnt j _ (fun h => hK_cnt (h ▸ hjK)),
            getD_set_ne_of_ne _ r_res j _ (fun h => hK_res (h ▸ hjK)), hpres_c j hjK])
    exp (f - 1) rs0 m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', hf_end, _, hlen', hB', _, _, hcnt', hres', hpres'⟩⟩ := hloop
  cases hm'
  rw [Nat.sub_zero] at hf_end hres'
  exact ⟨k', r', evalRAMB_seq h1 hwl, by omega, hlen', hB', hres', hcnt', hpres'⟩

/-- `progClog r_e r_p r_base r_x r_flag r_one`: assumes `r_base = b ≥ 2`, `r_x = x`, `r_one = 1`;
computes `r_e := Nat.clog b x` and `r_p := b ^ Nat.clog b x`! -/
def progClog (r_e r_p r_base r_x r_flag r_one : ℕ) : RAMProg :=
  .seq (progConst r_e 0)
    (.seq (progConst r_p 1)
      (.seq (progLe r_flag r_x r_p)
        (.seq (progSub r_flag r_one r_flag)
          (.whileNZ r_flag
            (.seq (progMul r_p r_p r_base)
              (.seq (progAdd r_e r_e r_one)
                (.seq (progLe r_flag r_x r_p)
                  (progSub r_flag r_one r_flag))))))))

theorem progClog_spec (R B r_e r_p r_base r_x r_flag r_one : ℕ)
    (he : r_e < R + 1) (hp : r_p < R + 1) (hb : r_base < R + 1)
    (hx : r_x < R + 1) (hfl : r_flag < R + 1) (ho : r_one < R + 1)
    (h_ep : r_e ≠ r_p) (h_eb : r_e ≠ r_base) (h_ex : r_e ≠ r_x) (h_ef : r_e ≠ r_flag) (h_eo : r_e ≠ r_one)
    (h_pb : r_p ≠ r_base) (h_px : r_p ≠ r_x) (h_pf : r_p ≠ r_flag) (h_po : r_p ≠ r_one)
    (h_bf : r_base ≠ r_flag) (h_xf : r_x ≠ r_flag) (h_fo : r_flag ≠ r_one)
    (Keep : ℕ → Prop) (hK_e : ¬ Keep r_e) (hK_p : ¬ Keep r_p) (hK_f : ¬ Keep r_flag)
    (base x f : ℕ) (hbase : 2 ≤ base) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_clog : Nat.clog base x ≤ B) (hB_pow : base ^ Nat.clog base x ≤ B)
    (hr_base : rs.getD r_base 0 = base) (hr_x : rs.getD r_x 0 = x) (hr_one : rs.getD r_one 0 = 1)
    (hf : 6 * Nat.clog base x + 5 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progClog r_e r_p r_base r_x r_flag r_one) f i rs m = some (rem, rs', m) ∧
      f - (6 * Nat.clog base x + 5) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_e 0 = Nat.clog base x ∧
      rs'.getD r_p 0 = base ^ Nat.clog base x ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  let E := Nat.clog base x
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow E base (by omega)) hB_pow
  -- Init: r_e := 0, r_p := 1, r_flag := 1 - (x ≤ 1)
  let r1 := rs.set r_e 0
  have hs1 : evalRAMB R B (progConst r_e 0) f i rs m = some (f - 1, r1, m) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f by omega)]
    exact evalRAMB_const he hB
  have hB1' : RegsBound R B r1 := regsBound_set hB r_e 0 (Nat.zero_le _)
  let r2 := r1.set r_p 1
  have hs2 : evalRAMB R B (progConst r_p 1) (f - 1) i r1 m = some (f - 2, r2, m) := by
    rw [show f - 1 = (f - 2) + 1 by omega]; exact evalRAMB_const hp hB1'
  have hB2' : RegsBound R B r2 := regsBound_set hB1' r_p 1 hB1
  let r3 := r2.set r_flag (if x ≤ 1 then 1 else 0)
  have hs3 : evalRAMB R B (progLe r_flag r_x r_p) (f - 2) i r2 m = some (f - 3, r3, m) := by
    rw [show f - 2 = (f - 3) + 1 by omega, evalRAMB_le hfl hx hp hB2']
    have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
    dsimp only [r3, r2, r1]
    rw [getD_set_ne_of_ne _ _ _ _ h_px, getD_set_ne_of_ne _ _ _ _ h_ex, hr_x,
      getD_set_eq_of_lt r1 r_p 1 (by omega)]
  have hB3' : RegsBound R B r3 := regsBound_set hB2' r_flag _ (by split_ifs <;> omega)
  let r4 := r3.set r_flag (if x ≤ 1 then 0 else 1)
  have hs4 : evalRAMB R B (progSub r_flag r_one r_flag) (f - 3) i r3 m = some (f - 4, r4, m) := by
    rw [show f - 3 = (f - 4) + 1 by omega, evalRAMB_sub hfl ho hfl hB3']
    have hlen2 : r2.length = R + 1 := by simp [r2, r1, hlen]
    dsimp only [r4, r3, r2, r1]
    rw [getD_set_ne_of_ne _ _ _ _ h_fo, getD_set_ne_of_ne _ _ _ _ h_po,
      getD_set_ne_of_ne _ _ _ _ h_eo, hr_one, getD_set_eq_of_lt r2 r_flag _ (by omega)]
    congr 2; split_ifs <;> rfl
  have hB4' : RegsBound R B r4 := regsBound_set hB3' r_flag _ (by split_ifs <;> omega)
  -- Loop invariant parameterized by remaining iterations `rem_e = E - cur_e`
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_e f_c r_c m_c =>
    m_c = m ∧
    f_c = f - 4 - 6 * (E - rem_e) ∧
    rem_e ≤ E ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_base 0 = base ∧
    r_c.getD r_x 0 = x ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_e 0 = E - rem_e ∧
    r_c.getD r_p 0 = base ^ (E - rem_e) ∧
    r_c.getD r_flag 0 = (if rem_e = 0 then 0 else 1) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have h_le_iff : ∀ k, k ≤ E → (x ≤ base ^ k ↔ k = E) := by
    intro k hk
    constructor
    · intro hxk
      have hle : E ≤ k := (Nat.clog_le_iff_le_pow (by omega : 1 < base)).mpr hxk
      omega
    · rintro rfl; exact Nat.le_pow_clog (by omega : 1 < base) x
  have hInv0 : Inv E (f - 4) r4 m := by
    have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
    have hlen2 : r2.length = R + 1 := by simp [r2, hlen1]
    have hlen3 : r3.length = R + 1 := by simp [r3, hlen2]
    refine ⟨rfl, by simp, le_rfl, by simp [r4, hlen3], hB4', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_bf.symm, getD_set_ne_of_ne _ _ _ _ h_bf.symm,
        getD_set_ne_of_ne _ _ _ _ h_pb, getD_set_ne_of_ne _ _ _ _ h_eb, hr_base]
    · dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_xf.symm, getD_set_ne_of_ne _ _ _ _ h_xf.symm,
        getD_set_ne_of_ne _ _ _ _ h_px, getD_set_ne_of_ne _ _ _ _ h_ex, hr_x]
    · dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_fo, getD_set_ne_of_ne _ _ _ _ h_fo,
        getD_set_ne_of_ne _ _ _ _ h_po, getD_set_ne_of_ne _ _ _ _ h_eo, hr_one]
    · dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_ef.symm, getD_set_ne_of_ne _ _ _ _ h_ef.symm,
        getD_set_ne_of_ne _ _ _ _ h_ep.symm, getD_set_eq_of_lt rs r_e 0 (by omega), Nat.sub_self]
    · dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_pf.symm, getD_set_ne_of_ne _ _ _ _ h_pf.symm,
        getD_set_eq_of_lt r1 r_p 1 (by omega), Nat.sub_self, pow_zero]
    · rw [getD_set_eq_of_lt r3 r_flag _ (by omega)]
      have h0 := h_le_iff 0 (Nat.zero_le E)
      rw [pow_zero] at h0
      by_cases hE0 : E = 0
      · rw [if_pos hE0, if_pos (h0.mpr hE0.symm)]
      · rw [if_neg hE0, if_neg (fun h => hE0 (h0.mp h).symm)]
    · intro j hjK
      dsimp only [r4, r3, r2, r1]
      rw [getD_set_ne_of_ne _ r_flag j _ (fun h => hK_f (h ▸ hjK)),
        getD_set_ne_of_ne _ r_flag j _ (fun h => hK_f (h ▸ hjK)),
        getD_set_ne_of_ne _ r_p j _ (fun h => hK_p (h ▸ hjK)),
        getD_set_ne_of_ne _ r_e j _ (fun h => hK_e (h ▸ hjK))]
  have hloop := evalRAMB_whileNZ_bounded R B r_flag
    (.seq (progMul r_p r_p r_base)
      (.seq (progAdd r_e r_e r_one)
        (.seq (progLe r_flag r_x r_p)
          (progSub r_flag r_one r_flag)))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, _, _, _, hfl_c, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hfl, hfl_c]; simp, by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, hb_c, hx_c, ho_c, he_c, hp_c, hfl_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_flag % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hfl, hfl_c]; simp
      refine ⟨hne, by omega, ?_⟩
      have hpow_step : base ^ (E - (n + 1)) * base = base ^ (E - n) := by
        rw [← pow_succ, show E - (n + 1) + 1 = E - n by omega]
      have hpow_le : base ^ (E - n) ≤ B :=
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le E n)).trans hB_pow
      -- b1: r_p := r_p * base
      let s1 := r_c.set r_p (base ^ (E - n))
      have hst1 : evalRAMB R B (progMul r_p r_p r_base) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_mul hp hp hb hB_c, hp_c, hb_c, hpow_step]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_p _ hpow_le
      -- b2: r_e := r_e + 1
      let s2 := s1.set r_e (E - n)
      have hst2 : evalRAMB R B (progAdd r_e r_e r_one) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add he he ho hBs1]
        dsimp only [s1, s2]
        rw [getD_set_ne_of_ne _ _ _ _ h_ep.symm, getD_set_ne_of_ne _ _ _ _ h_po, he_c, ho_c,
          show E - (n + 1) + 1 = E - n by omega]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_e _ ((Nat.sub_le E n).trans hB_clog)
      -- b3: r_flag := (x ≤ base ^ (E - n))
      let s3 := s2.set r_flag (if x ≤ base ^ (E - n) then 1 else 0)
      have hst3 : evalRAMB R B (progLe r_flag r_x r_p) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_le hfl hx hp hBs2]
        have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ _ _ _ h_ex, getD_set_ne_of_ne _ _ _ _ h_px, hx_c,
          getD_set_ne_of_ne _ _ _ _ h_ep, getD_set_eq_of_lt r_c r_p _ (by omega)]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_flag _ (by split_ifs <;> omega)
      -- b4: r_flag := 1 - r_flag
      let s4 := s3.set r_flag (if n = 0 then 0 else 1)
      have hst4 : evalRAMB R B (progSub r_flag r_one r_flag) (f_c - 4) i s3 m = some (f_c - 5, s4, m) := by
        rw [show f_c - 4 = (f_c - 5) + 1 by omega, evalRAMB_sub hfl ho hfl hBs3]
        have hlens2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ _ _ _ h_fo, getD_set_ne_of_ne _ _ _ _ h_eo,
          getD_set_ne_of_ne _ _ _ _ h_po, ho_c, getD_set_eq_of_lt s2 r_flag _ (by omega)]
        congr 2
        have hiff := h_le_iff (E - n) (Nat.sub_le E n)
        by_cases hn0 : n = 0
        · rw [if_pos hn0, if_pos (hiff.mpr (by omega))]
        · rw [if_neg hn0, if_neg (fun h => hn0 (by have := hiff.mp h; omega))]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 r_flag _ (by split_ifs <;> omega)
      refine ⟨f_c - 6, s4, m, ?_, ?_⟩
      · rw [show f_c - 5 = (f_c - 6) + 1 by omega] at hst4
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 hst4))
      · have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        have hlens2 : s2.length = R + 1 := by simp [s2, hlens1]
        have hlens3 : s3.length = R + 1 := by simp [s3, hlens2]
        refine ⟨rfl, by omega, by omega, by simp [s4, hlens3], hBs4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_bf.symm, getD_set_ne_of_ne _ _ _ _ h_bf.symm,
            getD_set_ne_of_ne _ _ _ _ h_eb, getD_set_ne_of_ne _ _ _ _ h_pb, hb_c]
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_xf.symm, getD_set_ne_of_ne _ _ _ _ h_xf.symm,
            getD_set_ne_of_ne _ _ _ _ h_ex, getD_set_ne_of_ne _ _ _ _ h_px, hx_c]
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_fo, getD_set_ne_of_ne _ _ _ _ h_fo,
            getD_set_ne_of_ne _ _ _ _ h_eo, getD_set_ne_of_ne _ _ _ _ h_po, ho_c]
        · dsimp only [s4, s3, s2]
          rw [getD_set_ne_of_ne _ _ _ _ h_ef.symm, getD_set_ne_of_ne _ _ _ _ h_ef.symm,
            getD_set_eq_of_lt s1 r_e _ (by omega)]
        · dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_pf.symm, getD_set_ne_of_ne _ _ _ _ h_pf.symm,
            getD_set_ne_of_ne _ _ _ _ h_ep, getD_set_eq_of_lt r_c r_p _ (by omega)]
        · exact getD_set_eq_of_lt s3 r_flag _ (by omega)
        · intro j hjK
          dsimp only [s4, s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_flag j _ (fun h => hK_f (h ▸ hjK)),
            getD_set_ne_of_ne _ r_flag j _ (fun h => hK_f (h ▸ hjK)),
            getD_set_ne_of_ne _ r_e j _ (fun h => hK_e (h ▸ hjK)),
            getD_set_ne_of_ne _ r_p j _ (fun h => hK_p (h ▸ hjK)), hpres_c j hjK])
    E (f - 4) r4 m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', hf_end, _, hlen', hB', _, _, _, he', hp', _, hpres'⟩⟩ := hloop
  cases hm'
  rw [Nat.sub_zero] at hf_end he' hp'
  exact ⟨k', r', evalRAMB_seq hs1 (evalRAMB_seq hs2 (evalRAMB_seq hs3 (evalRAMB_seq hs4 hwl))),
    by omega, hlen', hB', he', hp', hpres'⟩

end ArithmeticSubroutines

section InputDecoding

/-- Exact bit-length of `BitstringEncoding.bitEncode (l : List Bool)`: `3 * l.length`. -/
lemma bitEncode_listBool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, BitstringEncoding.length_delimit, List.length_singleton, ih]
    omega

/-- `delimit payload` at even offset `2 * j` (`j < payload.length`) is `true`, and at `2 * payload.length` is `false`. -/
lemma delimit_getD_even (payload rest : List Bool) :
    (∀ j < payload.length, (BitstringEncoding.delimit payload ++ rest).getD (2 * j) false = true) ∧
    (BitstringEncoding.delimit payload ++ rest).getD (2 * payload.length) false = false := by
  induction payload with
  | nil =>
    refine ⟨fun j hj => by simp at hj, ?_⟩
    simp [BitstringEncoding.delimit]
  | cons b t ih =>
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => simp [BitstringEncoding.delimit]
      | succ j' =>
        have h1 : 2 * (j' + 1) = 2 * j' + 2 := by ring
        rw [h1]
        simpa [BitstringEncoding.delimit] using ih.1 j' (by simp at hj; omega)
    · have h1 : 2 * (b :: t).length = 2 * t.length + 2 := by simp; omega
      rw [h1]
      simp only [BitstringEncoding.delimit, List.cons_append]
      exact ih.2

/-- `progDecodeDelimitLen r_pos r_len r_bit r_two r_one`:
Given `i` containing `delimit payload ++ rest` starting at `r_pos = pos₀`, scans until the
terminating `false`, returning `r_len = payload.length` and `r_pos = pos₀ + 2 * payload.length + 1`! -/
def progDecodeDelimitLen (r_pos r_len r_bit r_two r_one : ℕ) : RAMProg :=
  .seq (progConst r_len 0)
    (.seq (progReadIn r_bit r_pos)
      (.seq (.whileNZ r_bit
        (.seq (progAdd r_pos r_pos r_two)
          (.seq (progAdd r_len r_len r_one)
            (progReadIn r_bit r_pos))))
        (progAdd r_pos r_pos r_one)))

theorem progDecodeDelimitLen_spec (R B r_pos r_len r_bit r_two r_one : ℕ)
    (hpos : r_pos < R + 1) (hlen_r : r_len < R + 1) (hbit : r_bit < R + 1)
    (htwo : r_two < R + 1) (hone : r_one < R + 1)
    (h_pl : r_pos ≠ r_len) (h_pb : r_pos ≠ r_bit) (h_pt : r_pos ≠ r_two) (h_po : r_pos ≠ r_one)
    (h_lb : r_len ≠ r_bit) (h_lt : r_len ≠ r_two) (h_lo : r_len ≠ r_one)
    (h_bt : r_bit ≠ r_two) (h_bo : r_bit ≠ r_one)
    (Keep : ℕ → Prop) (hK_p : ¬ Keep r_pos) (hK_l : ¬ Keep r_len) (hK_b : ¬ Keep r_bit)
    (pre payload rest : List Bool) (f : ℕ) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_pos : pre.length + 2 * payload.length + 1 ≤ B)
    (hr_pos : rs.getD r_pos 0 = pre.length)
    (hr_two : rs.getD r_two 0 = 2) (hr_one : rs.getD r_one 0 = 1)
    (hf : 5 * payload.length + 4 ≤ f) :
    let i := pre ++ BitstringEncoding.delimit payload ++ rest
    ∃ rem rs',
      evalRAMB R B (progDecodeDelimitLen r_pos r_len r_bit r_two r_one) f i rs m = some (rem, rs', m) ∧
      f - (5 * payload.length + 4) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_pos 0 = pre.length + 2 * payload.length + 1 ∧
      rs'.getD r_len 0 = payload.length ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  intro i
  have hi_eq : i = pre ++ (BitstringEncoding.delimit payload ++ rest) := by
    simp [i, List.append_assoc]
  have hi_getD : ∀ k, i.getD (pre.length + k) false =
      (BitstringEncoding.delimit payload ++ rest).getD k false := by
    intro k
    rw [hi_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hdel := delimit_getD_even payload rest
  have hB1 : 1 ≤ B := by omega
  let r1 := rs.set r_len 0
  have hs1 : evalRAMB R B (progConst r_len 0) f i rs m = some (f - 1, r1, m) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f by omega)]
    exact evalRAMB_const hlen_r hB
  have hB1' : RegsBound R B r1 := regsBound_set hB r_len 0 (Nat.zero_le _)
  let r2 := r1.set r_bit (if payload.length = 0 then 0 else 1)
  have hs2 : evalRAMB R B (progReadIn r_bit r_pos) (f - 1) i r1 m = some (f - 2, r2, m) := by
    rw [show f - 1 = (f - 2) + 1 by omega, evalRAMB_readIn hbit hpos hB1']
    dsimp only [r2, r1]
    rw [getD_set_ne_of_ne _ _ _ _ h_pl.symm, hr_pos]
    have h0 := hi_getD 0
    rw [Nat.add_zero] at h0; rw [h0]
    by_cases hp0 : payload.length = 0
    · rw [if_pos hp0]
      have hfalse := hdel.2; rw [hp0, Nat.mul_zero] at hfalse; rw [hfalse]; rfl
    · rw [if_neg hp0]
      have htrue := hdel.1 0 (Nat.pos_of_ne_zero hp0); rw [Nat.mul_zero] at htrue; rw [htrue]; rfl
  have hB2' : RegsBound R B r2 := regsBound_set hB1' r_bit _ (by split_ifs <;> omega)
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_k f_c r_c m_c =>
    m_c = m ∧
    f_c = f - 2 - 5 * (payload.length - rem_k) ∧
    rem_k ≤ payload.length ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_two 0 = 2 ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_len 0 = payload.length - rem_k ∧
    r_c.getD r_pos 0 = pre.length + 2 * (payload.length - rem_k) ∧
    r_c.getD r_bit 0 = (if rem_k = 0 then 0 else 1) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv payload.length (f - 2) r2 m := by
    have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
    refine ⟨rfl, by simp, le_rfl, by simp [r2, hlen1], hB2', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ _ _ _ h_bt, getD_set_ne_of_ne _ _ _ _ h_lt, hr_two]
    · dsimp only [r2, r1]; rw [getD_set_ne_of_ne _ _ _ _ h_bo, getD_set_ne_of_ne _ _ _ _ h_lo, hr_one]
    · dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ _ _ _ h_lb.symm, getD_set_eq_of_lt rs r_len 0 (by omega), Nat.sub_self]
    · dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ r_bit r_pos _ h_pb.symm, getD_set_ne_of_ne _ r_len r_pos _ h_pl.symm,
        hr_pos, Nat.sub_self]
      simp
    · exact getD_set_eq_of_lt r1 r_bit _ (by omega)
    · intro j hjK
      dsimp only [r2, r1]
      rw [getD_set_ne_of_ne _ r_bit j _ (fun h => hK_b (h ▸ hjK)),
        getD_set_ne_of_ne _ r_len j _ (fun h => hK_l (h ▸ hjK))]
  have hloop := evalRAMB_whileNZ_bounded R B r_bit
    (.seq (progAdd r_pos r_pos r_two) (.seq (progAdd r_len r_len r_one) (progReadIn r_bit r_pos))) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, _, _, hbit_c, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hbit, hbit_c]; simp, by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, ht_c, ho_c, hl_c, hp_c, hbit_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_bit % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt hbit, hbit_c]; simp
      refine ⟨hne, by omega, ?_⟩
      let s1 := r_c.set r_pos (pre.length + 2 * (payload.length - n))
      have hst1 : evalRAMB R B (progAdd r_pos r_pos r_two) (f_c - 1) i r_c m = some (f_c - 2, s1, m) := by
        rw [show f_c - 1 = (f_c - 2) + 1 by omega, evalRAMB_add hpos hpos htwo hB_c, hp_c, ht_c,
          show pre.length + 2 * (payload.length - (n + 1)) + 2 = pre.length + 2 * (payload.length - n) by omega]
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c r_pos _ (by omega)
      let s2 := s1.set r_len (payload.length - n)
      have hst2 : evalRAMB R B (progAdd r_len r_len r_one) (f_c - 2) i s1 m = some (f_c - 3, s2, m) := by
        rw [show f_c - 2 = (f_c - 3) + 1 by omega, evalRAMB_add hlen_r hlen_r hone hBs1]
        dsimp only [s1, s2]
        rw [getD_set_ne_of_ne _ _ _ _ h_pl, getD_set_ne_of_ne _ _ _ _ h_po, hl_c, ho_c,
          show payload.length - (n + 1) + 1 = payload.length - n by omega]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 r_len _ (by omega)
      let s3 := s2.set r_bit (if n = 0 then 0 else 1)
      have hst3 : evalRAMB R B (progReadIn r_bit r_pos) (f_c - 3) i s2 m = some (f_c - 4, s3, m) := by
        rw [show f_c - 3 = (f_c - 4) + 1 by omega, evalRAMB_readIn hbit hpos hBs2]
        dsimp only [s3, s2, s1]
        rw [getD_set_ne_of_ne _ _ _ _ h_pl.symm, getD_set_eq_of_lt r_c r_pos _ (by omega), hi_getD]
        by_cases hn0 : n = 0
        · rw [if_pos hn0, hn0, Nat.sub_zero, hdel.2]; rfl
        · rw [if_neg hn0, hdel.1 (payload.length - n) (by omega)]; rfl
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 r_bit _ (by split_ifs <;> omega)
      refine ⟨f_c - 5, s3, m, ?_, ?_⟩
      · rw [show f_c - 4 = (f_c - 5) + 1 by omega] at hst3
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 hst3)
      · have hlens1 : s1.length = R + 1 := by simp [s1, hlen_c]
        have hlens2 : s2.length = R + 1 := by simp [s2, hlens1]
        refine ⟨rfl, by omega, by omega, by simp [s3, hlens2], hBs3, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_bt, getD_set_ne_of_ne _ _ _ _ h_lt,
            getD_set_ne_of_ne _ _ _ _ h_pt, ht_c]
        · dsimp only [s3, s2, s1]
          rw [getD_set_ne_of_ne _ _ _ _ h_bo, getD_set_ne_of_ne _ _ _ _ h_lo,
            getD_set_ne_of_ne _ _ _ _ h_po, ho_c]
        · dsimp only [s3, s2]
          rw [getD_set_ne_of_ne _ _ _ _ h_lb.symm, getD_set_eq_of_lt s1 r_len _ (by omega)]
        · dsimp only [s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_bit r_pos _ h_pb.symm, getD_set_ne_of_ne _ r_len r_pos _ h_pl.symm,
            getD_set_eq_of_lt r_c r_pos _ (by omega)]
        · exact getD_set_eq_of_lt s2 r_bit _ (by omega)
        · intro j hjK
          dsimp only [s3, s2, s1]
          rw [getD_set_ne_of_ne _ r_bit j _ (fun h => hK_b (h ▸ hjK)),
            getD_set_ne_of_ne _ r_len j _ (fun h => hK_l (h ▸ hjK)),
            getD_set_ne_of_ne _ r_pos j _ (fun h => hK_p (h ▸ hjK)), hpres_c j hjK])
    payload.length (f - 2) r2 m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', hf_end, _, hlen', hB', _, ho', hl', hp', _, hpres'⟩⟩ := hloop
  cases hm'
  rw [Nat.sub_zero] at hf_end hl' hp'
  -- Final step: r_pos := r_pos + 1
  let rf := r'.set r_pos (pre.length + 2 * payload.length + 1)
  have hs_end : evalRAMB R B (progAdd r_pos r_pos r_one) k' i r' m = some (k' - 1, rf, m) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k' by omega)]
    rw [evalRAMB_add hpos hpos hone hB', hp', ho']
  have hBf : RegsBound R B rf := regsBound_set hB' r_pos _ hB_pos
  refine ⟨k' - 1, rf, evalRAMB_seq hs1 (evalRAMB_seq hs2 (evalRAMB_seq hwl hs_end)),
    by omega, by simp [rf, hlen'], hBf, getD_set_eq_of_lt r' r_pos _ (by omega), ?_, ?_⟩
  · dsimp only [rf]; rw [getD_set_ne_of_ne _ _ _ _ h_pl, hl']
  · intro j hjK
    dsimp only [rf]; rw [getD_set_ne_of_ne _ r_pos j _ (fun h => hK_p (h ▸ hjK)), hpres' j hjK]

end InputDecoding

end Erdos78CZ16

end

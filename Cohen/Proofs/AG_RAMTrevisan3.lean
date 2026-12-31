module

public import AG_RAMTrevisan2

@[expose] public section


/-!
# AG_RAMTrevisan3: Complete Verified `progTrevisanBitExt` (Covers `explicitW`, `explicitV`, `explicitQ`, `explicitG`)

Wraps `progWriteBits`, `progTrevisanGather`, `progHornerEval`, and `progMemDot` into a single
verified `evalRAMB` subroutine `progTrevisanBitExt` that computes
`explicitTrevisanBitExt i w m_out hw hd hm s x` into bit-memory `[out_base .. out_base + m_out - 1]`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section TrevisanBitExt

/-- Algebraic characterization of bit `j` of `explicitTrevisanBitExt`:
it is literally `binDotBool (bitsToBinFieldEquiv i).symm (fieldPolyEval (eX x) a) b`
where `(a, b) = splitRSHIdx i (fun r => (natToBitsEquiv _ s) (S j r))`. -/
lemma explicitTrevisanBitExt_testBit (i w m_out : ℕ) (hw : 0 < w) (hd : 2 * 3 ^ i ∣ w)
    (hm : m_out ≤ (2 ^ (2 * 3 ^ designIndex (2 * 3 ^ i))) ^ (32 + 1))
    (s : Fin (2 ^ seedWidth (2 * 3 ^ i))) (x : Fin (2 ^ w)) (j : Fin m_out) :
    (explicitTrevisanBitExt i w m_out hw hd hm s x).val.testBit j.val =
      let D := w / (2 * 3 ^ i) - 1
      let hD_eq : w = (D + 1) * (2 * 3 ^ i) := by
        have hdiv := Nat.div_mul_cancel hd
        have hq_pos : 0 < w / (2 * 3 ^ i) := by
          rcases hd with ⟨q, hq⟩
          have hpos : 0 < 2 * 3 ^ i := by positivity
          rw [hq, Nat.mul_div_cancel_left _ hpos]
          cases q with
          | zero => simp at hq; omega
          | succ _ => exact Nat.succ_pos _
        dsimp only [D]; rw [Nat.sub_add_cancel hq_pos, hdiv]
      let eS := natToBitsEquiv (seedWidth (2 * 3 ^ i))
      let eX := (finPow2Cast hD_eq).trans (finPow2BinFieldVecEquiv i (D + 1))
      let S := trevisanDesignBinField (designIndex (2 * 3 ^ i)) 32 m_out _ (design_lower _) hm
      rshCode i D (eX x) (splitRSHIdx i (fun r => eS s (S j r))) := by
  unfold explicitTrevisanBitExt
  dsimp only
  rw [Nat.testBit_eq_decide_div_mod_eq, ← finPow2BoolEquiv_apply m_out _ j, Equiv.apply_symm_apply]
  rfl

/-- `progTrevisanBitExt`: computes `explicitTrevisanBitExt` into `[out_base .. out_base + m_out - 1]`.
Register contract (`R ≥ 48`, `r3 = 1`, `r21 = 2`, `r28 = 0`, `0..17` untouched):
- Preserved inputs (`18..27`, `40..43`):
  `r18 = s_base`, `r19 = rsh_base`, `r20 = coeff_base`,
  `r22 = scr`, `r23 = scr + 2*h_d`, `r24 = scr + 4*h_d`, `r25 = scr + 6*h_d`,
  `r26 = h_d = 3^k_des`, `r27 = q = 2^(2*h_d)`,
  `r40 = x_base`, `r41 = out_base`, `r42 = h_f = 3^i`, `r43 = D + 1`.
- Counter: `r44` starts at `m_out`, ends at `0`.
- Scratch (`29..39`, `45..47`). -/
def progTrevisanBitExt : RAMProg :=
  .whileNZ 44
    (.seq (progSub 44 44 3)
      -- 1. Write out_idx (r44) into coeff_base (r20) of width 66 * h_d
      (.seq (progAdd 31 20 28)
        (.seq (progAdd 38 44 28)
          (.seq (progConst 30 66)
            (.seq (progMul 33 30 26)
              (.seq (progWriteBits 31 38 33 34 21 3)
                -- 2. Gather 4 * h_f seed bits into rsh_base (r19)
                (.seq (progAdd 29 42 42)
                  (.seq (progAdd 29 29 29)
                    (.seq progTrevisanGather
                      -- 3. Evaluate fieldPolyEval (eX x) a -> scr (r22), using prod=scr+2*h_f (r45), tmp=scr+4*h_f (r46)
                      (.seq (progAdd 33 42 42)
                        (.seq (progAdd 45 22 33)
                          (.seq (progAdd 46 45 33)
                            (.seq (progAdd 30 43 28)
                              (.seq (progHornerEval 22 40 19 45 46 42 30 31 32 33 34 35 36 37 28 3 21)
                                -- 4. Dot product of eval (scr) with b (rsh_base + 2*h_f) of width 2*h_f -> r38
                                (.seq (progAdd 33 42 42)
                                  (.seq (progAdd 45 19 33)
                                    (.seq (progMemDot 38 22 45 33 34 35 21 3)
                                      -- 5. Write r38 into out_base + out_idx
                                      (.seq (progAdd 39 41 44)
                                        (progWriteMem 39 38)))))))))))))))))))

/-- Per-output-bit fuel bound for `progTrevisanBitExt`. -/
def trevStepFuel (h_f h_d D1 : ℕ) : ℕ :=
  4 * h_f * gatherStepFuel h_d + D1 * (72 * h_f * h_f + 108 * h_f + 22) + 462 * h_d + 34 * h_f + 30

/-- Helper: `rshCode` evaluated on `(a, b) = splitRSHIdx i_f v` equals the mod-2 inner product
of `bits(fieldPolyEval y a)` and `bits(b)`. -/
lemma rshCode_eq_dot_nat (i_f D : ℕ) (y : Fin (D + 1) → BinField i_f)
    (v : Fin (2 * (2 * 3 ^ i_f)) → ZMod 2) :
    (if rshCode i_f D y (splitRSHIdx i_f v) then 1 else 0) =
      (∑ j : Fin (2 * 3 ^ i_f),
        (if binFieldBit i_f (fieldPolyEval y (splitRSHIdx i_f v).1) j then 1 else 0) *
        (if zmod2BoolEquiv (v ⟨2 * 3 ^ i_f + j.val, by omega⟩) then 1 else 0)) % 2 := by
  unfold rshCode
  rw [binDotBool_eq_nat]
  rfl

/-- Helper: `splitRSHIdx i_f v` first component `a` has bits `v[0 .. 2*3^i_f - 1]`. -/
lemma splitRSHIdx_fst_bit (i_f : ℕ) (v : Fin (2 * (2 * 3 ^ i_f)) → ZMod 2) (j : Fin (2 * 3 ^ i_f)) :
    binFieldBit i_f (splitRSHIdx i_f v).1 j = zmod2BoolEquiv (v ⟨j.val, by omega⟩) := by
  unfold binFieldBit splitRSHIdx
  dsimp only
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
theorem progTrevisanBitExt_spec
    (R B i_f w_bits m_out f : ℕ)
    (hR : 46 ≤ R)
    (hw : 0 < w_bits) (hd : 2 * 3 ^ i_f ∣ w_bits)
    (hm : m_out ≤ (2 ^ (2 * 3 ^ designIndex (2 * 3 ^ i_f))) ^ (32 + 1))
    (s : Fin (2 ^ seedWidth (2 * 3 ^ i_f))) (x : Fin (2 ^ w_bits))
    (s_base x_base out_base rsh_base coeff_base scr let_scrLen : ℕ)
    (hscr_len : max (8 * 3 ^ designIndex (2 * 3 ^ i_f)) (6 * 3 ^ i_f) ≤ let_scrLen)
    -- Disjointness: the 4 written regions {out_base, rsh_base, coeff_base, scr} are pairwise disjoint
    -- and disjoint from the 2 read regions {s_base, x_base}
    (hdisj_or : out_base + m_out ≤ rsh_base ∨ rsh_base + 4 * 3 ^ i_f ≤ out_base)
    (hdisj_oc : out_base + m_out ≤ coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ out_base)
    (hdisj_ow : out_base + m_out ≤ scr ∨ scr + let_scrLen ≤ out_base)
    (hdisj_rc : rsh_base + 4 * 3 ^ i_f ≤ coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ rsh_base)
    (hdisj_rw : rsh_base + 4 * 3 ^ i_f ≤ scr ∨ scr + let_scrLen ≤ rsh_base)
    (hdisj_cw : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ scr ∨ scr + let_scrLen ≤ coeff_base)
    (hdisj_os : out_base + m_out ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ out_base)
    (hdisj_rs : rsh_base + 4 * 3 ^ i_f ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ rsh_base)
    (hdisj_cs : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ coeff_base)
    (hdisj_ws : scr + let_scrLen ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ scr)
    (hdisj_ox : out_base + m_out ≤ x_base ∨ x_base + w_bits ≤ out_base)
    (hdisj_rx : rsh_base + 4 * 3 ^ i_f ≤ x_base ∨ x_base + w_bits ≤ rsh_base)
    (hdisj_cx : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ x_base ∨ x_base + w_bits ≤ coeff_base)
    (hdisj_wx : scr + let_scrLen ≤ x_base ∨ x_base + w_bits ≤ scr)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : s_base + seedWidth (2 * 3 ^ i_f) ≤ B ∧
      x_base + w_bits ≤ B ∧
      out_base + m_out ≤ B ∧
      rsh_base + 4 * 3 ^ i_f ≤ B ∧
      coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ B ∧
      scr + let_scrLen ≤ B ∧
      max 66 (designSize (2 * 3 ^ i_f)) ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = s_base ∧ rs.getD 19 0 = rsh_base ∧ rs.getD 20 0 = coeff_base ∧
      rs.getD 22 0 = scr ∧ rs.getD 23 0 = scr + 2 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 24 0 = scr + 4 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 25 0 = scr + 6 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 26 0 = 3 ^ designIndex (2 * 3 ^ i_f) ∧ rs.getD 27 0 = designSize (2 * 3 ^ i_f) ∧
      rs.getD 40 0 = x_base ∧ rs.getD 41 0 = out_base ∧
      rs.getD 42 0 = 3 ^ i_f ∧ rs.getD 43 0 = w_bits / (2 * 3 ^ i_f) ∧
      rs.getD 44 0 = m_out)
    (hm_s : MemBits m s_base (seedWidth (2 * 3 ^ i_f)) s.val)
    (hm_x : MemBits m x_base w_bits x.val)
    (hf : m_out * trevStepFuel (3 ^ i_f) (3 ^ designIndex (2 * 3 ^ i_f)) (w_bits / (2 * 3 ^ i_f)) + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B progTrevisanBitExt f i rs m = some (rem, rs', m') ∧
      f - (m_out * trevStepFuel (3 ^ i_f) (3 ^ designIndex (2 * 3 ^ i_f)) (w_bits / (2 * 3 ^ i_f)) + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 29 ∨ (40 ≤ j ∧ j ≤ 43) ∨ 47 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBits m' out_base m_out (explicitTrevisanBitExt i_f w_bits m_out hw hd hm s x).val ∧
      (∀ addr, (addr < out_base ∨ out_base + m_out ≤ addr) →
               (addr < rsh_base ∨ rsh_base + 4 * 3 ^ i_f ≤ addr) →
               (addr < coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ addr) →
               (addr < scr ∨ scr + let_scrLen ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  revert s x i rs m hlen hB hB_all hr_in hm_s hm_x hf
  set h_f := 3 ^ i_f
  set k_des := designIndex (2 * h_f)
  set h_d := 3 ^ k_des
  set q := designSize (2 * h_f)
  set D1 := w_bits / (2 * h_f)
  set D := D1 - 1
  intro s x i rs m hlen hB hB_all hr_in hm_s hm_x hf
  change m_out * trevStepFuel h_f h_d D1 + 1 ≤ f at hf
  have hhf_pos : 0 < h_f := by positivity
  have hhd_pos : 0 < h_d := by positivity
  have hq_eq : q = 2 ^ (2 * h_d) := rfl
  have hD_eq : w_bits = (D + 1) * (2 * h_f) := by
    have hdiv := Nat.div_mul_cancel hd
    have hq_pos : 0 < D1 := by
      rcases hd with ⟨c, hc⟩
      have hpos : 0 < 2 * h_f := by positivity
      dsimp only [D1]; rw [hc, Nat.mul_div_cancel_left _ hpos]
      cases c with
      | zero => simp at hc; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D]; rw [Nat.sub_add_cancel hq_pos, hdiv]
  have hD1_eq : D + 1 = D1 := by
    have hpos : 0 < 2 * h_f := by positivity
    have hq_pos : 0 < D1 := by
      rcases hd with ⟨c, hc⟩
      dsimp only [D1]; rw [hc, Nat.mul_div_cancel_left _ hpos]
      cases c with
      | zero => simp at hc; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D]; exact Nat.sub_add_cancel hq_pos
  have hsw_eq : seedWidth (2 * h_f) = (4 * h_f) * q := by unfold seedWidth; ring
  have hblock : 4 * h_f ≤ 2 ^ (2 * h_d) := by
    have hdl := design_lower (2 * h_f)
    unfold designSize at hdl
    rw [show 4 * h_f = 2 * (2 * h_f) by ring]
    exact hdl
  rcases hB_all with ⟨hB_s, hB_x, hB_o, hB_r, hB_cb, hB_w, hB_q⟩
  change s_base + seedWidth (2 * h_f) ≤ B at hB_s
  change rsh_base + 4 * h_f ≤ B at hB_r
  change coeff_base + 66 * h_d ≤ B at hB_cb
  change max 66 q ≤ B at hB_q
  have hB66 : 66 ≤ B := le_trans (le_max_left _ _) hB_q
  have hBq : q ≤ B := le_trans (le_max_right _ _) hB_q
  have hscr_8 : 8 * h_d ≤ let_scrLen := le_trans (le_max_left (8 * h_d) (6 * h_f)) hscr_len
  have hscr_6 : 6 * h_f ≤ let_scrLen := le_trans (le_max_right (8 * h_d) (6 * h_f)) hscr_len
  rcases hr_in with ⟨hr3, hr21, hr28, hr18, hr19, hr20, hr22, hr23, hr24, hr25, hr26, hr27,
    hr40, hr41, hr42, hr43, hr44⟩
  change rs.getD 23 0 = scr + 2 * h_d at hr23
  change rs.getD 24 0 = scr + 4 * h_d at hr24
  change rs.getD 25 0 = scr + 6 * h_d at hr25
  change rs.getD 26 0 = h_d at hr26
  change rs.getD 27 0 = q at hr27
  change rs.getD 42 0 = h_f at hr42
  change rs.getD 43 0 = D1 at hr43
  let eS := natToBitsEquiv (seedWidth (2 * h_f))
  let eX := (finPow2Cast hD_eq).trans (finPow2BinFieldVecEquiv i_f (D + 1))
  let seedFn : Fin ((4 * h_f) * 2 ^ (2 * h_d)) → ZMod 2 :=
    fun p => eS s ⟨p.val, by rw [hsw_eq, hq_eq]; exact p.isLt⟩
  have hm_seed : ∀ p : Fin ((4 * h_f) * 2 ^ (2 * h_d)),
      m.getD (s_base + p.val) false = zmod2BoolEquiv (seedFn p) := by
    intro p
    have hlt : p.val < seedWidth (2 * h_f) := by rw [hsw_eq, hq_eq]; exact p.isLt
    rw [hm_s p.val hlt]
    dsimp only [seedFn, eS]
    have h := finPow2BoolEquiv_apply (seedWidth (2 * h_f)) s ⟨p.val, hlt⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
    rfl
  have hm_x_vec : ∀ j : Fin (D + 1), MemBinField m (x_base + j.val * (2 * h_f)) i_f (eX x j) := by
    intro j
    have hx' : MemBits m x_base ((D + 1) * (2 * h_f)) (finPow2Cast hD_eq x).val := by
      intro b hb; exact hm_x b (by omega)
    exact memBinFieldVec_of_memBits m x_base i_f (D + 1) (finPow2Cast hD_eq x) hx' j
  let stepF := trevStepFuel h_f h_d D1
  let KeepPres : ℕ → Prop := fun j => j < 29 ∨ (40 ≤ j ∧ j ≤ 43) ∨ 47 ≤ j
  let KeepLoop : ℕ → Prop := fun j => j < 29 ∨ (40 ≤ j ∧ j ≤ 44) ∨ 47 ≤ j
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f - stepF * (m_out - rem_n) ≤ f_c ∧
    rem_n ≤ m_out ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD 44 0 = rem_n ∧
    (∀ j, KeepPres j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ j : Fin m_out, rem_n ≤ j.val →
      m_c.getD (out_base + j.val) false = (explicitTrevisanBitExt i_f w_bits m_out hw hd hm s x).val.testBit j.val) ∧
    (∀ addr, (addr < out_base ∨ out_base + m_out ≤ addr) →
             (addr < rsh_base ∨ rsh_base + 4 * h_f ≤ addr) →
             (addr < coeff_base ∨ coeff_base + 66 * h_d ≤ addr) →
             (addr < scr ∨ scr + let_scrLen ≤ addr) →
             m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv m_out f rs m :=
    ⟨by simp, le_rfl, hlen, hB, hr44, fun _ _ => rfl, fun j hj => by omega, fun _ _ _ _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B 44
    (.seq (progSub 44 44 3)
      (.seq (progAdd 31 20 28)
        (.seq (progAdd 38 44 28)
          (.seq (progConst 30 66)
            (.seq (progMul 33 30 26)
              (.seq (progWriteBits 31 38 33 34 21 3)
                (.seq (progAdd 29 42 42)
                  (.seq (progAdd 29 29 29)
                    (.seq progTrevisanGather
                      (.seq (progAdd 33 42 42)
                        (.seq (progAdd 45 22 33)
                          (.seq (progAdd 46 45 33)
                            (.seq (progAdd 30 43 28)
                              (.seq (progHornerEval 22 40 19 45 46 42 30 31 32 33 34 35 36 37 28 3 21)
                                (.seq (progAdd 33 42 42)
                                  (.seq (progAdd 45 19 33)
                                    (.seq (progMemDot 38 22 45 33 34 35 21 3)
                                      (.seq (progAdd 39 41 44)
                                        (progWriteMem 39 38))))))))))))))))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, h44_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt (by omega), h44_c], by
        rw [Nat.sub_zero] at hf_c
        have : stepF * m_out = m_out * trevStepFuel h_f h_d D1 := mul_comm _ _
        omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, h44_c, hpres_c, hm_o_cur, hm_out⟩ => by
      have hne : r_c.getD (44 % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega), h44_c]; omega
      have hfc_ge : stepF + 1 ≤ f_c := by
        have hmul : stepF * (m_out - (n + 1)) + stepF ≤ stepF * m_out := by
          have : (m_out - (n + 1)) + 1 ≤ m_out := by omega
          calc stepF * (m_out - (n + 1)) + stepF
              = stepF * ((m_out - (n + 1)) + 1) := by ring
            _ ≤ stepF * m_out := Nat.mul_le_mul_left stepF this
        have : stepF * m_out = m_out * trevStepFuel h_f h_d D1 := mul_comm _ _
        omega
      have hfc_30 : 30 ≤ f_c := by dsimp only [stepF, trevStepFuel] at hfc_ge; omega
      refine ⟨hne, by omega, ?_⟩
      have hn_lt : n < m_out := by omega
      -- Step 1: r44 := n
      let s1 := r_c.set 44 n
      have hst1 : evalRAMB R B (progSub 44 44 3) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_sub (by omega) (by omega) (by omega) hB_c, h44_c,
          hpres_c 3 (by simp [KeepPres]), hr3]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c 44 n (by
        have := hB_c ⟨44, by omega⟩; rw [h44_c] at this; omega)
      -- Step 2: write n into coeff_base (66 * h_d bits)
      let s2 := s1.set 31 coeff_base
      have hst2 : evalRAMB R B (progAdd 31 20 28) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        conv_lhs => rw [show f_c - 2 = (f_c - 3) + 1 by omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBs1,
          getD_set_ne_of_ne r_c 44 20 _ (by decide), hpres_c 20 (by simp [KeepPres]), hr20,
          getD_set_ne_of_ne r_c 44 28 _ (by decide), hpres_c 28 (by simp [KeepPres]), hr28, add_zero]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 31 coeff_base (by omega)
      let s3 := s2.set 38 n
      have hst3 : evalRAMB R B (progAdd 38 44 28) (f_c - 3) i s2 m_c = some (f_c - 4, s3, m_c) := by
        conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBs2,
          getD_set_ne_of_ne s1 31 44 _ (by decide), getD_set_eq_of_lt r_c 44 n (by omega),
          getD_set_ne_of_ne s1 31 28 _ (by decide), getD_set_ne_of_ne r_c 44 28 _ (by decide),
          hpres_c 28 (by simp [KeepPres]), hr28, add_zero]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 38 n (by
        have := hBs1 ⟨44, by omega⟩; rw [getD_set_eq_of_lt r_c 44 n (by omega)] at this; exact this)
      let s4 := s3.set 30 66
      have hst4 : evalRAMB R B (progConst 30 66) (f_c - 4) i s3 m_c = some (f_c - 5, s4, m_c) := by
        conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
        exact evalRAMB_const (by omega) hBs3
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 30 66 hB66
      let s5 := s4.set 33 (66 * h_d)
      have hst5 : evalRAMB R B (progMul 33 30 26) (f_c - 5) i s4 m_c = some (f_c - 6, s5, m_c) := by
        conv_lhs => rw [show f_c - 5 = (f_c - 6) + 1 by omega]
        have hl3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
        dsimp only [s5, s4, s3, s2, s1]
        rw [evalRAMB_mul (by omega) (by omega) (by omega) hBs4,
          getD_set_eq_of_lt s3 30 66 (by omega),
          getD_set_ne_of_ne _ 30 26 _ (by decide), getD_set_ne_of_ne _ 38 26 _ (by decide),
          getD_set_ne_of_ne _ 31 26 _ (by decide), getD_set_ne_of_ne _ 44 26 _ (by decide),
          hpres_c 26 (by simp [KeepPres]), hr26]
      have hBs5 : RegsBound R B s5 := regsBound_set hBs4 33 (66 * h_d) (by omega)
      have hlen5 : s5.length = R + 1 := by simp [s5, s4, s3, s2, s1, hlen_c]
      have hpres5 : ∀ j, KeepLoop j → s5.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [s5, s4, s3, s2]
        rw [getD_set_ne_of_ne _ 33 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 30 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 38 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 31 j _ (by simp only [KeepLoop] at hj; omega)]
      obtain ⟨f6, r6, m6, hst6, hf6, hlen6, hB6, _, hpres6, hm6_c, hm6_o⟩ :=
        progWriteBits_spec R B 31 38 33 34 21 3
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by decide)
          KeepLoop ⟨by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop]⟩
          coeff_base n (66 * h_d) (f_c - 6) i s5 m_c hlen5 hBs5 hB_cb (by omega)
          ⟨by have hl1 : s1.length = R + 1 := by simp [s1, hlen_c]
              dsimp only [s5, s4, s3]
              rw [getD_set_ne_of_ne _ 33 31 _ (by decide), getD_set_ne_of_ne _ 30 31 _ (by decide),
                getD_set_ne_of_ne _ 38 31 _ (by decide), getD_set_eq_of_lt s1 31 _ (by omega)],
           by have hl2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
              dsimp only [s5, s4]
              rw [getD_set_ne_of_ne _ 33 38 _ (by decide), getD_set_ne_of_ne _ 30 38 _ (by decide),
                getD_set_eq_of_lt s2 38 _ (by omega)],
           by have hl4 : s4.length = R + 1 := by simp [s4, s3, s2, s1, hlen_c]
              exact getD_set_eq_of_lt s4 33 _ (by omega),
           by rw [hpres5 21 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 21 _ (by decide),
                hpres_c 21 (by simp [KeepPres]), hr21],
           by rw [hpres5 3 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 3 _ (by decide),
                hpres_c 3 (by simp [KeepPres]), hr3]⟩
          (by dsimp only [stepF, trevStepFuel] at hfc_ge; omega)
      -- Step 3: r29 := 4 * h_f, call progTrevisanGather
      let r7 := r6.set 29 (2 * h_f)
      have hst7 : evalRAMB R B (progAdd 29 42 42) f6 i r6 m6 = some (f6 - 1, r7, m6) := by
        conv_lhs => rw [show f6 = (f6 - 1) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB6,
          hpres6 42 (by simp [KeepLoop]), hpres5 42 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 42 _ (by decide), hpres_c 42 (by simp [KeepPres]), hr42]
        simp [r7, two_mul]
      have hBr7 : RegsBound R B r7 := regsBound_set hB6 29 (2 * h_f) (by omega)
      let r8 := r7.set 29 (4 * h_f)
      have hst8 : evalRAMB R B (progAdd 29 29 29) (f6 - 1) i r7 m6 = some (f6 - 2, r8, m6) := by
        conv_lhs => rw [show f6 - 1 = (f6 - 2) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr7, getD_set_eq_of_lt r6 29 _ (by omega)]
        dsimp only [r8]; congr 4; omega
      have hBr8 : RegsBound R B r8 := regsBound_set hBr7 29 (4 * h_f) (by omega)
      have hlen8 : r8.length = R + 1 := by simp [r8, r7, hlen6]
      have hpres8 : ∀ j, KeepLoop j → r8.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r8, r7]
        rw [getD_set_ne_of_ne _ 29 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 29 j _ (by simp only [KeepLoop] at hj; omega), hpres6 j hj, hpres5 j hj]
      have hm6_seed : ∀ p : Fin ((4 * h_f) * 2 ^ (2 * h_d)),
          m6.getD (s_base + p.val) false = zmod2BoolEquiv (seedFn p) := by
        intro p
        have hlt : p.val < seedWidth (2 * h_f) := by rw [hsw_eq, hq_eq]; exact p.isLt
        rw [hm6_o _ (disj_of_le hdisj_cs.symm p.val hlt),
          hm_out _ (disj_of_le hdisj_os.symm p.val hlt) (disj_of_le hdisj_rs.symm p.val hlt)
            (disj_of_le hdisj_cs.symm p.val hlt) (disj_of_le hdisj_ws.symm p.val hlt)]
        exact hm_seed p
      obtain ⟨f9, r9, m9, hst9, hf9, hlen9, hB9, hpres9, hm9_rsh, hm9_o⟩ :=
        progTrevisanGather_spec R B k_des m_out (4 * h_f) (f6 - 2) (by omega) hblock hm ⟨n, hn_lt⟩
          s_base rsh_base coeff_base scr
          (by rw [← hq_eq, ← hsw_eq]; exact hdisj_rs)
          (by show rsh_base + 4 * h_f ≤ coeff_base ∨ coeff_base + 33 * (2 * h_d) ≤ rsh_base
              rcases hdisj_rc with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
          (by show rsh_base + 4 * h_f ≤ scr ∨ scr + 8 * h_d ≤ rsh_base
              rcases hdisj_rw with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
          (by show scr + 8 * h_d ≤ s_base ∨ s_base + (4 * h_f) * 2 ^ (2 * h_d) ≤ scr
              rw [← hq_eq, ← hsw_eq]
              rcases hdisj_ws with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
          (by show scr + 8 * h_d ≤ coeff_base ∨ coeff_base + 33 * (2 * h_d) ≤ scr
              rcases hdisj_cw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          seedFn i r8 m6 hlen8 hBr8
          ⟨by rw [← hq_eq, ← hsw_eq]; exact hB_s, hB_r, by omega, by omega, max_le (by omega) hBq⟩
          ⟨by rw [hpres8 3 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 3 _ (by decide), hpres_c 3 (by simp [KeepPres]), hr3],
           by rw [hpres8 21 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 21 _ (by decide), hpres_c 21 (by simp [KeepPres]), hr21],
           by rw [hpres8 28 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 28 _ (by decide), hpres_c 28 (by simp [KeepPres]), hr28],
           by rw [hpres8 18 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 18 _ (by decide), hpres_c 18 (by simp [KeepPres]), hr18],
           by rw [hpres8 19 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 19 _ (by decide), hpres_c 19 (by simp [KeepPres]), hr19],
           by rw [hpres8 20 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 20 _ (by decide), hpres_c 20 (by simp [KeepPres]), hr20],
           by rw [hpres8 22 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 22 _ (by decide), hpres_c 22 (by simp [KeepPres]), hr22],
           by rw [hpres8 23 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 23 _ (by decide), hpres_c 23 (by simp [KeepPres]), hr23],
           by rw [hpres8 24 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 24 _ (by decide), hpres_c 24 (by simp [KeepPres]), hr24],
           by rw [hpres8 25 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 25 _ (by decide), hpres_c 25 (by simp [KeepPres]), hr25],
           by rw [hpres8 26 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 26 _ (by decide), hpres_c 26 (by simp [KeepPres]), hr26],
           by rw [hpres8 27 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 27 _ (by decide), hpres_c 27 (by simp [KeepPres]), hr27]; exact hq_eq,
           by have hl7 : r7.length = R + 1 := by simp [r7, hlen6]
              exact getD_set_eq_of_lt r7 29 _ (by omega)⟩
          hm6_seed
          (fun b hb => hm6_c b (by omega))
          (by show 4 * h_f * gatherStepFuel h_d + 1 ≤ f6 - 2
              dsimp only [stepF, trevStepFuel] at hfc_ge; omega)
      change f6 - 2 - (4 * h_f * gatherStepFuel h_d + 1) ≤ f9 at hf9
      -- Step 4: Horner eval of eX x at a (at rsh_base) -> scr (prod = scr+2*h_f, tmp = scr+4*h_f)
      let r10 := r9.set 33 (2 * h_f)
      have hst10 : evalRAMB R B (progAdd 33 42 42) f9 i r9 m9 = some (f9 - 1, r10, m9) := by
        conv_lhs => rw [show f9 = (f9 - 1) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB9,
          hpres9 42 (by omega), hpres8 42 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 42 _ (by decide), hpres_c 42 (by simp [KeepPres]), hr42]
        simp [r10, two_mul]
      have hBr10 : RegsBound R B r10 := regsBound_set hB9 33 (2 * h_f) (by omega)
      let r11 := r10.set 45 (scr + 2 * h_f)
      have hst11 : evalRAMB R B (progAdd 45 22 33) (f9 - 1) i r10 m9 = some (f9 - 2, r11, m9) := by
        conv_lhs => rw [show f9 - 1 = (f9 - 2) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr10,
          getD_set_ne_of_ne r9 33 22 _ (by decide), hpres9 22 (by omega), hpres8 22 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 22 _ (by decide), hpres_c 22 (by simp [KeepPres]), hr22,
          getD_set_eq_of_lt r9 33 _ (by omega)]
      have hBr11 : RegsBound R B r11 := regsBound_set hBr10 45 _ (by omega)
      let r12 := r11.set 46 (scr + 4 * h_f)
      have hst12 : evalRAMB R B (progAdd 46 45 33) (f9 - 2) i r11 m9 = some (f9 - 3, r12, m9) := by
        conv_lhs => rw [show f9 - 2 = (f9 - 3) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        have hl10 : r10.length = R + 1 := by simp [r10, hlen9]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr11,
          getD_set_eq_of_lt r10 45 _ (by omega),
          getD_set_ne_of_ne r10 45 33 _ (by decide), getD_set_eq_of_lt r9 33 _ (by omega)]
        dsimp only [r12]; congr 4; omega
      have hBr12 : RegsBound R B r12 := regsBound_set hBr11 46 _ (by omega)
      let r13 := r12.set 30 (D + 1)
      have hst13 : evalRAMB R B (progAdd 30 43 28) (f9 - 3) i r12 m9 = some (f9 - 4, r13, m9) := by
        conv_lhs => rw [show f9 - 3 = (f9 - 4) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        dsimp only [r13, r12, r11, r10]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr12,
          getD_set_ne_of_ne _ 46 43 _ (by decide), getD_set_ne_of_ne _ 45 43 _ (by decide),
          getD_set_ne_of_ne _ 33 43 _ (by decide), hpres9 43 (by omega), hpres8 43 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 43 _ (by decide), hpres_c 43 (by simp [KeepPres]), hr43,
          getD_set_ne_of_ne _ 46 28 _ (by decide), getD_set_ne_of_ne _ 45 28 _ (by decide),
          getD_set_ne_of_ne _ 33 28 _ (by decide), hpres9 28 (by omega), hpres8 28 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 28 _ (by decide), hpres_c 28 (by simp [KeepPres]), hr28, add_zero, hD1_eq]
      have hBr13 : RegsBound R B r13 := regsBound_set hBr12 30 (D + 1) (by
        have := hB_c ⟨43, by omega⟩; rw [hpres_c 43 (by simp [KeepPres]), hr43] at this; omega)
      have hlen13 : r13.length = R + 1 := by simp [r13, r12, r11, r10, hlen9]
      have hpres13 : ∀ j, KeepLoop j → r13.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r13, r12, r11, r10]
        rw [getD_set_ne_of_ne _ 30 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 46 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 45 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 33 j _ (by simp only [KeepLoop] at hj; omega),
          hpres9 j (by simp only [KeepLoop] at hj; omega), hpres8 j hj]
      -- Set up `v_n := fun r => eS s (S ⟨n, hn_lt⟩ r)` and `(a_n, b_n) := splitRSHIdx i_f v_n`
      let S_all := trevisanDesignBinField k_des 32 m_out (4 * h_f) hblock hm
      let v_n : Fin (2 * (2 * h_f)) → ZMod 2 := fun r => seedFn (S_all ⟨n, hn_lt⟩ ⟨r.val, by omega⟩)
      have hm9_a : MemBinField m9 rsh_base i_f (splitRSHIdx i_f v_n).1 := by
        intro b
        rw [splitRSHIdx_fst_bit]
        exact hm9_rsh ⟨b.val, by omega⟩
      have hm9_x : ∀ j : Fin (D + 1), MemBinField m9 (x_base + j.val * (2 * h_f)) i_f (eX x j) := by
        intro j b
        have hlt_x : j.val * (2 * h_f) + b.val < w_bits := by
          have h1 : (j.val + 1) * (2 * h_f) ≤ (D + 1) * (2 * h_f) := Nat.mul_le_mul_right _ j.isLt
          have h2 : j.val * (2 * h_f) + 2 * h_f = (j.val + 1) * (2 * h_f) := by ring
          omega
        have hdx_r := disj_of_le hdisj_rx.symm (j.val * (2 * h_f) + b.val) hlt_x
        have hdx_w := disj_of_le hdisj_wx.symm (j.val * (2 * h_f) + b.val) hlt_x
        have hdx_c := disj_of_le hdisj_cx.symm (j.val * (2 * h_f) + b.val) hlt_x
        have hdx_o := disj_of_le hdisj_ox.symm (j.val * (2 * h_f) + b.val) hlt_x
        rw [add_assoc, hm9_o _ hdx_r (by rcases hdx_w with h | h <;> omega),
          hm6_o _ hdx_c, hm_out _ hdx_o hdx_r hdx_c hdx_w, ← add_assoc]
        exact hm_x_vec j b
      obtain ⟨f14, r14, m14, hst14, hf14, hlen14, hB14, hpres14, hm14_ev, hm14_o⟩ :=
        progHornerEval_spec R B 22 40 19 45 46 42 30 31 32 33 34 35 36 37 28 3 21
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          (by decide) KeepLoop
          ⟨by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop],
           by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop]⟩
          scr x_base rsh_base (scr + 2 * h_f) (scr + 4 * h_f) i_f (D + 1) (f9 - 4)
          (eX x) (splitRSHIdx i_f v_n).1
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (by show scr + 2 * h_f ≤ rsh_base ∨ rsh_base + 2 * h_f ≤ scr
              rcases hdisj_rw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by show scr + 2 * h_f + 2 * h_f ≤ rsh_base ∨ rsh_base + 2 * h_f ≤ scr + 2 * h_f
              rcases hdisj_rw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by show scr + 4 * h_f + 2 * h_f ≤ rsh_base ∨ rsh_base + 2 * h_f ≤ scr + 4 * h_f
              rcases hdisj_rw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by show scr + 2 * h_f ≤ x_base ∨ x_base + (D + 1) * (2 * h_f) ≤ scr
              rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by show scr + 2 * h_f + 2 * h_f ≤ x_base ∨ x_base + (D + 1) * (2 * h_f) ≤ scr + 2 * h_f
              rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by show scr + 4 * h_f + 2 * h_f ≤ x_base ∨ x_base + (D + 1) * (2 * h_f) ≤ scr + 4 * h_f
              rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          i r13 m9 hlen13 hBr13
          ⟨by omega, by rw [← hD_eq]; exact hB_x, by omega, by omega, by omega⟩ (by omega)
          ⟨by rw [hpres13 22 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 22 _ (by decide), hpres_c 22 (by simp [KeepPres]), hr22],
           by rw [hpres13 40 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 40 _ (by decide), hpres_c 40 (by simp [KeepPres]), hr40],
           by rw [hpres13 19 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 19 _ (by decide), hpres_c 19 (by simp [KeepPres]), hr19],
           by have hl10 : r10.length = R + 1 := by simp [r10, hlen9]
              dsimp only [r13, r12]; rw [getD_set_ne_of_ne _ 30 45 _ (by decide),
                getD_set_ne_of_ne _ 46 45 _ (by decide), getD_set_eq_of_lt r10 45 _ (by omega)],
           by have hl11 : r11.length = R + 1 := by simp [r11, r10, hlen9]
              dsimp only [r13]; rw [getD_set_ne_of_ne _ 30 46 _ (by decide),
                getD_set_eq_of_lt r11 46 _ (by omega)],
           by rw [hpres13 42 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 42 _ (by decide), hpres_c 42 (by simp [KeepPres]), hr42],
           by have hl12 : r12.length = R + 1 := by simp [r12, r11, r10, hlen9]
              exact getD_set_eq_of_lt r12 30 _ (by omega),
           by rw [hpres13 28 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 28 _ (by decide), hpres_c 28 (by simp [KeepPres]), hr28],
           by rw [hpres13 3 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 3 _ (by decide), hpres_c 3 (by simp [KeepPres]), hr3],
           by rw [hpres13 21 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 21 _ (by decide), hpres_c 21 (by simp [KeepPres]), hr21]⟩
          hm9_x hm9_a
          (by show (D + 1) * (72 * h_f * h_f + 108 * h_f + 22) + 14 * h_f + 4 ≤ f9 - 4
              rw [hD1_eq]; dsimp only [stepF, trevStepFuel] at hfc_ge; omega)
      change f9 - 4 - ((D + 1) * (72 * h_f * h_f + 108 * h_f + 22) + 14 * h_f + 4) ≤ f14 at hf14
      rw [hD1_eq] at hf14
      -- Step 5: progMemDot of eval (scr) and b (rsh_base + 2*h_f) of width 2*h_f -> r38
      let r15 := r14.set 33 (2 * h_f)
      have hst15 : evalRAMB R B (progAdd 33 42 42) f14 i r14 m14 = some (f14 - 1, r15, m14) := by
        conv_lhs => rw [show f14 = (f14 - 1) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB14,
          hpres14 42 (by simp [KeepLoop]), hpres13 42 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 42 _ (by decide), hpres_c 42 (by simp [KeepPres]), hr42]
        simp [r15, two_mul]
      have hBr15 : RegsBound R B r15 := regsBound_set hB14 33 (2 * h_f) (by omega)
      let r16 := r15.set 45 (rsh_base + 2 * h_f)
      have hst16 : evalRAMB R B (progAdd 45 19 33) (f14 - 1) i r15 m14 = some (f14 - 2, r16, m14) := by
        conv_lhs => rw [show f14 - 1 = (f14 - 2) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr15,
          getD_set_ne_of_ne r14 33 19 _ (by decide), hpres14 19 (by simp [KeepLoop]),
          hpres13 19 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 19 _ (by decide),
          hpres_c 19 (by simp [KeepPres]), hr19, getD_set_eq_of_lt r14 33 _ (by omega)]
      have hBr16 : RegsBound R B r16 := regsBound_set hBr15 45 _ (by omega)
      have hlen16 : r16.length = R + 1 := by simp [r16, r15, hlen14]
      have hpres16 : ∀ j, KeepLoop j → r16.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r16, r15]
        rw [getD_set_ne_of_ne _ 45 j _ (by simp only [KeepLoop] at hj; omega),
          getD_set_ne_of_ne _ 33 j _ (by simp only [KeepLoop] at hj; omega),
          hpres14 j hj, hpres13 j hj]
      obtain ⟨f17, r17, hst17, hf17, hlen17, hB17, hr17_dot, hpres17⟩ :=
        progMemDot_spec R B 38 22 45 33 34 35 21 3
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ (by decide)
          KeepLoop ⟨by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop], by simp [KeepLoop]⟩
          scr (rsh_base + 2 * h_f) (2 * h_f) (f14 - 2) i r16 m14 hlen16 hBr16
          (max_le (by omega) (by omega)) (by omega)
          ⟨by rw [hpres16 22 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 22 _ (by decide), hpres_c 22 (by simp [KeepPres]), hr22],
           by have hl15 : r15.length = R + 1 := by simp [r15, hlen14]
              exact getD_set_eq_of_lt r15 45 _ (by omega),
           by rw [getD_set_ne_of_ne r15 45 33 _ (by decide), getD_set_eq_of_lt r14 33 _ (by omega)],
           by rw [hpres16 21 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 21 _ (by decide), hpres_c 21 (by simp [KeepPres]), hr21],
           by rw [hpres16 3 (by simp [KeepLoop]), getD_set_ne_of_ne r_c 44 3 _ (by decide), hpres_c 3 (by simp [KeepPres]), hr3]⟩
          (by dsimp only [stepF, trevStepFuel] at hfc_ge; omega)
      -- Connect r17[38] to `(explicitTrevisanBitExt ...).val.testBit n`!
      let out_bit : Bool := (explicitTrevisanBitExt i_f w_bits m_out hw hd hm s x).val.testBit n
      have hr17_eq : r17.getD 38 0 = if out_bit then 1 else 0 := by
        rw [hr17_dot]
        have htb : out_bit = rshCode i_f D (eX x) (splitRSHIdx i_f v_n) := by
          dsimp only [out_bit]
          rw [explicitTrevisanBitExt_testBit i_f w_bits m_out hw hd hm s x ⟨n, hn_lt⟩]
          rfl
        rw [htb, rshCode_eq_dot_nat]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : m14.getD (scr + b.val) false = binFieldBit i_f (fieldPolyEval (eX x) (splitRSHIdx i_f v_n).1) b :=
          hm14_ev b
        have h2 : m14.getD (rsh_base + 2 * h_f + b.val) false = zmod2BoolEquiv (v_n ⟨2 * h_f + b.val, by omega⟩) := by
          have hdr := disj_of_le hdisj_rw (2 * h_f + b.val) (by omega)
          rw [add_assoc, hm14_o _ (by rcases hdr with h | h <;> omega) (by rcases hdr with h | h <;> omega)
                (by rcases hdr with h | h <;> omega)]
          exact hm9_rsh ⟨2 * h_f + b.val, by omega⟩
        rw [h1, h2]
      -- Step 6: r39 := out_base + n; write out_bit into m14[out_base + n]
      let r18 := r17.set 39 (out_base + n)
      have hst18 : evalRAMB R B (progAdd 39 41 44) f17 i r17 m14 = some (f17 - 1, r18, m14) := by
        conv_lhs => rw [show f17 = (f17 - 1) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB17,
          hpres17 41 (by simp [KeepLoop]), hpres16 41 (by simp [KeepLoop]),
          getD_set_ne_of_ne r_c 44 41 _ (by decide), hpres_c 41 (by simp [KeepPres]), hr41,
          hpres17 44 (by simp [KeepLoop]), hpres16 44 (by simp [KeepLoop]),
          getD_set_eq_of_lt r_c 44 n (by omega)]
      have hBr18 : RegsBound R B r18 := regsBound_set hB17 39 _ (by omega)
      let m_next := memWrite m14 (out_base + n) out_bit
      have hst19 : evalRAMB R B (progWriteMem 39 38) (f17 - 1) i r18 m14 = some (f17 - 2, r18, m_next) := by
        conv_lhs => rw [show f17 - 1 = (f17 - 2) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega]
        have hr18_39 : r18.getD 39 0 = out_base + n := getD_set_eq_of_lt r17 39 _ (by rw [hlen17]; omega)
        have hr18_38 : r18.getD 38 0 = if out_bit then 1 else 0 := by
          rw [getD_set_ne_of_ne r17 39 38 _ (by decide), hr17_eq]
        rw [evalRAMB_writeMem (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR))
            (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR)) hBr18, hr18_39, hr18_38]
        congr 4
        exact (by decide : ∀ b : Bool, decide ((if b = true then 1 else 0) ≠ 0) = b) out_bit
      refine ⟨f17 - 3, r18, m_next, ?_, ?_⟩
      · have hst19' : evalRAMB R B (progWriteMem 39 38) (f17 - 1) i r18 m14 = some ((f17 - 3) + 1, r18, m_next) := by
          rwa [show f17 - 2 = (f17 - 3) + 1 by dsimp only [stepF, trevStepFuel] at hfc_ge; omega] at hst19
        have h14_19 := evalRAMB_seq hst14 (evalRAMB_seq hst15 (evalRAMB_seq hst16
          (evalRAMB_seq hst17 (evalRAMB_seq hst18 hst19'))))
        have h7_19 := evalRAMB_seq hst7 (evalRAMB_seq hst8 (evalRAMB_seq hst9
          (evalRAMB_seq hst10 (evalRAMB_seq hst11 (evalRAMB_seq hst12 (evalRAMB_seq hst13 h14_19))))))
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3
          (evalRAMB_seq hst4 (evalRAMB_seq hst5 (evalRAMB_seq hst6 h7_19)))))
      · refine ⟨?_, by omega, by simp [r18, hlen17], hBr18, ?_, ?_, ?_, ?_⟩
        · have h1 : f - stepF * (m_out - n) = f - stepF * (m_out - (n + 1)) - stepF := by
            rw [show stepF * (m_out - n) = stepF * (m_out - (n + 1)) + stepF by
              rw [show m_out - n = (m_out - (n + 1)) + 1 by omega]; ring]
            exact Nat.sub_add_eq _ _ _
          rw [h1]
          have h2 : f_c - stepF ≤ f17 - 3 := by
            have : f_c - (6 + (7 * (66 * h_d) + 1) + 2 + (4 * h_f * gatherStepFuel h_d + 1) + 4 +
              (D1 * (72 * h_f * h_f + 108 * h_f + 22) + 14 * h_f + 4) + 2 + (10 * (2 * h_f) + 2) + 3) ≤ f17 - 3 := by
              clear hm14_o hm9_o hm6_o hm_out hm_o_cur hm_x_vec hm_seed hm_s hm_x
                hdisj_or hdisj_oc hdisj_ow hdisj_rc hdisj_rw hdisj_cw hdisj_os hdisj_rs
                hdisj_cs hdisj_ws hdisj_ox hdisj_rx hdisj_cx hdisj_wx
              omega
            refine le_trans (Nat.sub_le_sub_left ?_ f_c) this
            dsimp only [stepF, trevStepFuel]; omega
          exact le_trans (Nat.sub_le_sub_right hf_c stepF) h2
        · rw [getD_set_ne_of_ne r17 39 44 _ (by decide), hpres17 44 (by simp [KeepLoop]),
            hpres16 44 (by simp [KeepLoop]), getD_set_eq_of_lt r_c 44 n (by omega)]
        · intro j hj
          rw [getD_set_ne_of_ne r17 39 j _ (by simp only [KeepPres] at hj; omega),
            hpres17 j (by simp only [KeepLoop, KeepPres] at hj ⊢; omega),
            hpres16 j (by simp only [KeepLoop, KeepPres] at hj ⊢; omega),
            getD_set_ne_of_ne r_c 44 j _ (by simp only [KeepPres] at hj; omega), hpres_c j hj]
        · intro j hj
          dsimp only [m_next]; rw [memWrite_getD]
          by_cases hjn : j.val = n
          · rw [if_pos (by omega), hjn]
          · rw [if_neg (by omega)]
            have hdo_r := disj_of_le hdisj_or j.val j.isLt
            have hdo_c := disj_of_le hdisj_oc j.val j.isLt
            have hdo_w := disj_of_le hdisj_ow j.val j.isLt
            rw [hm14_o _ (by rcases hdo_w with h | h <;> omega) (by rcases hdo_w with h | h <;> omega)
                  (by rcases hdo_w with h | h <;> omega),
              hm9_o _ hdo_r (by rcases hdo_w with h | h <;> omega),
              hm6_o _ hdo_c]
            exact hm_o_cur j (by omega)
        · intro addr ho hr hc hw_a
          dsimp only [m_next]; rw [memWrite_getD, if_neg (by omega)]
          rw [hm14_o addr (by omega) (by omega) (by omega),
            hm9_o addr hr (by omega), hm6_o addr hc, hm_out addr ho hr hc hw_a])
    m_out f rs m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hfl, _, hlen_l, hBl, _, hpres_l, hm_o_l, hm_out_l⟩⟩ := hloop
  rw [Nat.sub_zero] at hfl
  have hcomm : stepF * m_out = m_out * trevStepFuel h_f h_d D1 := mul_comm _ _
  refine ⟨fl, rl, ml, hwl, by show f - (m_out * trevStepFuel h_f h_d D1 + 1) ≤ fl; omega,
    hlen_l, hBl, hpres_l, fun j hj => hm_o_l ⟨j, hj⟩ (Nat.zero_le _), hm_out_l⟩

end TrevisanBitExt

end Erdos78CZ16

end

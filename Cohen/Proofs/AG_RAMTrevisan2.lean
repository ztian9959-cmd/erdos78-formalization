module

public import AG_RAMTrevisan

@[expose] public section


/-!
# AG_RAMTrevisan2: Verified `evalRAMB` Implementation of `explicitTrevisanBitExt`

Uses concrete register allocation (`R ≥ 45`, keeping `0..17` untouched for pipeline compatibility
with `Mod2y54`–`Mod2y67`, and sharing `r3 = 1`, `r21 = 2`, `r28 = 0`):
1. `progTrevisanGather`: gathers the `4 * 3^i` seed bits `z (S out_idx r)` into `rsh_base`
   using `progWriteBits`, `progHornerEval`, and `progReadBits`.
2. `progTrevisanBitExt`: loops `out_idx` from `m_out` down to `0`, calling `progWriteBits`
   (33 coefficients of `out_idx` in one call!), `progTrevisanGather`, `progHornerEval`, and
   `progMemDot` to compute `explicitTrevisanBitExt i w m_out hw hd hm s x` into `out_base`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section TrevisanGather

/-- `progTrevisanGather`: inner loop `r = 4*h_f - 1` down to `0` gathering seed bits
`z (trevisanDesignBinField k_des 32 m_out (4*h_f) hblock hm out_idx r)` into `rsh_base`.
Register contract (`R ≥ 45`, `r3 = 1`, `r21 = 2`, `r28 = 0`):
- Preserved inputs (`18..27`):
  `r18 = s_base`, `r19 = rsh_base`, `r20 = coeff_base`, `r22 = xr_base`, `r23 = yr_base`,
  `r24 = prod_base`, `r25 = tmp_base`, `r26 = h_d = 3^k_des`, `r27 = q = 2^(2*h_d)`.
- Counter: `r29` starts at `4 * h_f`, ends at `0`.
- Scratch (`30..39`): `r30 = deg`, `r31 = ptr`, `r32 = idx`, `r33 = cnt`, `r34 = s1`,
  `r35 = s2`, `r36 = s3`, `r37 = bit`, `r38 = val`, `r39 = addr`. -/
def progTrevisanGather : RAMProg :=
  .whileNZ 29
    (.seq (progSub 29 29 3)
      -- Write r (r29) into xr_base (r22) of width 2 * h_d
      (.seq (progAdd 31 22 28)
        (.seq (progAdd 38 29 28)
          (.seq (progAdd 33 26 26)
            (.seq (progWriteBits 31 38 33 34 21 3)
              -- Evaluate coeff_base (33 coeffs) at xr_base -> yr_base
              (.seq (progConst 30 33)
                (.seq (progHornerEval 23 20 22 24 25 26 30 31 32 33 34 35 36 37 28 3 21)
                  -- Read yr_base (2 * h_d bits) into r38
                  (.seq (progAdd 33 26 26)
                    (.seq (progReadBits 23 38 33 34 35 3)
                      -- seed_pos := s_base + r * q + yr_val; read bit -> r34
                      (.seq (progMul 39 29 27)
                        (.seq (progAdd 39 39 38)
                          (.seq (progAdd 39 18 39)
                            (.seq (progReadMem 34 39)
                              -- write bit into rsh_base + r
                              (.seq (progAdd 39 19 29)
                                (progWriteMem 39 34)))))))))))))))

/-- Per-iteration fuel bound for `progTrevisanGather` (only depends on `h_d = 3^k_des`). -/
def gatherStepFuel (h_d : ℕ) : ℕ :=
  33 * (72 * h_d * h_d + 108 * h_d + 22) + 42 * h_d + 30

/-- Helper: `rsh_base` and `[scr .. scr + 8*h_d)` are disjoint from `s_base` and `coeff_base`. -/
lemma disj_of_le {a wa b wb : ℕ} (h : a + wa ≤ b ∨ b + wb ≤ a) (x : ℕ) (hx : x < wa) :
    a + x < b ∨ b + wb ≤ a + x := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

set_option maxHeartbeats 800000 in
theorem progTrevisanGather_spec
    (R B k_des m_out block_len f : ℕ)
    (hR : 40 ≤ R)
    (hblock : block_len ≤ 2 ^ (2 * 3 ^ k_des))
    (hm : m_out ≤ (2 ^ (2 * 3 ^ k_des)) ^ (32 + 1))
    (out_idx : Fin m_out)
    (s_base rsh_base coeff_base scr : ℕ)
    (hdisj_rs : rsh_base + block_len ≤ s_base ∨ s_base + block_len * 2 ^ (2 * 3 ^ k_des) ≤ rsh_base)
    (hdisj_rc : rsh_base + block_len ≤ coeff_base ∨ coeff_base + 33 * (2 * 3 ^ k_des) ≤ rsh_base)
    (hdisj_rw : rsh_base + block_len ≤ scr ∨ scr + 8 * 3 ^ k_des ≤ rsh_base)
    (hdisj_ws : scr + 8 * 3 ^ k_des ≤ s_base ∨ s_base + block_len * 2 ^ (2 * 3 ^ k_des) ≤ scr)
    (hdisj_wc : scr + 8 * 3 ^ k_des ≤ coeff_base ∨ coeff_base + 33 * (2 * 3 ^ k_des) ≤ scr)
    (seed : Fin (block_len * 2 ^ (2 * 3 ^ k_des)) → ZMod 2)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : s_base + block_len * 2 ^ (2 * 3 ^ k_des) ≤ B ∧
      rsh_base + block_len ≤ B ∧
      coeff_base + 33 * (2 * 3 ^ k_des) ≤ B ∧
      scr + 8 * 3 ^ k_des ≤ B ∧
      max 33 (2 ^ (2 * 3 ^ k_des)) ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = s_base ∧ rs.getD 19 0 = rsh_base ∧ rs.getD 20 0 = coeff_base ∧
      rs.getD 22 0 = scr ∧ rs.getD 23 0 = scr + 2 * 3 ^ k_des ∧
      rs.getD 24 0 = scr + 4 * 3 ^ k_des ∧ rs.getD 25 0 = scr + 6 * 3 ^ k_des ∧
      rs.getD 26 0 = 3 ^ k_des ∧ rs.getD 27 0 = 2 ^ (2 * 3 ^ k_des) ∧
      rs.getD 29 0 = block_len)
    (hm_s : ∀ p : Fin (block_len * 2 ^ (2 * 3 ^ k_des)),
      m.getD (s_base + p.val) false = zmod2BoolEquiv (seed p))
    (hm_c : MemBits m coeff_base (33 * (2 * 3 ^ k_des)) out_idx.val)
    (hf : block_len * gatherStepFuel (3 ^ k_des) + 1 ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B progTrevisanGather f i rs m = some (rem, rs', m') ∧
      f - (block_len * gatherStepFuel (3 ^ k_des) + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 29 ∨ 40 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ r : Fin block_len,
        m'.getD (rsh_base + r.val) false =
          zmod2BoolEquiv (seed (trevisanDesignBinField k_des 32 m_out block_len hblock hm out_idx r))) ∧
      (∀ addr, (addr < rsh_base ∨ rsh_base + block_len ≤ addr) →
               (addr < scr ∨ scr + 8 * 3 ^ k_des ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  revert seed i rs m hlen hB hB_all hr_in hm_s hm_c hf
  set h_d := 3 ^ k_des
  set q := 2 ^ (2 * h_d)
  intro seed i rs m hlen hB hB_all hr_in hm_s hm_c hf
  change block_len * gatherStepFuel h_d + 1 ≤ f at hf
  have hhd_pos : 0 < h_d := by positivity
  have hq_pos : 0 < q := by positivity
  rcases hB_all with ⟨hB_s, hB_r, hB_cb, hB_w, hB_q⟩
  change s_base + block_len * q ≤ B at hB_s
  change coeff_base + 33 * (2 * h_d) ≤ B at hB_cb
  change scr + 8 * h_d ≤ B at hB_w
  change max 33 q ≤ B at hB_q
  have hB33 : 33 ≤ B := le_trans (le_max_left _ _) hB_q
  have hBq : q ≤ B := le_trans (le_max_right _ _) hB_q
  rcases hr_in with ⟨hr3, hr21, hr28, hr18, hr19, hr20, hr22, hr23, hr24, hr25, hr26, hr27, hr29⟩
  change rs.getD 23 0 = scr + 2 * h_d at hr23
  change rs.getD 24 0 = scr + 4 * h_d at hr24
  change rs.getD 25 0 = scr + 6 * h_d at hr25
  change rs.getD 26 0 = h_d at hr26
  change rs.getD 27 0 = q at hr27
  let S_des := trevisanDesignBinField k_des 32 m_out block_len hblock hm out_idx
  let coeffFn : Fin 33 → BinField k_des :=
    fun t => natToBinFieldEquiv k_des ⟨(out_idx.val / q ^ t.val) % q, Nat.mod_lt _ hq_pos⟩
  have hm_coeff : ∀ t : Fin 33, MemBinField m (coeff_base + t.val * (2 * h_d)) k_des (coeffFn t) :=
    fun t => design_coeffs_of_memBits m coeff_base k_des 32 out_idx.val hm_c t
  let stepF := gatherStepFuel h_d
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    f - stepF * (block_len - rem_n) ≤ f_c ∧
    rem_n ≤ block_len ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD 29 0 = rem_n ∧
    (∀ j, j < 29 ∨ 40 ≤ j → r_c.getD j 0 = rs.getD j 0) ∧
    (∀ r : Fin block_len, rem_n ≤ r.val →
      m_c.getD (rsh_base + r.val) false = zmod2BoolEquiv (seed (S_des r))) ∧
    (∀ addr, (addr < rsh_base ∨ rsh_base + block_len ≤ addr) →
             (addr < scr ∨ scr + 8 * h_d ≤ addr) →
             m_c.getD addr false = m.getD addr false)
  have hInv0 : Inv block_len f rs m :=
    ⟨by simp, le_rfl, hlen, hB, hr29, fun _ _ => rfl, fun r hr => by omega, fun _ _ _ => rfl⟩
  let KeepInner : ℕ → Prop := fun j => j < 30 ∨ 40 ≤ j
  have hloop := evalRAMB_whileNZ_bounded R B 29
    (.seq (progSub 29 29 3)
      (.seq (progAdd 31 22 28)
        (.seq (progAdd 38 29 28)
          (.seq (progAdd 33 26 26)
            (.seq (progWriteBits 31 38 33 34 21 3)
              (.seq (progConst 30 33)
                (.seq (progHornerEval 23 20 22 24 25 26 30 31 32 33 34 35 36 37 28 3 21)
                  (.seq (progAdd 33 26 26)
                    (.seq (progReadBits 23 38 33 34 35 3)
                      (.seq (progMul 39 29 27)
                        (.seq (progAdd 39 39 38)
                          (.seq (progAdd 39 18 39)
                            (.seq (progReadMem 34 39)
                              (.seq (progAdd 39 19 29)
                                (progWriteMem 39 34))))))))))))))) i Inv
    (fun f_c r_c m_c ⟨hf_c, _, _, _, h29_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt (by omega), h29_c], by
        rw [Nat.sub_zero] at hf_c
        have : stepF * block_len = block_len * gatherStepFuel h_d := mul_comm _ _
        omega⟩)
    (fun n f_c r_c m_c ⟨hf_c, hn_le, hlen_c, hB_c, h29_c, hpres_c, hm_g, hm_out⟩ => by
      have hne : r_c.getD (29 % (R + 1)) 0 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega), h29_c]; omega
      have hfc_ge : stepF + 1 ≤ f_c := by
        have hmul : stepF * (block_len - (n + 1)) + stepF ≤ stepF * block_len := by
          have : (block_len - (n + 1)) + 1 ≤ block_len := by omega
          calc stepF * (block_len - (n + 1)) + stepF
              = stepF * ((block_len - (n + 1)) + 1) := by ring
            _ ≤ stepF * block_len := Nat.mul_le_mul_left stepF this
        have : stepF * block_len = block_len * gatherStepFuel h_d := mul_comm _ _
        omega
      have hfc_30 : 30 ≤ f_c := by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega
      refine ⟨hne, by omega, ?_⟩
      have hn_lt : n < block_len := by omega
      -- Step 1: r29 := n
      let s1 := r_c.set 29 n
      have hst1 : evalRAMB R B (progSub 29 29 3) (f_c - 1) i r_c m_c = some (f_c - 2, s1, m_c) := by
        conv_lhs => rw [show f_c - 1 = (f_c - 2) + 1 by omega]
        rw [evalRAMB_sub (by omega) (by omega) (by omega) hB_c, h29_c, hpres_c 3 (by omega), hr3]; rfl
      have hBs1 : RegsBound R B s1 := regsBound_set hB_c 29 n (by omega)
      -- Step 2: r31 := scr, r38 := n, r33 := 2 * h_d
      let s2 := s1.set 31 scr
      have hst2 : evalRAMB R B (progAdd 31 22 28) (f_c - 2) i s1 m_c = some (f_c - 3, s2, m_c) := by
        conv_lhs => rw [show f_c - 2 = (f_c - 3) + 1 by omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBs1,
          getD_set_ne_of_ne r_c 29 22 _ (by decide), hpres_c 22 (by omega), hr22,
          getD_set_ne_of_ne r_c 29 28 _ (by decide), hpres_c 28 (by omega), hr28, add_zero]
      have hBs2 : RegsBound R B s2 := regsBound_set hBs1 31 scr (by omega)
      let s3 := s2.set 38 n
      have hst3 : evalRAMB R B (progAdd 38 29 28) (f_c - 3) i s2 m_c = some (f_c - 4, s3, m_c) := by
        conv_lhs => rw [show f_c - 3 = (f_c - 4) + 1 by omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBs2,
          getD_set_ne_of_ne s1 31 29 _ (by decide), getD_set_eq_of_lt r_c 29 n (by omega),
          getD_set_ne_of_ne s1 31 28 _ (by decide), getD_set_ne_of_ne r_c 29 28 _ (by decide),
          hpres_c 28 (by omega), hr28, add_zero]
      have hBs3 : RegsBound R B s3 := regsBound_set hBs2 38 n (by omega)
      let s4 := s3.set 33 (2 * h_d)
      have hst4 : evalRAMB R B (progAdd 33 26 26) (f_c - 4) i s3 m_c = some (f_c - 5, s4, m_c) := by
        conv_lhs => rw [show f_c - 4 = (f_c - 5) + 1 by omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBs3]
        dsimp only [s4, s3, s2, s1]
        rw [getD_set_ne_of_ne _ 38 26 _ (by decide), getD_set_ne_of_ne _ 31 26 _ (by decide),
          getD_set_ne_of_ne _ 29 26 _ (by decide), hpres_c 26 (by omega), hr26, two_mul]
      have hBs4 : RegsBound R B s4 := regsBound_set hBs3 33 (2 * h_d) (by omega)
      have hlen_s4 : s4.length = R + 1 := by simp [s4, s3, s2, s1, hlen_c]
      have hpres_s4 : ∀ j, KeepInner j → s4.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [s4, s3, s2]
        rw [getD_set_ne_of_ne _ 33 j _ (by omega), getD_set_ne_of_ne _ 38 j _ (by omega),
          getD_set_ne_of_ne _ 31 j _ (by omega)]
      -- Step 3: progWriteBits writes n into scr (2 * h_d bits)
      obtain ⟨f5, r5, m5, hst5, hf5, hlen5, hB5, _, hpres5, hm5_w, hm5_o⟩ :=
        progWriteBits_spec R B 31 38 33 34 21 3
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by decide)
          KeepInner ⟨by simp [KeepInner], by simp [KeepInner], by simp [KeepInner], by simp [KeepInner]⟩
          scr n (2 * h_d) (f_c - 5) i s4 m_c hlen_s4 hBs4 (by omega) (by omega)
          ⟨by have hl1 : s1.length = R + 1 := by simp [s1, hlen_c]
              dsimp only [s4, s3]; rw [getD_set_ne_of_ne _ 33 31 _ (by decide),
                getD_set_ne_of_ne _ 38 31 _ (by decide), getD_set_eq_of_lt s1 31 _ (by omega)],
           by have hl2 : s2.length = R + 1 := by simp [s2, s1, hlen_c]
              dsimp only [s4]; rw [getD_set_ne_of_ne _ 33 38 _ (by decide), getD_set_eq_of_lt s2 38 _ (by omega)],
           by have hl3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen_c]
              exact getD_set_eq_of_lt s3 33 _ (by omega),
           by rw [hpres_s4 21 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 21 _ (by decide), hpres_c 21 (by omega), hr21],
           by rw [hpres_s4 3 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 3 _ (by decide), hpres_c 3 (by omega), hr3]⟩
          (by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega)
      -- Step 4: r30 := 33, progHornerEval evaluates coeffFn at xr -> yr_base (scr + 2*h_d)
      let r6 := r5.set 30 33
      have hst6 : evalRAMB R B (progConst 30 33) f5 i r5 m5 = some (f5 - 1, r6, m5) := by
        conv_lhs => rw [show f5 = (f5 - 1) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        exact evalRAMB_const (by omega) hB5
      have hBr6 : RegsBound R B r6 := regsBound_set hB5 30 33 hB33
      have hlen6 : r6.length = R + 1 := by simp [r6, hlen5]
      have hpres6 : ∀ j, KeepInner j → r6.getD j 0 = s1.getD j 0 := by
        intro j hj; rw [getD_set_ne_of_ne r5 30 j _ (by omega), hpres5 j hj, hpres_s4 j hj]
      let xr : BinField k_des := natToBinFieldEquiv k_des ⟨n, lt_of_lt_of_le hn_lt hblock⟩
      have hm5_xr : MemBinField m5 scr k_des xr := by
        rw [memBinField_iff_memBits]; exact hm5_w
      have hm5_c : ∀ t : Fin 33, MemBinField m5 (coeff_base + t.val * (2 * h_d)) k_des (coeffFn t) := by
        intro t b
        have hlt_c : t.val * (2 * h_d) + b.val < 33 * (2 * h_d) := by
          have h1 : (t.val + 1) * (2 * h_d) ≤ 33 * (2 * h_d) := Nat.mul_le_mul_right _ t.isLt
          have h2 : t.val * (2 * h_d) + 2 * h_d = (t.val + 1) * (2 * h_d) := by ring
          omega
        have hdisj_c1 := disj_of_le hdisj_wc.symm (t.val * (2 * h_d) + b.val) hlt_c
        have hdisj_c2 := disj_of_le hdisj_rc.symm (t.val * (2 * h_d) + b.val) hlt_c
        rw [add_assoc, hm5_o _ (by rcases hdisj_c1 with h | h <;> omega),
          hm_out _ hdisj_c2 hdisj_c1, ← add_assoc]
        exact hm_coeff t b
      obtain ⟨f7, r7, m7, hst7, hf7, hlen7, hB7, hpres7, hm7_yr, hm7_o⟩ :=
        progHornerEval_spec R B 23 20 22 24 25 26 30 31 32 33 34 35 36 37 28 3 21
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          (by decide) KeepInner
          ⟨by simp [KeepInner], by simp [KeepInner], by simp [KeepInner], by simp [KeepInner],
           by simp [KeepInner], by simp [KeepInner], by simp [KeepInner], by simp [KeepInner]⟩
          (scr + 2 * h_d) coeff_base scr (scr + 4 * h_d) (scr + 6 * h_d) k_des 33 (f5 - 1) coeffFn xr
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
          (by show scr + 2 * h_d + 2 * h_d ≤ coeff_base ∨ coeff_base + 33 * (2 * h_d) ≤ scr + 2 * h_d
              rcases hdisj_wc with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by show scr + 4 * h_d + 2 * h_d ≤ coeff_base ∨ coeff_base + 33 * (2 * h_d) ≤ scr + 4 * h_d
              rcases hdisj_wc with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by show scr + 6 * h_d + 2 * h_d ≤ coeff_base ∨ coeff_base + 33 * (2 * h_d) ≤ scr + 6 * h_d
              rcases hdisj_wc with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          i r6 m5 hlen6 hBr6
          ⟨by omega, hB_cb, by omega, by omega, by omega⟩ (by omega)
          ⟨by rw [hpres6 23 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 23 _ (by decide), hpres_c 23 (by omega), hr23],
           by rw [hpres6 20 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 20 _ (by decide), hpres_c 20 (by omega), hr20],
           by rw [hpres6 22 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 22 _ (by decide), hpres_c 22 (by omega), hr22],
           by rw [hpres6 24 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 24 _ (by decide), hpres_c 24 (by omega), hr24],
           by rw [hpres6 25 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 25 _ (by decide), hpres_c 25 (by omega), hr25],
           by rw [hpres6 26 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 26 _ (by decide), hpres_c 26 (by omega), hr26],
           getD_set_eq_of_lt r5 30 33 (by omega),
           by rw [hpres6 28 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 28 _ (by decide), hpres_c 28 (by omega), hr28],
           by rw [hpres6 3 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 3 _ (by decide), hpres_c 3 (by omega), hr3],
           by rw [hpres6 21 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 21 _ (by decide), hpres_c 21 (by omega), hr21]⟩
          hm5_c hm5_xr
          (by show 33 * (72 * h_d * h_d + 108 * h_d + 22) + 14 * h_d + 4 ≤ f5 - 1
              dsimp only [stepF, gatherStepFuel] at hfc_ge; omega)
      change f5 - 1 - (33 * (72 * h_d * h_d + 108 * h_d + 22) + 14 * h_d + 4) ≤ f7 at hf7
      -- Step 5: r33 := 2 * h_d, progReadBits reads yr_base into r38
      let r8 := r7.set 33 (2 * h_d)
      have hst8 : evalRAMB R B (progAdd 33 26 26) f7 i r7 m7 = some (f7 - 1, r8, m7) := by
        conv_lhs => rw [show f7 = (f7 - 1) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB7,
          hpres7 26 (by simp [KeepInner]), hpres6 26 (by simp [KeepInner]),
          getD_set_ne_of_ne r_c 29 26 _ (by decide), hpres_c 26 (by omega), hr26]
        simp [r8, two_mul]
      have hBr8 : RegsBound R B r8 := regsBound_set hB7 33 (2 * h_d) (by omega)
      have hlen8 : r8.length = R + 1 := by simp [r8, hlen7]
      have hpres8 : ∀ j, KeepInner j → r8.getD j 0 = s1.getD j 0 := by
        intro j hj; rw [getD_set_ne_of_ne r7 33 j _ (by omega), hpres7 j hj, hpres6 j hj]
      obtain ⟨f9, r9, hst9, hf9, hlen9, hB9, hr9_val, hpres9⟩ :=
        progReadBits_spec R B 23 38 33 34 35 3
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by decide)
          KeepInner ⟨by simp [KeepInner], by simp [KeepInner], by simp [KeepInner], by simp [KeepInner]⟩
          (scr + 2 * h_d) (2 * h_d) (f7 - 1) i r8 m7 hlen8 hBr8 (max_le (by omega) hBq)
          ⟨by rw [hpres8 23 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 23 _ (by decide), hpres_c 23 (by omega), hr23],
           getD_set_eq_of_lt r7 33 _ (by omega),
           by rw [hpres8 3 (by simp [KeepInner]), getD_set_ne_of_ne r_c 29 3 _ (by decide), hpres_c 3 (by omega), hr3]⟩
          (by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega)
      -- Identify r9[38] = ((natToBinFieldEquiv k_des).symm (fieldPolyEval coeffFn xr)).val!
      set yr_fin : Fin q := (natToBinFieldEquiv k_des).symm (∑ t : Fin 33, coeffFn t * xr ^ t.val)
      have hr9_yr : r9.getD 38 0 = yr_fin.val := by
        rw [hr9_val]
        exact memBinField_readBits_eq m7 (scr + 2 * h_d) k_des _ hm7_yr
      have hpos_val : n * q + yr_fin.val = (S_des ⟨n, hn_lt⟩).val := rfl
      have hpos_lt : n * q + yr_fin.val < block_len * q := (S_des ⟨n, hn_lt⟩).isLt
      -- Step 6: r39 := s_base + n * q + yr_val; read seed bit into r34
      let r10 := r9.set 39 (n * q)
      have hst10 : evalRAMB R B (progMul 39 29 27) f9 i r9 m7 = some (f9 - 1, r10, m7) := by
        conv_lhs => rw [show f9 = (f9 - 1) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        rw [evalRAMB_mul (by omega) (by omega) (by omega) hB9,
          hpres9 29 (by simp [KeepInner]), hpres8 29 (by simp [KeepInner]),
          getD_set_eq_of_lt r_c 29 n (by omega),
          hpres9 27 (by simp [KeepInner]), hpres8 27 (by simp [KeepInner]),
          getD_set_ne_of_ne r_c 29 27 _ (by decide), hpres_c 27 (by omega), hr27]
      have hBr10 : RegsBound R B r10 := regsBound_set hB9 39 _ (by omega)
      let r11 := r10.set 39 (n * q + yr_fin.val)
      have hst11 : evalRAMB R B (progAdd 39 39 38) (f9 - 1) i r10 m7 = some (f9 - 2, r11, m7) := by
        conv_lhs => rw [show f9 - 1 = (f9 - 2) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr10,
          getD_set_eq_of_lt r9 39 _ (by omega),
          getD_set_ne_of_ne r9 39 38 _ (by decide), hr9_yr]
      have hBr11 : RegsBound R B r11 := regsBound_set hBr10 39 _ (by omega)
      let r12 := r11.set 39 (s_base + (n * q + yr_fin.val))
      have hst12 : evalRAMB R B (progAdd 39 18 39) (f9 - 2) i r11 m7 = some (f9 - 3, r12, m7) := by
        conv_lhs => rw [show f9 - 2 = (f9 - 3) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        have hlen10 : r10.length = R + 1 := by simp [r10, hlen9]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr11,
          getD_set_ne_of_ne r10 39 18 _ (by decide), getD_set_ne_of_ne r9 39 18 _ (by decide),
          hpres9 18 (by simp [KeepInner]), hpres8 18 (by simp [KeepInner]),
          getD_set_ne_of_ne r_c 29 18 _ (by decide), hpres_c 18 (by omega), hr18,
          getD_set_eq_of_lt r10 39 _ (by omega)]
      have hBr12 : RegsBound R B r12 := regsBound_set hBr11 39 _ (by omega)
      let target_bool := zmod2BoolEquiv (seed (S_des ⟨n, hn_lt⟩))
      have hm7_seed : m7.getD (s_base + (n * q + yr_fin.val)) false = target_bool := by
        have hds1 := disj_of_le hdisj_ws.symm (n * q + yr_fin.val) hpos_lt
        have hds2 := disj_of_le hdisj_rs.symm (n * q + yr_fin.val) hpos_lt
        rw [hm7_o _ (by rcases hds1 with h | h <;> omega) (by rcases hds1 with h | h <;> omega)
              (by rcases hds1 with h | h <;> omega),
          hm5_o _ (by rcases hds1 with h | h <;> omega),
          hm_out _ hds2 hds1]
        rw [hpos_val]
        exact hm_s (S_des ⟨n, hn_lt⟩)
      let r13 := r12.set 34 (if target_bool then 1 else 0)
      have hst13 : evalRAMB R B (progReadMem 34 39) (f9 - 3) i r12 m7 = some (f9 - 4, r13, m7) := by
        conv_lhs => rw [show f9 - 3 = (f9 - 4) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        have hlen11 : r11.length = R + 1 := by simp [r11, r10, hlen9]
        rw [evalRAMB_readMem (by omega) (by omega) hBr12, getD_set_eq_of_lt r11 39 _ (by omega), hm7_seed]
      have hBr13 : RegsBound R B r13 := regsBound_set hBr12 34 _ (by split_ifs <;> omega)
      -- Step 7: r39 := rsh_base + n; write target_bool into m7[rsh_base + n]
      let r14 := r13.set 39 (rsh_base + n)
      have hst14 : evalRAMB R B (progAdd 39 19 29) (f9 - 4) i r13 m7 = some (f9 - 5, r14, m7) := by
        conv_lhs => rw [show f9 - 4 = (f9 - 5) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        dsimp only [r14, r13, r12, r11, r10]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hBr13,
          getD_set_ne_of_ne _ 34 19 _ (by decide), getD_set_ne_of_ne _ 39 19 _ (by decide),
          getD_set_ne_of_ne _ 39 19 _ (by decide), getD_set_ne_of_ne _ 39 19 _ (by decide),
          hpres9 19 (by simp [KeepInner]), hpres8 19 (by simp [KeepInner]),
          getD_set_ne_of_ne r_c 29 19 _ (by decide), hpres_c 19 (by omega), hr19,
          getD_set_ne_of_ne _ 34 29 _ (by decide), getD_set_ne_of_ne _ 39 29 _ (by decide),
          getD_set_ne_of_ne _ 39 29 _ (by decide), getD_set_ne_of_ne _ 39 29 _ (by decide),
          hpres9 29 (by simp [KeepInner]), hpres8 29 (by simp [KeepInner]),
          getD_set_eq_of_lt r_c 29 n (by omega)]
      have hBr14 : RegsBound R B r14 := regsBound_set hBr13 39 _ (by omega)
      let m_next := memWrite m7 (rsh_base + n) target_bool
      have hst15 : evalRAMB R B (progWriteMem 39 34) (f9 - 5) i r14 m7 = some (f9 - 6, r14, m_next) := by
        conv_lhs => rw [show f9 - 5 = (f9 - 6) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega]
        have hlen12 : r12.length = R + 1 := by simp [r12, r11, r10, hlen9]
        have hlen13 : r13.length = R + 1 := by simp [r13, hlen12]
        have hr14_39 : r14.getD 39 0 = rsh_base + n :=
          getD_set_eq_of_lt r13 39 (rsh_base + n) (by rw [hlen13]; omega)
        have hr14_34 : r14.getD 34 0 = (if target_bool then 1 else 0) := by
          rw [getD_set_ne_of_ne r13 39 34 _ (by decide),
              getD_set_eq_of_lt r12 34 _ (by rw [hlen12]; omega)]
        rw [evalRAMB_writeMem (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR))
            (Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR)) hBr14, hr14_39, hr14_34]
        congr 4
        exact (by decide : ∀ b : Bool, decide ((if b = true then 1 else 0) ≠ 0) = b) target_bool
      have hpres14 : ∀ j, KeepInner j → r14.getD j 0 = s1.getD j 0 := by
        intro j hj
        dsimp only [r14, r13, r12, r11, r10]
        rw [getD_set_ne_of_ne _ 39 j _ (by omega), getD_set_ne_of_ne _ 34 j _ (by omega),
          getD_set_ne_of_ne _ 39 j _ (by omega), getD_set_ne_of_ne _ 39 j _ (by omega),
          getD_set_ne_of_ne _ 39 j _ (by omega), hpres9 j hj, hpres8 j hj]
      refine ⟨f9 - 7, r14, m_next, ?_, ?_⟩
      · rw [show f9 - 6 = (f9 - 7) + 1 by dsimp only [stepF, gatherStepFuel] at hfc_ge; omega] at hst15
        exact evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3 (evalRAMB_seq hst4
          (evalRAMB_seq hst5 (evalRAMB_seq hst6 (evalRAMB_seq hst7 (evalRAMB_seq hst8
            (evalRAMB_seq hst9 (evalRAMB_seq hst10 (evalRAMB_seq hst11 (evalRAMB_seq hst12
              (evalRAMB_seq hst13 (evalRAMB_seq hst14 hst15)))))))))))))
      · refine ⟨?_, by omega, by simp [r14, r13, r12, r11, r10, hlen9], hBr14, ?_, ?_, ?_, ?_⟩
        · have h1 : f - stepF * (block_len - n) = f - stepF * (block_len - (n + 1)) - stepF := by
            rw [show stepF * (block_len - n) = stepF * (block_len - (n + 1)) + stepF by
              rw [show block_len - n = (block_len - (n + 1)) + 1 by omega]; ring]
            exact Nat.sub_add_eq _ _ _
          rw [h1]
          have h2 : f_c - stepF ≤ f9 - 7 := by dsimp only [stepF, gatherStepFuel]; omega
          exact le_trans (Nat.sub_le_sub_right hf_c stepF) h2
        · rw [hpres14 29 (by simp [KeepInner]), getD_set_eq_of_lt r_c 29 n (by omega)]
        · intro j hj
          rw [hpres14 j (by simp only [KeepInner]; omega),
            getD_set_ne_of_ne r_c 29 j _ (by omega), hpres_c j hj]
        · intro r hr
          dsimp only [m_next]; rw [memWrite_getD]
          by_cases hrn : r.val = n
          · rw [if_pos (by omega)]
            have hreq : r = ⟨n, hn_lt⟩ := Fin.ext hrn
            rw [hreq]
          · rw [if_neg (by omega)]
            have hdr := disj_of_le hdisj_rw r.val r.isLt
            rw [hm7_o _ (by rcases hdr with h | h <;> omega) (by rcases hdr with h | h <;> omega)
                  (by rcases hdr with h | h <;> omega),
              hm5_o _ (by rcases hdr with h | h <;> omega)]
            exact hm_g r (by omega)
        · intro addr hr hw
          dsimp only [m_next]; rw [memWrite_getD, if_neg (by omega)]
          rw [hm7_o addr (by omega) (by omega) (by omega), hm5_o addr (by omega), hm_out addr hr hw])
    block_len f rs m hInv0
  obtain ⟨fl, rl, ml, hwl, ⟨hfl, _, hlen_l, hBl, _, hpres_l, hm_g_l, hm_out_l⟩⟩ := hloop
  rw [Nat.sub_zero] at hfl
  have hcomm : stepF * block_len = block_len * gatherStepFuel h_d := mul_comm _ _
  refine ⟨fl, rl, ml, hwl, by show f - (block_len * gatherStepFuel h_d + 1) ≤ fl; omega,
    hlen_l, hBl, hpres_l, fun r => hm_g_l r (Nat.zero_le _), hm_out_l⟩

end TrevisanGather

end Erdos78CZ16

end

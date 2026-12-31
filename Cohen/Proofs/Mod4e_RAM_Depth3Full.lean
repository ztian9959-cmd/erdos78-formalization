module

public import Mod4d_RAM_Depth3Eval

@[expose] public section


/-!
# Module 4e: Full 3-Layer `InRAM` Depth-3 Resilient Function Evaluator (`progDepth3Full`)

Composes `progEvalCode` (`Mod4d`) with variable-fuel `progForAll` / `progExists` combinators
to obtain a 100% verified, `InRAM`-certified, polynomial-fuel evaluator `progDepth3Full d`
for our explicit monotone depth-3 `AND-OR-AND` resilient function (`Mod3d_Depth3Resilient`):
- `progForAll_var_spec` & `progExists_var_spec`: composable variable-fuel specs (allowing
  arbitrary nesting depth of `ForAll` and `Exists` loops!).
- `progClauseBit d` & `progClauseBit_spec`: evaluates `m[x * p + evalCodeRec p x d code (b%p) (x%p)]`
  in exact `7 * d + 6` fuel.
- `progDepth3Full d` & `progDepth3Full_spec`: full 3-layer
  `∀ code < p^d, ∃ b < p, ∀ x < w, m[x * p + evalCodeRec ...] = true`
  in explicit polynomial fuel `O(d * w * p^(d + 1))` on 16 registers (`R = 15`), with ZERO `sorry`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ComposableQuantifiers

/-- Variable-fuel specification of `progForAll` (composable to arbitrary nesting depth!). -/
theorem progForAll_var_spec (R r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
    (h_cnt : r_cnt < R + 1) (h_res : r_res < R + 1) (h_bit : r_bit < R + 1) (h_one : r_one < R + 1)
    (h_cnt_res : r_cnt ≠ r_res) (h_cnt_one : r_cnt ≠ r_one) (h_res_one : r_res ≠ r_one)
    (c f N B : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (P : ℕ → Prop) [DecidablePred P]
    (Inv : List ℕ → Prop)
    (hInv_cnt : ∀ rs_x v, Inv rs_x → Inv (rs_x.set r_cnt v))
    (hInv_res : ∀ rs_x v, Inv rs_x → Inv (rs_x.set r_res v))
    (hlen : rs.length = R + 1)
    (hcnt_init : rs.getD r_cnt 0 = N)
    (hone_init : rs.getD r_one 0 = 1)
    (hInv_init : Inv rs)
    (hc1 : 1 ≤ c) (hcN : N ≤ c)
    (hf : (B + 4) * N + 2 ≤ f)
    (hbody : ∀ (k : ℕ) (f_b : ℕ) (rs_b : List ℕ),
      k < N → B ≤ f_b → rs_b.length = R + 1 →
      rs_b.getD r_cnt 0 = k → rs_b.getD r_one 0 = 1 →
      rs_b.getD r_res 0 ≤ 1 → Inv rs_b →
      ∃ (f_b' : ℕ) (rs_b' : List ℕ),
        evalRAM R body c f_b i rs_b m = some (f_b', rs_b', m) ∧
        f_b - B ≤ f_b' ∧ f_b' ≤ f_b ∧
        rs_b'.length = R + 1 ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_one 0 = 1 ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        Inv rs_b') :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM R (progForAll r_cnt r_res r_bit r_one body) c f i rs m = some (rem, rs', m) ∧
      f - ((B + 4) * N + 2) ≤ rem ∧ rem ≤ f ∧
      rs'.length = R + 1 ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_one 0 = 1 ∧
      rs'.getD r_res 0 = (if ∀ j < N, P j then 1 else 0) ∧
      Inv rs' := by
  have hm_cnt : r_cnt % (R + 1) = r_cnt := Nat.mod_eq_of_lt h_cnt
  have hm_res : r_res % (R + 1) = r_res := Nat.mod_eq_of_lt h_res
  have hm_bit : r_bit % (R + 1) = r_bit := Nat.mod_eq_of_lt h_bit
  have hm_one : r_one % (R + 1) = r_one := Nat.mod_eq_of_lt h_one
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f = f₁ + 1 := ⟨f - 1, by omega⟩
  have hstep0 : evalRAM R (progConst r_res 1) c f i rs m =
      some (f₁, rs.set r_res 1, m) := by
    rw [hf₁]; simp [evalRAM, progConst, ramPA, hm_res, Nat.min_eq_left hc1]
  let rs₀ := rs.set r_res 1
  have hrs₀_len : rs₀.length = R + 1 := by simp [rs₀, hlen]
  have hrs₀_cnt : rs₀.getD r_cnt 0 = N := by rw [getD_set_ne rs r_res r_cnt 1 h_cnt_res.symm, hcnt_init]
  have hrs₀_one : rs₀.getD r_one 0 = 1 := by rw [getD_set_ne rs r_res r_one 1 h_res_one, hone_init]
  have hrs₀_res : rs₀.getD r_res 0 = 1 := by rw [getD_set_eq rs r_res 1 (by omega)]
  let LoopInv : ℕ → ℕ → List ℕ → List Bool → Prop := fun k f_k rs_k m_k =>
    k ≤ N ∧ f₁ - (B + 4) * (N - k) ≤ f_k ∧ f_k ≤ f₁ ∧ (B + 4) * k + 1 ≤ f_k ∧
    m_k = m ∧ rs_k.length = R + 1 ∧
    rs_k.getD r_cnt 0 = k ∧ rs_k.getD r_one 0 = 1 ∧
    rs_k.getD r_res 0 = (if ∀ j, k ≤ j → j < N → P j then 1 else 0) ∧
    Inv rs_k
  have hLoopInv0 : LoopInv N f₁ rs₀ m := by
    refine ⟨le_rfl, by simp, le_rfl, by omega, rfl, hrs₀_len, hrs₀_cnt, hrs₀_one, ?_,
      hInv_res rs 1 hInv_init⟩
    have hvac : ∀ j, N ≤ j → j < N → P j := fun j h1 h2 => by omega
    rw [hrs₀_res, if_pos hvac]
  have hloop := ramPW_bounded_loop R r_cnt c
    (evalRAM R (progForAllBody r_cnt r_res r_bit r_one body)) i LoopInv
    (fun f_0 rs_0 m_0 hI => ⟨by rw [hm_cnt]; exact hI.2.2.2.2.2.2.1, by omega⟩)
    (fun k f_s rs_s m_s ⟨hkN, hfs_lo, hfs_hi, hfs_rem, hm_eq, hlen_s, hcnt_s, hone_s, hres_s, hInv_s⟩ => by
      cases hm_eq
      have hmul_k : (B + 4) * (k + 1) = (B + 4) * k + (B + 4) := by ring
      have hmul_nk : (B + 4) * (N - k) = (B + 4) * (N - (k + 1)) + (B + 4) := by
        have : N - k = (N - (k + 1)) + 1 := by omega
        rw [this]; ring
      refine ⟨by rw [hm_cnt, hcnt_s]; omega, by omega, ?_⟩
      obtain ⟨f_s1, hf_s1⟩ : ∃ f_s1, f_s - 1 = f_s1 + 1 := ⟨f_s - 2, by omega⟩
      have hsub : evalRAM R (progSub r_cnt r_cnt r_one) c (f_s - 1) i rs_s m =
          some (f_s1, rs_s.set r_cnt k, m) := by
        rw [hf_s1]; unfold evalRAM progSub ramPA; dsimp only
        rw [hm_cnt, hm_one, hcnt_s, hone_s, Nat.add_sub_cancel, Nat.min_eq_left (by omega : k ≤ c)]; rfl
      let rs₁ := rs_s.set r_cnt k
      have hrs₁_len : rs₁.length = R + 1 := by simp [rs₁, hlen_s]
      have hrs₁_cnt : rs₁.getD r_cnt 0 = k := by rw [getD_set_eq rs_s r_cnt k (by omega)]
      have hrs₁_one : rs₁.getD r_one 0 = 1 := by rw [getD_set_ne rs_s r_cnt r_one k h_cnt_one, hone_s]
      have hrs₁_res : rs₁.getD r_res 0 = rs_s.getD r_res 0 := by rw [getD_set_ne rs_s r_cnt r_res k h_cnt_res]
      have hres_le1 : rs₁.getD r_res 0 ≤ 1 := by rw [hrs₁_res, hres_s]; split_ifs <;> norm_num
      obtain ⟨f_b', rs₂, hbody_eval, hfb_lo, hfb_hi, hrs₂_len, hrs₂_cnt, hrs₂_one, hrs₂_res, hrs₂_bit, hInv₂⟩ :=
        hbody k f_s1 rs₁ (by omega) (by omega) hrs₁_len hrs₁_cnt hrs₁_one hres_le1 (hInv_cnt rs_s k hInv_s)
      obtain ⟨f_s2, hf_s2⟩ : ∃ f_s2, f_b' = f_s2 + 2 := ⟨f_b' - 2, by omega⟩
      have hmul_le1 : rs₂.getD r_res 0 * rs₂.getD r_bit 0 ≤ 1 := by
        rw [hrs₂_res, hrs₁_res, hres_s, hrs₂_bit]; split_ifs <;> norm_num
      have hmul : evalRAM R (progMul r_res r_res r_bit) c f_b' i rs₂ m =
          some (f_s2 + 1, rs₂.set r_res (rs₂.getD r_res 0 * rs₂.getD r_bit 0), m) := by
        rw [hf_s2]; unfold evalRAM progMul ramPA; dsimp only
        rw [hm_res, hm_bit, Nat.min_eq_left (by omega : rs₂.getD r_res 0 * rs₂.getD r_bit 0 ≤ c)]; rfl
      let rs₃ := rs₂.set r_res (rs₂.getD r_res 0 * rs₂.getD r_bit 0)
      refine ⟨f_s2, rs₃, m, ?_, by omega, ?_⟩
      · unfold progForAllBody
        rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hmul]
      · refine ⟨by omega, by omega, by omega, by omega, rfl, by simp [rs₃, hrs₂_len], ?_, ?_, ?_,
          hInv_res rs₂ _ hInv₂⟩
        · rw [getD_set_ne rs₂ r_res r_cnt _ h_cnt_res.symm, hrs₂_cnt]
        · rw [getD_set_ne rs₂ r_res r_one _ h_res_one, hrs₂_one]
        · rw [getD_set_eq rs₂ r_res _ (by omega), hrs₂_res, hrs₁_res, hres_s, hrs₂_bit]
          by_cases htail : ∀ j, k + 1 ≤ j → j < N → P j
          · by_cases hkP : P k
            · have hall : ∀ j, k ≤ j → j < N → P j := by
                intro j h1 h2; rcases eq_or_lt_of_le h1 with rfl | hlt
                · exact hkP
                · exact htail j (by omega) h2
              rw [if_pos htail, if_pos hkP, if_pos hall]
            · have hnot : ¬ ∀ j, k ≤ j → j < N → P j := fun hall => hkP (hall k le_rfl (by omega))
              rw [if_pos htail, if_neg hkP, if_neg hnot]
          · have hnot : ¬ ∀ j, k ≤ j → j < N → P j := fun hall => htail (fun j h1 h2 => hall j (by omega) h2)
            rw [if_neg htail, if_neg hnot]; simp)
    N f₁ rs₀ m hLoopInv0
  obtain ⟨k_fin, rs', m', hloop_eval, hInv_end⟩ := hloop
  obtain ⟨_, hk_lo, hk_hi, _, hm_end, hlen_end, hcnt_end, hone_end, hres_end, hInv_end'⟩ := hInv_end
  cases hm_end
  simp only [Nat.sub_zero] at hk_lo
  refine ⟨k_fin, rs', ?_, by omega, by omega, hlen_end, hcnt_end, hone_end, ?_, hInv_end'⟩
  · unfold progForAll; rw [evalRAM_seq _ _ _ _ _ _ _ _ hstep0]; exact hloop_eval
  · rw [hres_end]; congr 1; simp

/-- Variable-fuel specification of `progExists` (composable to arbitrary nesting depth!). -/
theorem progExists_var_spec (R r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
    (h_cnt : r_cnt < R + 1) (h_res : r_res < R + 1) (h_bit : r_bit < R + 1) (h_one : r_one < R + 1)
    (h_cnt_res : r_cnt ≠ r_res) (h_cnt_one : r_cnt ≠ r_one) (h_res_one : r_res ≠ r_one)
    (c f N B : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (P : ℕ → Prop) [DecidablePred P]
    (Inv : List ℕ → Prop)
    (hInv_cnt : ∀ rs_x v, Inv rs_x → Inv (rs_x.set r_cnt v))
    (hInv_res : ∀ rs_x v, Inv rs_x → Inv (rs_x.set r_res v))
    (hlen : rs.length = R + 1)
    (hcnt_init : rs.getD r_cnt 0 = N)
    (hone_init : rs.getD r_one 0 = 1)
    (hInv_init : Inv rs)
    (hc1 : 1 ≤ c) (hcN : N ≤ c)
    (hf : (B + 6) * N + 2 ≤ f)
    (hbody : ∀ (k : ℕ) (f_b : ℕ) (rs_b : List ℕ),
      k < N → B ≤ f_b → rs_b.length = R + 1 →
      rs_b.getD r_cnt 0 = k → rs_b.getD r_one 0 = 1 →
      rs_b.getD r_res 0 ≤ 1 → Inv rs_b →
      ∃ (f_b' : ℕ) (rs_b' : List ℕ),
        evalRAM R body c f_b i rs_b m = some (f_b', rs_b', m) ∧
        f_b - B ≤ f_b' ∧ f_b' ≤ f_b ∧
        rs_b'.length = R + 1 ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_one 0 = 1 ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        Inv rs_b') :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM R (progExists r_cnt r_res r_bit r_one body) c f i rs m = some (rem, rs', m) ∧
      f - ((B + 6) * N + 2) ≤ rem ∧ rem ≤ f ∧
      rs'.length = R + 1 ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_one 0 = 1 ∧
      rs'.getD r_res 0 = (if ∃ j < N, P j then 1 else 0) ∧
      Inv rs' := by
  classical
  have hm_cnt : r_cnt % (R + 1) = r_cnt := Nat.mod_eq_of_lt h_cnt
  have hm_res : r_res % (R + 1) = r_res := Nat.mod_eq_of_lt h_res
  have hm_bit : r_bit % (R + 1) = r_bit := Nat.mod_eq_of_lt h_bit
  have hm_one : r_one % (R + 1) = r_one := Nat.mod_eq_of_lt h_one
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f = f₁ + 1 := ⟨f - 1, by omega⟩
  have hstep0 : evalRAM R (progConst r_res 0) c f i rs m =
      some (f₁, rs.set r_res 0, m) := by
    rw [hf₁]; simp [evalRAM, progConst, ramPA, hm_res]
  let rs₀ := rs.set r_res 0
  have hrs₀_len : rs₀.length = R + 1 := by simp [rs₀, hlen]
  have hrs₀_cnt : rs₀.getD r_cnt 0 = N := by rw [getD_set_ne rs r_res r_cnt 0 h_cnt_res.symm, hcnt_init]
  have hrs₀_one : rs₀.getD r_one 0 = 1 := by rw [getD_set_ne rs r_res r_one 0 h_res_one, hone_init]
  have hrs₀_res : rs₀.getD r_res 0 = 0 := by rw [getD_set_eq rs r_res 0 (by omega)]
  let LoopInv : ℕ → ℕ → List ℕ → List Bool → Prop := fun k f_k rs_k m_k =>
    k ≤ N ∧ f₁ - (B + 6) * (N - k) ≤ f_k ∧ f_k ≤ f₁ ∧ (B + 6) * k + 1 ≤ f_k ∧
    m_k = m ∧ rs_k.length = R + 1 ∧
    rs_k.getD r_cnt 0 = k ∧ rs_k.getD r_one 0 = 1 ∧
    rs_k.getD r_res 0 = (if ∃ j, k ≤ j ∧ j < N ∧ P j then 1 else 0) ∧
    Inv rs_k
  have hLoopInv0 : LoopInv N f₁ rs₀ m := by
    refine ⟨le_rfl, by simp, le_rfl, by omega, rfl, hrs₀_len, hrs₀_cnt, hrs₀_one, ?_,
      hInv_res rs 0 hInv_init⟩
    have hvac : ¬ ∃ j, N ≤ j ∧ j < N ∧ P j := fun ⟨j, h1, h2, _⟩ => by omega
    rw [hrs₀_res, if_neg hvac]
  have hloop := ramPW_bounded_loop R r_cnt c
    (evalRAM R (progExistsBody r_cnt r_res r_bit r_one body)) i LoopInv
    (fun f_0 rs_0 m_0 hI => ⟨by rw [hm_cnt]; exact hI.2.2.2.2.2.2.1, by omega⟩)
    (fun k f_s rs_s m_s ⟨hkN, hfs_lo, hfs_hi, hfs_rem, hm_eq, hlen_s, hcnt_s, hone_s, hres_s, hInv_s⟩ => by
      cases hm_eq
      have hmul_k : (B + 6) * (k + 1) = (B + 6) * k + (B + 6) := by ring
      have hmul_nk : (B + 6) * (N - k) = (B + 6) * (N - (k + 1)) + (B + 6) := by
        have : N - k = (N - (k + 1)) + 1 := by omega
        rw [this]; ring
      refine ⟨by rw [hm_cnt, hcnt_s]; omega, by omega, ?_⟩
      obtain ⟨f_s1, hf_s1⟩ : ∃ f_s1, f_s - 1 = f_s1 + 1 := ⟨f_s - 2, by omega⟩
      have hsub : evalRAM R (progSub r_cnt r_cnt r_one) c (f_s - 1) i rs_s m =
          some (f_s1, rs_s.set r_cnt k, m) := by
        rw [hf_s1]; unfold evalRAM progSub ramPA; dsimp only
        rw [hm_cnt, hm_one, hcnt_s, hone_s, Nat.add_sub_cancel, Nat.min_eq_left (by omega : k ≤ c)]; rfl
      let rs₁ := rs_s.set r_cnt k
      have hrs₁_len : rs₁.length = R + 1 := by simp [rs₁, hlen_s]
      have hrs₁_cnt : rs₁.getD r_cnt 0 = k := by rw [getD_set_eq rs_s r_cnt k (by omega)]
      have hrs₁_one : rs₁.getD r_one 0 = 1 := by rw [getD_set_ne rs_s r_cnt r_one k h_cnt_one, hone_s]
      have hrs₁_res : rs₁.getD r_res 0 = rs_s.getD r_res 0 := by rw [getD_set_ne rs_s r_cnt r_res k h_cnt_res]
      have hres_le1 : rs₁.getD r_res 0 ≤ 1 := by rw [hrs₁_res, hres_s]; split_ifs <;> norm_num
      obtain ⟨f_b', rs₂, hbody_eval, hfb_lo, hfb_hi, hrs₂_len, hrs₂_cnt, hrs₂_one, hrs₂_res, hrs₂_bit, hInv₂⟩ :=
        hbody k f_s1 rs₁ (by omega) (by omega) hrs₁_len hrs₁_cnt hrs₁_one hres_le1 (hInv_cnt rs_s k hInv_s)
      by_cases hkP : P k
      · obtain ⟨f_n, hfn⟩ : ∃ f_n, f_b' = f_n + 4 := ⟨f_b' - 4, by omega⟩
        have hif : evalRAM R (.ite0 r_bit .skip (progConst r_res 1)) c f_b' i rs₂ m =
            some (f_n + 1, rs₂.set r_res 1, m) := by
          rw [hfn]; unfold evalRAM ramPI; dsimp only
          rw [hm_bit, hrs₂_bit, if_pos hkP]
          simp [evalRAM, progConst, ramPA, hm_res, Nat.min_eq_left hc1]
        refine ⟨f_n, rs₂.set r_res 1, m, ?_, by omega, ?_⟩
        · unfold progExistsBody
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hif]
        · refine ⟨by omega, by omega, by omega, by omega, rfl, by simp [hrs₂_len], ?_, ?_, ?_,
            hInv_res rs₂ 1 hInv₂⟩
          · rw [getD_set_ne rs₂ r_res r_cnt 1 h_cnt_res.symm, hrs₂_cnt]
          · rw [getD_set_ne rs₂ r_res r_one 1 h_res_one, hrs₂_one]
          · have hex : ∃ j, k ≤ j ∧ j < N ∧ P j := ⟨k, le_rfl, by omega, hkP⟩
            rw [getD_set_eq rs₂ r_res 1 (by omega), if_pos hex]
      · obtain ⟨f_n, hfn⟩ : ∃ f_n, f_b' = f_n + 2 := ⟨f_b' - 2, by omega⟩
        have hif : evalRAM R (.ite0 r_bit .skip (progConst r_res 1)) c f_b' i rs₂ m =
            some (f_n + 1, rs₂, m) := by
          rw [hfn]; unfold evalRAM ramPI; dsimp only
          rw [hm_bit, hrs₂_bit, if_neg hkP]; simp [evalRAM, ramP0]
        refine ⟨f_n, rs₂, m, ?_, by omega, ?_⟩
        · unfold progExistsBody
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hif]
        · refine ⟨by omega, by omega, by omega, by omega, rfl, hrs₂_len, hrs₂_cnt, hrs₂_one, ?_, hInv₂⟩
          rw [hrs₂_res, hrs₁_res, hres_s]
          congr 1; apply propext
          constructor
          · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
          · rintro ⟨j, h1, h2, h3⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact absurd h3 hkP
            · exact ⟨j, by omega, h2, h3⟩)
    N f₁ rs₀ m hLoopInv0
  obtain ⟨k_fin, rs', m', hloop_eval, hInv_end⟩ := hloop
  obtain ⟨_, hk_lo, hk_hi, _, hm_end, hlen_end, hcnt_end, hone_end, hres_end, hInv_end'⟩ := hInv_end
  cases hm_end
  simp only [Nat.sub_zero] at hk_lo
  refine ⟨k_fin, rs', ?_, by omega, by omega, hlen_end, hcnt_end, hone_end, ?_, hInv_end'⟩
  · unfold progExists; rw [evalRAM_seq _ _ _ _ _ _ _ _ hstep0]; exact hloop_eval
  · rw [hres_end]; congr 1; simp

end ComposableQuantifiers

section FullDepth3RAM

/-- Fixed 16-register layout (`R = 15`) for `progDepth3Full`:
- `0`: `r_out` (outer `ForAll` result)
- `1`: `r_p` (prime `p`)
- `2`: `r_w` (clause width `w`)
- `3`: `r_one` (constant `1`)
- `4`: `r_c_cnt` (outer `ForAll` counter `code < p^d`)
- `5`: `r_b_cnt` (middle `Exists` counter `b < p`)
- `6`: `r_b_res` (middle `Exists` result)
- `7`: `r_x_cnt` (inner `ForAll` counter `x < w`)
- `8`: `r_x_res` (inner `ForAll` result)
- `9`: `r_bit` (memory bit `m[x * p + y]`)
- `10`: `r_code` (scratch copy of `r_c_cnt`)
- `11`: `r_acc` (scratch accumulator `b % p`)
- `12`: `r_xpow` (scratch `x % p`)
- `13`: `r_dig` (scratch digit & address)
- `14`: `r_zero` (constant `0`) -/
def progClauseBit (d : ℕ) : RAMProg :=
  .seq (progAdd 10 4 14)
    (.seq (progMod 11 5 1)
      (.seq (progMod 12 7 1)
        (.seq (progEvalCode 10 11 12 7 1 13 d)
          (.seq (progMul 13 7 1)
            (.seq (progAdd 13 13 11)
              (progReadMem 9 13))))))

/-- Full 3-layer `InRAM` Depth-3 Resilient Function Evaluator:
given `r_p = p`, `r_w = w`, `r_one = 1`, `r_zero = 0`, `r_c_cnt = p^d`, computes
`r_out = if (∀ code < p^d, ∃ b < p, ∀ x < w, m[x * p + evalCodeRec p x d code (b%p) (x%p)] = true) then 1 else 0`! -/
def progDepth3Full (d : ℕ) : RAMProg :=
  progForAll 4 0 6 3
    (.seq (progAdd 5 1 14)
      (progExists 5 6 8 3
        (.seq (progAdd 7 2 14)
          (progForAll 7 8 9 3 (progClauseBit d)))))

/-- Exact fuel & correctness specification of `progClauseBit d` (consumes exact `7 * d + 6` fuel). -/
lemma progClauseBit_spec (d c f p w : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hp : 0 < p) (hlen : rs.length = 16)
    (hr1 : rs.getD 1 0 = p) (hr14 : rs.getD 14 0 = 0)
    (hx_lt : rs.getD 7 0 < w)
    (hcap_1 : 1 ≤ c) (hcap_code : rs.getD 4 0 ≤ c) (hcap_b : rs.getD 5 0 ≤ c)
    (hcap_p2 : p + p * p ≤ c) (hcap_wp : w * p + p ≤ c)
    (hf : 7 * d + 6 ≤ f) :
    let code := rs.getD 4 0
    let b := rs.getD 5 0
    let x := rs.getD 7 0
    ∃ rs' : List ℕ,
      evalRAM 15 (progClauseBit d) c f i rs m = some (f - (7 * d + 6), rs', m) ∧
      rs'.length = 16 ∧
      rs'.getD 9 0 = (if m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true then 1 else 0) ∧
      ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → rs'.getD j 0 = rs.getD j 0 := by
  intro code b x
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + (7 * d + 6) := ⟨f - (7 * d + 6), by omega⟩
  have h1 : evalRAM 15 (progAdd 10 4 14) c (f' + (7 * d + 6)) i rs m =
      some (f' + (7 * d + 5), rs.set 10 code, m) := by
    have heq : f' + (7 * d + 6) = (f' + (7 * d + 5)) + 1 := by omega
    rw [heq]; unfold evalRAM progAdd ramPA; dsimp only
    rw [hr14, add_zero, Nat.min_eq_left hcap_code]; rfl
  let r1 := rs.set 10 code
  have hr1_len : r1.length = 16 := by simp [r1, hlen]
  have h2 : evalRAM 15 (progMod 11 5 1) c (f' + (7 * d + 5)) i r1 m =
      some (f' + (7 * d + 4), r1.set 11 (b % p), m) := by
    have heq : f' + (7 * d + 5) = (f' + (7 * d + 4)) + 1 := by omega
    rw [heq]; unfold evalRAM progMod ramPA; dsimp only
    rw [getD_set_ne rs 10 5 _ (by decide), getD_set_ne rs 10 1 _ (by decide), hr1,
      Nat.min_eq_left ((Nat.mod_le b p).trans hcap_b)]; rfl
  let r2 := r1.set 11 (b % p)
  have hr2_len : r2.length = 16 := by simp [r2, hr1_len]
  have hx_le_c : x % p ≤ c := by
    have : x % p < p := Nat.mod_lt x hp
    omega
  have h3 : evalRAM 15 (progMod 12 7 1) c (f' + (7 * d + 4)) i r2 m =
      some (f' + (7 * d + 3), r2.set 12 (x % p), m) := by
    have heq : f' + (7 * d + 4) = (f' + (7 * d + 3)) + 1 := by omega
    rw [heq]; unfold evalRAM progMod ramPA; dsimp only
    rw [getD_set_ne r1 11 7 _ (by decide), getD_set_ne rs 10 7 _ (by decide),
      getD_set_ne r1 11 1 _ (by decide), getD_set_ne rs 10 1 _ (by decide), hr1,
      Nat.min_eq_left hx_le_c]; rfl
  let r3 := r2.set 12 (x % p)
  have hr3_len : r3.length = 16 := by simp [r3, hr2_len]
  have hr3_p : r3.getD 1 0 = p := by
    rw [getD_set_ne r2 12 1 _ (by decide), getD_set_ne r1 11 1 _ (by decide),
      getD_set_ne rs 10 1 _ (by decide), hr1]
  have hr3_x : r3.getD 7 0 = x := by
    rw [getD_set_ne r2 12 7 _ (by decide), getD_set_ne r1 11 7 _ (by decide),
      getD_set_ne rs 10 7 _ (by decide)]
  have hr3_acc : r3.getD 11 0 = b % p := by
    rw [getD_set_ne r2 12 11 _ (by decide), getD_set_eq r1 11 _ (by omega)]
  have hr3_xpow : r3.getD 12 0 = x % p := getD_set_eq r2 12 _ (by omega)
  have hr3_code : r3.getD 10 0 = code := by
    rw [getD_set_ne r2 12 10 _ (by decide), getD_set_ne r1 11 10 _ (by decide),
      getD_set_eq rs 10 _ (by omega)]
  have hpx_le : p * x ≤ c := by
    have : p * x ≤ p * w := Nat.mul_le_mul_left p hx_lt.le
    have : p * w = w * p := Nat.mul_comm p w
    omega
  obtain ⟨r4, h4, hr4_len, hr4_acc, hr4_other⟩ :=
    progEvalCode_spec 15 10 11 12 7 1 13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      c i m p x hp hcap_p2 hpx_le d (f' + (7 * d + 3)) r3 (by omega) hr3_len
      hr3_p hr3_x (by rw [hr3_acc]; exact Nat.mod_lt b hp)
      (by rw [hr3_xpow]; exact Nat.mod_lt x hp) (by rw [hr3_code]; exact hcap_code)
  have hr4_acc_eq : r4.getD 11 0 = evalCodeRec p x d code (b % p) (x % p) := by
    rw [hr4_acc, hr3_code, hr3_acc, hr3_xpow]
  have hr4_acc_lt : r4.getD 11 0 < p := by
    rw [hr4_acc_eq]
    cases d with
    | zero => exact Nat.mod_lt b hp
    | succ d' =>
      -- `evalCodeRec` for `d' + 1` ends with `% p` (by induction)
      have hlt : ∀ k cd ac xp, ac < p → evalCodeRec p x k cd ac xp < p := by
        intro k; induction k with
        | zero => intro _ ac _ hac; exact hac
        | succ m ihm => intro cd ac _ _; exact ihm _ _ _ (Nat.mod_lt _ hp)
      exact hlt (d' + 1) code (b % p) (x % p) (Nat.mod_lt b hp)
  have hr4_x : r4.getD 7 0 = x := by
    rw [hr4_other 7 (by decide) (by decide) (by decide) (by decide), hr3_x]
  have hr4_p : r4.getD 1 0 = p := by
    rw [hr4_other 1 (by decide) (by decide) (by decide) (by decide), hr3_p]
  have hxp_le : x * p ≤ c := by
    have : x * p ≤ w * p := Nat.mul_le_mul_right p hx_lt.le
    omega
  have h5 : evalRAM 15 (progMul 13 7 1) c (f' + (7 * d + 3) - 7 * d) i r4 m =
      some (f' + 2, r4.set 13 (x * p), m) := by
    have heq : f' + (7 * d + 3) - 7 * d = (f' + 2) + 1 := by omega
    rw [heq]; unfold evalRAM progMul ramPA; dsimp only
    rw [hr4_x, hr4_p, Nat.min_eq_left hxp_le]; rfl
  let r5 := r4.set 13 (x * p)
  have hr5_len : r5.length = 16 := by simp [r5, hr4_len]
  have haddr_le : x * p + r4.getD 11 0 ≤ c := by
    have : x * p ≤ w * p := Nat.mul_le_mul_right p hx_lt.le
    omega
  have h6 : evalRAM 15 (progAdd 13 13 11) c (f' + 2) i r5 m =
      some (f' + 1, r5.set 13 (x * p + r4.getD 11 0), m) := by
    unfold evalRAM progAdd ramPA; dsimp only
    rw [getD_set_eq r4 13 _ (by omega), getD_set_ne r4 13 11 _ (by decide),
      Nat.min_eq_left haddr_le]; rfl
  let r6 := r5.set 13 (x * p + r4.getD 11 0)
  have hr6_len : r6.length = 16 := by simp [r6, hr5_len]
  have hbit_le : (if m.getD (x * p + r4.getD 11 0) false = true then 1 else 0) ≤ c := by
    split_ifs <;> omega
  have h7 : evalRAM 15 (progReadMem 9 13) c (f' + 1) i r6 m =
      some (f', r6.set 9 (if m.getD (x * p + r4.getD 11 0) false = true then 1 else 0), m) := by
    unfold evalRAM progReadMem ramPA; dsimp only
    rw [getD_set_eq r5 13 _ (by omega), Nat.min_eq_left hbit_le]; rfl
  let r7 := r6.set 9 (if m.getD (x * p + r4.getD 11 0) false = true then 1 else 0)
  refine ⟨r7, ?_, by simp [r7, hr6_len], ?_, ?_⟩
  · unfold progClauseBit
    rw [evalRAM_seq _ _ _ _ _ _ _ _ h1, evalRAM_seq _ _ _ _ _ _ _ _ h2,
      evalRAM_seq _ _ _ _ _ _ _ _ h3, evalRAM_seq _ _ _ _ _ _ _ _ h4,
      evalRAM_seq _ _ _ _ _ _ _ _ h5, evalRAM_seq _ _ _ _ _ _ _ _ h6,
      Nat.add_sub_cancel]
    exact h7
  · rw [getD_set_eq r6 9 _ (by omega), hr4_acc_eq]
  · intro j hj9 hj10 hj11 hj12 hj13
    rw [getD_set_ne r6 9 j _ hj9.symm, getD_set_ne r5 13 j _ hj13.symm,
      getD_set_ne r4 13 j _ hj13.symm, hr4_other j hj10 hj11 hj12 hj13,
      getD_set_ne r2 12 j _ hj12.symm, getD_set_ne r1 11 j _ hj11.symm,
      getD_set_ne rs 10 j _ hj10.symm]

/-- **Full 3-Layer Depth-3 Resilient Function RAM Theorem**:
`progDepth3Full d` is `InRAM`-certified (`evalRAM_inRAM 15 (progDepth3Full d)`) and evaluates
`∀ code < p^d, ∃ b < p, ∀ x < w, m[x * p + evalCodeRec p x d code (b%p) (x%p)] = true`
into register `0` in explicit polynomial fuel! -/
theorem progDepth3Full_spec (d c f p w : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hp : 0 < p) (hlen : rs.length = 16)
    (hr1 : rs.getD 1 0 = p) (hr2 : rs.getD 2 0 = w)
    (hr3 : rs.getD 3 0 = 1) (hr4 : rs.getD 4 0 = p ^ d) (hr14 : rs.getD 14 0 = 0)
    (hcap_1 : 1 ≤ c) (hcap_pd : p ^ d ≤ c) (hcap_p2 : p + p * p ≤ c)
    (hcap_wp : w * p + p ≤ c) (hcap_w : w ≤ c) (hcap_p : p ≤ c)
    (hf : (((((7 * d + 6) + 4) * w + 3) + 6) * p + 3 + 4) * p ^ d + 2 ≤ f) :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM 15 (progDepth3Full d) c f i rs m = some (rem, rs', m) ∧
      rs'.length = 16 ∧
      rs'.getD 0 0 =
        (if ∀ code < p ^ d, ∃ b < p, ∀ x < w,
          m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true
         then 1 else 0) := by
  let Bx : ℕ := 7 * d + 6
  let Bb : ℕ := (Bx + 4) * w + 3
  let Bc : ℕ := (Bb + 6) * p + 3
  have houter := progForAll_var_spec 15 4 0 6 3
    (.seq (progAdd 5 1 14) (progExists 5 6 8 3 (.seq (progAdd 7 2 14) (progForAll 7 8 9 3 (progClauseBit d)))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c f (p ^ d) Bc i rs m
    (fun code => ∃ b < p, ∀ x < w, m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
    (fun rs_x => rs_x.getD 1 0 = p ∧ rs_x.getD 2 0 = w ∧ rs_x.getD 14 0 = 0)
    (fun rs_x v ⟨h1, h2, h14⟩ => ⟨by rw [getD_set_ne rs_x 4 1 v (by decide), h1],
      by rw [getD_set_ne rs_x 4 2 v (by decide), h2],
      by rw [getD_set_ne rs_x 4 14 v (by decide), h14]⟩)
    (fun rs_x v ⟨h1, h2, h14⟩ => ⟨by rw [getD_set_ne rs_x 0 1 v (by decide), h1],
      by rw [getD_set_ne rs_x 0 2 v (by decide), h2],
      by rw [getD_set_ne rs_x 0 14 v (by decide), h14]⟩)
    hlen hr4 hr3 ⟨hr1, hr2, hr14⟩ hcap_1 hcap_pd hf
    (fun code f_c rs_c hcode hfc hlen_c hcnt_c hone_c _ ⟨h1_c, h2_c, h14_c⟩ => by
      -- Middle layer: `r_5 := p`, then `progExists 5 6 8 3 ...`
      obtain ⟨f_c1, hfc1⟩ : ∃ f_c1, f_c = f_c1 + 1 := ⟨f_c - 1, by omega⟩
      have hset5 : evalRAM 15 (progAdd 5 1 14) c f_c i rs_c m =
          some (f_c1, rs_c.set 5 p, m) := by
        rw [hfc1]; unfold evalRAM progAdd ramPA; dsimp only
        rw [h1_c, h14_c, add_zero, Nat.min_eq_left hcap_p]; rfl
      let rs_c1 := rs_c.set 5 p
      have hmid := progExists_var_spec 15 5 6 8 3
        (.seq (progAdd 7 2 14) (progForAll 7 8 9 3 (progClauseBit d)))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        c f_c1 p Bb i rs_c1 m
        (fun b => ∀ x < w, m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
        (fun rs_y => rs_y.getD 0 0 = rs_c.getD 0 0 ∧ rs_y.getD 1 0 = p ∧ rs_y.getD 2 0 = w ∧
          rs_y.getD 4 0 = code ∧ rs_y.getD 14 0 = 0)
        (fun rs_y v ⟨h0, h1, h2, h4, h14⟩ =>
          ⟨by rw [getD_set_ne rs_y 5 0 v (by decide), h0],
           by rw [getD_set_ne rs_y 5 1 v (by decide), h1],
           by rw [getD_set_ne rs_y 5 2 v (by decide), h2],
           by rw [getD_set_ne rs_y 5 4 v (by decide), h4],
           by rw [getD_set_ne rs_y 5 14 v (by decide), h14]⟩)
        (fun rs_y v ⟨h0, h1, h2, h4, h14⟩ =>
          ⟨by rw [getD_set_ne rs_y 6 0 v (by decide), h0],
           by rw [getD_set_ne rs_y 6 1 v (by decide), h1],
           by rw [getD_set_ne rs_y 6 2 v (by decide), h2],
           by rw [getD_set_ne rs_y 6 4 v (by decide), h4],
           by rw [getD_set_ne rs_y 6 14 v (by decide), h14]⟩)
        (by simp [rs_c1, hlen_c])
        (getD_set_eq rs_c 5 p (by omega))
        (by rw [getD_set_ne rs_c 5 3 p (by decide), hone_c])
        ⟨by rw [getD_set_ne rs_c 5 0 p (by decide)],
         by rw [getD_set_ne rs_c 5 1 p (by decide), h1_c],
         by rw [getD_set_ne rs_c 5 2 p (by decide), h2_c],
         by rw [getD_set_ne rs_c 5 4 p (by decide), hcnt_c],
         by rw [getD_set_ne rs_c 5 14 p (by decide), h14_c]⟩
        hcap_1 hcap_p (by omega)
        (fun b f_b rs_b hb hfb hlen_b hcnt_b hone_b _ ⟨h0_b, h1_b, h2_b, h4_b, h14_b⟩ => by
          -- Inner layer: `r_7 := w`, then `progForAll 7 8 9 3 (progClauseBit d)`
          obtain ⟨f_b1, hfb1⟩ : ∃ f_b1, f_b = f_b1 + 1 := ⟨f_b - 1, by omega⟩
          have hset7 : evalRAM 15 (progAdd 7 2 14) c f_b i rs_b m =
              some (f_b1, rs_b.set 7 w, m) := by
            rw [hfb1]; unfold evalRAM progAdd ramPA; dsimp only
            rw [h2_b, h14_b, add_zero, Nat.min_eq_left hcap_w]; rfl
          let rs_b1 := rs_b.set 7 w
          have hinner := progForAll_var_spec 15 7 8 9 3 (progClauseBit d)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            c f_b1 w Bx i rs_b1 m
            (fun x => m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
            (fun rs_z => rs_z.getD 0 0 = rs_c.getD 0 0 ∧ rs_z.getD 1 0 = p ∧ rs_z.getD 2 0 = w ∧
              rs_z.getD 4 0 = code ∧ rs_z.getD 5 0 = b ∧ rs_z.getD 6 0 = rs_b.getD 6 0 ∧
              rs_z.getD 14 0 = 0)
            (fun rs_z v ⟨h0, h1, h2, h4, h5, h6, h14⟩ =>
              ⟨by rw [getD_set_ne rs_z 7 0 v (by decide), h0],
               by rw [getD_set_ne rs_z 7 1 v (by decide), h1],
               by rw [getD_set_ne rs_z 7 2 v (by decide), h2],
               by rw [getD_set_ne rs_z 7 4 v (by decide), h4],
               by rw [getD_set_ne rs_z 7 5 v (by decide), h5],
               by rw [getD_set_ne rs_z 7 6 v (by decide), h6],
               by rw [getD_set_ne rs_z 7 14 v (by decide), h14]⟩)
            (fun rs_z v ⟨h0, h1, h2, h4, h5, h6, h14⟩ =>
              ⟨by rw [getD_set_ne rs_z 8 0 v (by decide), h0],
               by rw [getD_set_ne rs_z 8 1 v (by decide), h1],
               by rw [getD_set_ne rs_z 8 2 v (by decide), h2],
               by rw [getD_set_ne rs_z 8 4 v (by decide), h4],
               by rw [getD_set_ne rs_z 8 5 v (by decide), h5],
               by rw [getD_set_ne rs_z 8 6 v (by decide), h6],
               by rw [getD_set_ne rs_z 8 14 v (by decide), h14]⟩)
            (by simp [rs_b1, hlen_b])
            (getD_set_eq rs_b 7 w (by omega))
            (by rw [getD_set_ne rs_b 7 3 w (by decide), hone_b])
            ⟨by rw [getD_set_ne rs_b 7 0 w (by decide), h0_b],
             by rw [getD_set_ne rs_b 7 1 w (by decide), h1_b],
             by rw [getD_set_ne rs_b 7 2 w (by decide), h2_b],
             by rw [getD_set_ne rs_b 7 4 w (by decide), h4_b],
             by rw [getD_set_ne rs_b 7 5 w (by decide), hcnt_b],
             by rw [getD_set_ne rs_b 7 6 w (by decide)],
             by rw [getD_set_ne rs_b 7 14 w (by decide), h14_b]⟩
            hcap_1 hcap_w (by omega)
            (fun x f_x rs_x hx hfx hlen_x hcnt_x hone_x _ ⟨h0_x, h1_x, h2_x, h4_x, h5_x, h6_x, h14_x⟩ => by
              obtain ⟨rs_x', heval_x, hlen_x', hbit_x, hother_x⟩ :=
                progClauseBit_spec d c f_x p w i rs_x m hp hlen_x h1_x h14_x
                  (by rw [hcnt_x]; exact hx) hcap_1
                  (by rw [h4_x]; omega) (by rw [h5_x]; omega) hcap_p2 hcap_wp hfx
              refine ⟨f_x - Bx, rs_x', heval_x, le_rfl, Nat.sub_le _ _, hlen_x',
                by rw [hother_x 7 (by decide) (by decide) (by decide) (by decide) (by decide), hcnt_x],
                by rw [hother_x 3 (by decide) (by decide) (by decide) (by decide) (by decide), hone_x],
                by rw [hother_x 8 (by decide) (by decide) (by decide) (by decide) (by decide)],
                by rw [hbit_x, h4_x, h5_x, hcnt_x],
                ⟨by rw [hother_x 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0_x],
                 by rw [hother_x 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1_x],
                 by rw [hother_x 2 (by decide) (by decide) (by decide) (by decide) (by decide), h2_x],
                 by rw [hother_x 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4_x],
                 by rw [hother_x 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5_x],
                 by rw [hother_x 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6_x],
                 by rw [hother_x 14 (by decide) (by decide) (by decide) (by decide) (by decide), h14_x]⟩⟩)
          obtain ⟨rem_x, rs_x', hinner_eval, hrx_lo, hrx_hi, hlen_x', _, hone_x', hres_x',
            ⟨h0', h1', h2', h4', h5', h6', h14'⟩⟩ := hinner
          refine ⟨rem_x, rs_x', ?_, by omega, by omega, hlen_x', h5', hone_x',
            h6', hres_x', ⟨h0', h1', h2', h4', h14'⟩⟩
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hset7]; exact hinner_eval)
      obtain ⟨rem_b, rs_b', hmid_eval, hrb_lo, hrb_hi, hlen_b', _, hone_b', hres_b',
        ⟨h0', h1', h2', h4', h14'⟩⟩ := hmid
      refine ⟨rem_b, rs_b', ?_, by omega, by omega, hlen_b', h4', hone_b', h0', hres_b', ⟨h1', h2', h14'⟩⟩
      rw [evalRAM_seq _ _ _ _ _ _ _ _ hset5]; exact hmid_eval)
  obtain ⟨rem, rs', heval, _, _, hlen', _, _, hres', _⟩ := houter
  exact ⟨rem, rs', heval, hlen', hres'⟩

end FullDepth3RAM

end Erdos78CZ16

end

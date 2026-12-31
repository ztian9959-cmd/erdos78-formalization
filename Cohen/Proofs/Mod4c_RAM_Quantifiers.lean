module

public import Mod4b_RAM_Horner

@[expose] public section


/-!
# Module 4c: Verified `InRAM` Boolean Quantifier Combinators (`ForAll` & `Exists`)

Builds general, composable `RAMProg` combinators for bounded universal (`∀ j < N`) and
existential (`∃ j < N`) Boolean loops over `RAMSem` using `ramPW_bounded_loop` (`Mod4a`):
1. `progForAll`: initializes `r_res := 1`, runs `body` for `j = N-1, ..., 0`, updates
   `r_res := r_res * r_bit`, and terminates cleanly with `r_res = if ∀ j < N, P j then 1 else 0`.
2. `progExists`: initializes `r_res := 0`, runs `body` for `j = N-1, ..., 0`, updates
   `if r_bit ≠ 0 then r_res := 1`, and terminates cleanly with `r_res = if ∃ j < N, P j then 1 else 0`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RAMQuantifiers

/-- Loop body for `progForAll`:
1. `r_cnt := r_cnt - r_one`
2. `body` (computes `r_bit ∈ {0, 1}` for index `r_cnt`)
3. `r_res := r_res * r_bit` -/
def progForAllBody (r_cnt r_res r_bit r_one : ℕ) (body : RAMProg) : RAMProg :=
  .seq (progSub r_cnt r_cnt r_one)
    (.seq body
      (progMul r_res r_res r_bit))

/-- Bounded universal quantifier loop:
`r_res := 1; while (r_cnt ≠ 0) do (r_cnt -= 1; body; r_res *= r_bit)`. -/
def progForAll (r_cnt r_res r_bit r_one : ℕ) (body : RAMProg) : RAMProg :=
  .seq (progConst r_res 1)
    (.whileNZ r_cnt (progForAllBody r_cnt r_res r_bit r_one body))

/-- Exact specification of `progForAll` via `ramPW_bounded_loop`. -/
theorem progForAll_spec (R r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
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
      ∃ rs_b' : List ℕ,
        evalRAM R body c f_b i rs_b m = some (f_b - B, rs_b', m) ∧
        rs_b'.length = R + 1 ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_one 0 = 1 ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        Inv rs_b') :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM R (progForAll r_cnt r_res r_bit r_one body) c f i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_res 0 = (if ∀ j < N, P j then 1 else 0) ∧
      Inv rs' := by
  have hm_cnt : r_cnt % (R + 1) = r_cnt := Nat.mod_eq_of_lt h_cnt
  have hm_res : r_res % (R + 1) = r_res := Nat.mod_eq_of_lt h_res
  have hm_bit : r_bit % (R + 1) = r_bit := Nat.mod_eq_of_lt h_bit
  have hm_one : r_one % (R + 1) = r_one := Nat.mod_eq_of_lt h_one
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f = f₁ + 1 := ⟨f - 1, by omega⟩
  have hstep0 : evalRAM R (progConst r_res 1) c f i rs m =
      some (f₁, rs.set r_res 1, m) := by
    rw [hf₁]
    simp [evalRAM, progConst, ramPA, hm_res, Nat.min_eq_left hc1]
  let rs₀ := rs.set r_res 1
  have hrs₀_len : rs₀.length = R + 1 := by simp [rs₀, hlen]
  have hrs₀_cnt : rs₀.getD r_cnt 0 = N := by
    rw [getD_set_ne rs r_res r_cnt 1 h_cnt_res.symm, hcnt_init]
  have hrs₀_one : rs₀.getD r_one 0 = 1 := by
    rw [getD_set_ne rs r_res r_one 1 h_res_one, hone_init]
  have hrs₀_res : rs₀.getD r_res 0 = 1 := by
    rw [getD_set_eq rs r_res 1 (by omega)]
  let LoopInv : ℕ → ℕ → List ℕ → List Bool → Prop := fun k f_k rs_k m_k =>
    k ≤ N ∧ (B + 4) * k + 1 ≤ f_k ∧ m_k = m ∧ rs_k.length = R + 1 ∧
    rs_k.getD r_cnt 0 = k ∧ rs_k.getD r_one 0 = 1 ∧
    rs_k.getD r_res 0 = (if ∀ j, k ≤ j → j < N → P j then 1 else 0) ∧
    Inv rs_k
  have hLoopInv0 : LoopInv N f₁ rs₀ m := by
    refine ⟨le_rfl, by omega, rfl, hrs₀_len, hrs₀_cnt, hrs₀_one, ?_, hInv_res rs 1 hInv_init⟩
    have hvac : ∀ j, N ≤ j → j < N → P j := fun j h1 h2 => by omega
    rw [hrs₀_res, if_pos hvac]
  have hloop := ramPW_bounded_loop R r_cnt c
    (evalRAM R (progForAllBody r_cnt r_res r_bit r_one body)) i LoopInv
    (fun f_0 rs_0 m_0 hI => ⟨by rw [hm_cnt]; exact hI.2.2.2.2.1, by omega⟩)
    (fun k f_s rs_s m_s ⟨hkN, hfs, hm_eq, hlen_s, hcnt_s, hone_s, hres_s, hInv_s⟩ => by
      cases hm_eq
      have hmul_k : (B + 4) * (k + 1) = (B + 4) * k + (B + 4) := by ring
      refine ⟨by rw [hm_cnt, hcnt_s]; omega, by omega, ?_⟩
      obtain ⟨f_s1, hf_s1⟩ : ∃ f_s1, f_s - 1 = f_s1 + 1 := ⟨f_s - 2, by omega⟩
      have hsub : evalRAM R (progSub r_cnt r_cnt r_one) c (f_s - 1) i rs_s m =
          some (f_s1, rs_s.set r_cnt k, m) := by
        rw [hf_s1]
        unfold evalRAM progSub ramPA
        dsimp only
        rw [hm_cnt, hm_one, hcnt_s, hone_s, Nat.add_sub_cancel, Nat.min_eq_left (by omega : k ≤ c)]
        rfl
      let rs₁ := rs_s.set r_cnt k
      have hrs₁_len : rs₁.length = R + 1 := by simp [rs₁, hlen_s]
      have hrs₁_cnt : rs₁.getD r_cnt 0 = k := by rw [getD_set_eq rs_s r_cnt k (by omega)]
      have hrs₁_one : rs₁.getD r_one 0 = 1 := by
        rw [getD_set_ne rs_s r_cnt r_one k h_cnt_one, hone_s]
      have hrs₁_res : rs₁.getD r_res 0 = rs_s.getD r_res 0 := by
        rw [getD_set_ne rs_s r_cnt r_res k h_cnt_res]
      have hres_le1 : rs₁.getD r_res 0 ≤ 1 := by rw [hrs₁_res, hres_s]; split_ifs <;> norm_num
      obtain ⟨rs₂, hbody_eval, hrs₂_len, hrs₂_cnt, hrs₂_one, hrs₂_res, hrs₂_bit, hInv₂⟩ :=
        hbody k f_s1 rs₁ (by omega) (by omega) hrs₁_len hrs₁_cnt hrs₁_one hres_le1 (hInv_cnt rs_s k hInv_s)
      obtain ⟨f_s2, hf_s2⟩ : ∃ f_s2, f_s1 - B = f_s2 + 2 := ⟨f_s1 - B - 2, by omega⟩
      have hmul_le1 : rs₂.getD r_res 0 * rs₂.getD r_bit 0 ≤ 1 := by
        rw [hrs₂_res, hrs₁_res, hres_s, hrs₂_bit]; split_ifs <;> norm_num
      have hmul : evalRAM R (progMul r_res r_res r_bit) c (f_s1 - B) i rs₂ m =
          some (f_s2 + 1, rs₂.set r_res (rs₂.getD r_res 0 * rs₂.getD r_bit 0), m) := by
        rw [hf_s2]
        unfold evalRAM progMul ramPA
        dsimp only
        rw [hm_res, hm_bit, Nat.min_eq_left (by omega : rs₂.getD r_res 0 * rs₂.getD r_bit 0 ≤ c)]
        rfl
      let rs₃ := rs₂.set r_res (rs₂.getD r_res 0 * rs₂.getD r_bit 0)
      refine ⟨f_s2, rs₃, m, ?_, by omega, ?_⟩
      · unfold progForAllBody
        rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hmul]
      · refine ⟨by omega, by omega, rfl, by simp [rs₃, hrs₂_len], ?_, ?_, ?_, hInv_res rs₂ _ hInv₂⟩
        · rw [getD_set_ne rs₂ r_res r_cnt _ h_cnt_res.symm, hrs₂_cnt]
        · rw [getD_set_ne rs₂ r_res r_one _ h_res_one, hrs₂_one]
        · rw [getD_set_eq rs₂ r_res _ (by omega), hrs₂_res, hrs₁_res, hres_s, hrs₂_bit]
          by_cases htail : ∀ j, k + 1 ≤ j → j < N → P j
          · by_cases hkP : P k
            · have hall : ∀ j, k ≤ j → j < N → P j := by
                intro j h1 h2
                rcases eq_or_lt_of_le h1 with rfl | hlt
                · exact hkP
                · exact htail j (by omega) h2
              rw [if_pos htail, if_pos hkP, if_pos hall]
            · have hnot : ¬ ∀ j, k ≤ j → j < N → P j := fun hall => hkP (hall k le_rfl (by omega))
              rw [if_pos htail, if_neg hkP, if_neg hnot]
          · have hnot : ¬ ∀ j, k ≤ j → j < N → P j := fun hall => htail (fun j h1 h2 => hall j (by omega) h2)
            rw [if_neg htail, if_neg hnot]
            simp)
    N f₁ rs₀ m hLoopInv0
  obtain ⟨k_fin, rs', m', hloop_eval, hInv_end⟩ := hloop
  obtain ⟨_, _, hm_end, hlen_end, hcnt_end, _, hres_end, hInv_end'⟩ := hInv_end
  cases hm_end
  refine ⟨k_fin, rs', ?_, hlen_end, hcnt_end, ?_, hInv_end'⟩
  · unfold progForAll
    rw [evalRAM_seq _ _ _ _ _ _ _ _ hstep0]
    exact hloop_eval
  · rw [hres_end]
    congr 1
    simp

/-- Loop body for `progExists`:
1. `r_cnt := r_cnt - r_one`
2. `body` (computes `r_bit ∈ {0, 1}` for index `r_cnt`)
3. `if r_bit ≠ 0 then r_res := 1 else skip` -/
def progExistsBody (r_cnt r_res r_bit r_one : ℕ) (body : RAMProg) : RAMProg :=
  .seq (progSub r_cnt r_cnt r_one)
    (.seq body
      (.ite0 r_bit .skip (progConst r_res 1)))

/-- Bounded existential quantifier loop:
`r_res := 0; while (r_cnt ≠ 0) do (r_cnt -= 1; body; if r_bit ≠ 0 then r_res := 1)`. -/
def progExists (r_cnt r_res r_bit r_one : ℕ) (body : RAMProg) : RAMProg :=
  .seq (progConst r_res 0)
    (.whileNZ r_cnt (progExistsBody r_cnt r_res r_bit r_one body))

/-- Exact specification of `progExists` via `ramPW_bounded_loop`. -/
theorem progExists_spec (R r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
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
      ∃ rs_b' : List ℕ,
        evalRAM R body c f_b i rs_b m = some (f_b - B, rs_b', m) ∧
        rs_b'.length = R + 1 ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_one 0 = 1 ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        Inv rs_b') :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM R (progExists r_cnt r_res r_bit r_one body) c f i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧
      rs'.getD r_cnt 0 = 0 ∧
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
    rw [hf₁]
    simp [evalRAM, progConst, ramPA, hm_res]
  let rs₀ := rs.set r_res 0
  have hrs₀_len : rs₀.length = R + 1 := by simp [rs₀, hlen]
  have hrs₀_cnt : rs₀.getD r_cnt 0 = N := by
    rw [getD_set_ne rs r_res r_cnt 0 h_cnt_res.symm, hcnt_init]
  have hrs₀_one : rs₀.getD r_one 0 = 1 := by
    rw [getD_set_ne rs r_res r_one 0 h_res_one, hone_init]
  have hrs₀_res : rs₀.getD r_res 0 = 0 := by
    rw [getD_set_eq rs r_res 0 (by omega)]
  let LoopInv : ℕ → ℕ → List ℕ → List Bool → Prop := fun k f_k rs_k m_k =>
    k ≤ N ∧ (B + 6) * k + 1 ≤ f_k ∧ m_k = m ∧ rs_k.length = R + 1 ∧
    rs_k.getD r_cnt 0 = k ∧ rs_k.getD r_one 0 = 1 ∧
    rs_k.getD r_res 0 = (if ∃ j, k ≤ j ∧ j < N ∧ P j then 1 else 0) ∧
    Inv rs_k
  have hLoopInv0 : LoopInv N f₁ rs₀ m := by
    refine ⟨le_rfl, by omega, rfl, hrs₀_len, hrs₀_cnt, hrs₀_one, ?_, hInv_res rs 0 hInv_init⟩
    have hvac : ¬ ∃ j, N ≤ j ∧ j < N ∧ P j := fun ⟨j, h1, h2, _⟩ => by omega
    rw [hrs₀_res, if_neg hvac]
  have hloop := ramPW_bounded_loop R r_cnt c
    (evalRAM R (progExistsBody r_cnt r_res r_bit r_one body)) i LoopInv
    (fun f_0 rs_0 m_0 hI => ⟨by rw [hm_cnt]; exact hI.2.2.2.2.1, by omega⟩)
    (fun k f_s rs_s m_s ⟨hkN, hfs, hm_eq, hlen_s, hcnt_s, hone_s, hres_s, hInv_s⟩ => by
      cases hm_eq
      have hmul_k : (B + 6) * (k + 1) = (B + 6) * k + (B + 6) := by ring
      refine ⟨by rw [hm_cnt, hcnt_s]; omega, by omega, ?_⟩
      obtain ⟨f_s1, hf_s1⟩ : ∃ f_s1, f_s - 1 = f_s1 + 1 := ⟨f_s - 2, by omega⟩
      have hsub : evalRAM R (progSub r_cnt r_cnt r_one) c (f_s - 1) i rs_s m =
          some (f_s1, rs_s.set r_cnt k, m) := by
        rw [hf_s1]
        unfold evalRAM progSub ramPA
        dsimp only
        rw [hm_cnt, hm_one, hcnt_s, hone_s, Nat.add_sub_cancel, Nat.min_eq_left (by omega : k ≤ c)]
        rfl
      let rs₁ := rs_s.set r_cnt k
      have hrs₁_len : rs₁.length = R + 1 := by simp [rs₁, hlen_s]
      have hrs₁_cnt : rs₁.getD r_cnt 0 = k := by rw [getD_set_eq rs_s r_cnt k (by omega)]
      have hrs₁_one : rs₁.getD r_one 0 = 1 := by
        rw [getD_set_ne rs_s r_cnt r_one k h_cnt_one, hone_s]
      have hrs₁_res : rs₁.getD r_res 0 = rs_s.getD r_res 0 := by
        rw [getD_set_ne rs_s r_cnt r_res k h_cnt_res]
      have hres_le1 : rs₁.getD r_res 0 ≤ 1 := by rw [hrs₁_res, hres_s]; split_ifs <;> norm_num
      obtain ⟨rs₂, hbody_eval, hrs₂_len, hrs₂_cnt, hrs₂_one, hrs₂_res, hrs₂_bit, hInv₂⟩ :=
        hbody k f_s1 rs₁ (by omega) (by omega) hrs₁_len hrs₁_cnt hrs₁_one hres_le1 (hInv_cnt rs_s k hInv_s)
      by_cases hkP : P k
      · obtain ⟨f_n, hfn⟩ : ∃ f_n, f_s1 - B = f_n + 4 := ⟨f_s1 - B - 4, by omega⟩
        have hif : evalRAM R (.ite0 r_bit .skip (progConst r_res 1)) c (f_s1 - B) i rs₂ m =
            some (f_n + 1, rs₂.set r_res 1, m) := by
          rw [hfn]
          unfold evalRAM ramPI
          dsimp only
          rw [hm_bit, hrs₂_bit, if_pos hkP]
          simp [evalRAM, progConst, ramPA, hm_res, Nat.min_eq_left hc1]
        refine ⟨f_n, rs₂.set r_res 1, m, ?_, by omega, ?_⟩
        · unfold progExistsBody
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hif]
        · refine ⟨by omega, by omega, rfl, by simp [hrs₂_len], ?_, ?_, ?_, hInv_res rs₂ 1 hInv₂⟩
          · rw [getD_set_ne rs₂ r_res r_cnt 1 h_cnt_res.symm, hrs₂_cnt]
          · rw [getD_set_ne rs₂ r_res r_one 1 h_res_one, hrs₂_one]
          · have hex : ∃ j, k ≤ j ∧ j < N ∧ P j := ⟨k, le_rfl, by omega, hkP⟩
            rw [getD_set_eq rs₂ r_res 1 (by omega), if_pos hex]
      · obtain ⟨f_n, hfn⟩ : ∃ f_n, f_s1 - B = f_n + 2 := ⟨f_s1 - B - 2, by omega⟩
        have hif : evalRAM R (.ite0 r_bit .skip (progConst r_res 1)) c (f_s1 - B) i rs₂ m =
            some (f_n + 1, rs₂, m) := by
          rw [hfn]
          unfold evalRAM ramPI
          dsimp only
          rw [hm_bit, hrs₂_bit, if_neg hkP]
          simp [evalRAM, ramP0]
        refine ⟨f_n, rs₂, m, ?_, by omega, ?_⟩
        · unfold progExistsBody
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hif]
        · refine ⟨by omega, by omega, rfl, hrs₂_len, hrs₂_cnt, hrs₂_one, ?_, hInv₂⟩
          rw [hrs₂_res, hrs₁_res, hres_s]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
          · rintro ⟨j, h1, h2, h3⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact absurd h3 hkP
            · exact ⟨j, by omega, h2, h3⟩)
    N f₁ rs₀ m hLoopInv0
  obtain ⟨k_fin, rs', m', hloop_eval, hInv_end⟩ := hloop
  obtain ⟨_, _, hm_end, hlen_end, hcnt_end, _, hres_end, hInv_end'⟩ := hInv_end
  cases hm_end
  refine ⟨k_fin, rs', ?_, hlen_end, hcnt_end, ?_, hInv_end'⟩
  · unfold progExists
    rw [evalRAM_seq _ _ _ _ _ _ _ _ hstep0]
    exact hloop_eval
  · rw [hres_end]
    congr 1
    simp

end RAMQuantifiers

end Erdos78CZ16

end

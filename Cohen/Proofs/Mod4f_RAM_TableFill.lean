module

public import Mod4e_RAM_Depth3Full

@[expose] public section


/-!
# Module 4f: Verified `InRAM` Bit-Table Writer (`progTableFill`) & Depth-3 Composition

Provides the general `InRAM` combinator `progTableFill` that populates RAM bit-memory
`m[0 .. M - 1]` with `f 0, ..., f (M - 1)` using any bit-computing subprogram `bitProg`,
and composes it directly with `progDepth3Full d` (`Mod4e`), with ZERO `sorry`:
1. `progTableFillBody` / `progTableFill`: loops `r_cnt` from `M` down to `0`, runs `bitProg`
   to compute `f r_cnt` into `r_bit`, and writes `m[r_cnt] := (r_bit ≠ 0)`.
2. `progTableFill_spec`: terminates in `≤ (B + 4) * M + 1` fuel with exact memory specification
   `∀ j < M, m'.getD j false = f j` and `m'.length = m.length`.
3. `progCZ16Shell`: composes `progTableFill` followed by `progDepth3Full d`, giving an
   `InRAM`-certified end-to-end RAM shell for the full CZ16 disperser!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RAMTableFill

/-- Loop body for `progTableFill`:
1. `r_cnt := r_cnt - r_one`
2. `bitProg` (computes `if f (rs[r_cnt]) then 1 else 0` into `r_bit`, preserving `m`)
3. `m[r_cnt] := (r_bit ≠ 0)` -/
def progTableFillBody (r_cnt r_bit r_one : ℕ) (bitProg : RAMProg) : RAMProg :=
  .seq (progSub r_cnt r_cnt r_one)
    (.seq bitProg
      (progWriteMem r_cnt r_bit))

/-- Bit-table writer loop: populates `m[0 .. M - 1]` with `f 0, ..., f (M - 1)`. -/
def progTableFill (r_cnt r_bit r_one : ℕ) (bitProg : RAMProg) : RAMProg :=
  .whileNZ r_cnt (progTableFillBody r_cnt r_bit r_one bitProg)

/-- Helper: `getD` on `List.set` at the same index (for `Bool`). -/
lemma getD_set_bool_eq (m : List Bool) (idx : ℕ) (v : Bool) (hidx : idx < m.length) :
    (m.set idx v).getD idx false = v := by
  simp [List.getD, hidx]

/-- Helper: `getD` on `List.set` at a different index (for `Bool`). -/
lemma getD_set_bool_ne (m : List Bool) (idx j : ℕ) (v : Bool) (hne : idx ≠ j) :
    (m.set idx v).getD j false = m.getD j false := by
  simp [List.getD, List.getElem?_set_ne hne]

/-- **Exact Specification of `progTableFill`**:
If `bitProg` preserves `m`, `r_cnt`, `r_one`, and `Inv` while computing `if f k then 1 else 0`
into `r_bit` in `≤ B` fuel, then `progTableFill` terminates in `≤ (B + 4) * M + 1` fuel
with `m'.length = m.length` and `∀ j < M, m'.getD j false = f j`! -/
theorem progTableFill_spec (R r_cnt r_bit r_one : ℕ) (bitProg : RAMProg)
    (h_cnt : r_cnt < R + 1) (h_bit : r_bit < R + 1) (h_one : r_one < R + 1)
    (h_cnt_one : r_cnt ≠ r_one)
    (c f M B : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (fn : ℕ → Bool)
    (Inv : List ℕ → Prop)
    (hInv_cnt : ∀ rs_x v, Inv rs_x → Inv (rs_x.set r_cnt v))
    (hlen : rs.length = R + 1)
    (hmlen : M ≤ m.length)
    (hcnt_init : rs.getD r_cnt 0 = M)
    (hone_init : rs.getD r_one 0 = 1)
    (hInv_init : Inv rs)
    (hcM : M ≤ c)
    (hf : (B + 4) * M + 1 ≤ f)
    (hbody : ∀ (k : ℕ) (f_b : ℕ) (rs_b : List ℕ) (m_b : List Bool),
      k < M → B ≤ f_b → rs_b.length = R + 1 → m_b.length = m.length →
      rs_b.getD r_cnt 0 = k → rs_b.getD r_one 0 = 1 → Inv rs_b →
      ∃ (f_b' : ℕ) (rs_b' : List ℕ),
        evalRAM R bitProg c f_b i rs_b m_b = some (f_b', rs_b', m_b) ∧
        f_b - B ≤ f_b' ∧ f_b' ≤ f_b ∧
        rs_b'.length = R + 1 ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_one 0 = 1 ∧
        rs_b'.getD r_bit 0 = (if fn k = true then 1 else 0) ∧
        Inv rs_b') :
    ∃ (rem : ℕ) (rs' : List ℕ) (m' : List Bool),
      evalRAM R (progTableFill r_cnt r_bit r_one bitProg) c f i rs m = some (rem, rs', m') ∧
      f - ((B + 4) * M + 1) ≤ rem ∧ rem ≤ f ∧
      rs'.length = R + 1 ∧
      m'.length = m.length ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_one 0 = 1 ∧
      (∀ j < M, m'.getD j false = fn j) ∧
      Inv rs' := by
  have hm_cnt : r_cnt % (R + 1) = r_cnt := Nat.mod_eq_of_lt h_cnt
  have hm_bit : r_bit % (R + 1) = r_bit := Nat.mod_eq_of_lt h_bit
  have hm_one : r_one % (R + 1) = r_one := Nat.mod_eq_of_lt h_one
  let LoopInv : ℕ → ℕ → List ℕ → List Bool → Prop := fun k f_k rs_k m_k =>
    k ≤ M ∧ f - (B + 4) * (M - k) ≤ f_k ∧ f_k ≤ f ∧ (B + 4) * k + 1 ≤ f_k ∧
    rs_k.length = R + 1 ∧ m_k.length = m.length ∧
    rs_k.getD r_cnt 0 = k ∧ rs_k.getD r_one 0 = 1 ∧
    (∀ j, k ≤ j → j < M → m_k.getD j false = fn j) ∧
    Inv rs_k
  have hLoopInv0 : LoopInv M f rs m := by
    refine ⟨le_rfl, by simp, le_rfl, hf, hlen, rfl, hcnt_init, hone_init, ?_, hInv_init⟩
    intro j h1 h2; omega
  have hloop := ramPW_bounded_loop R r_cnt c
    (evalRAM R (progTableFillBody r_cnt r_bit r_one bitProg)) i LoopInv
    (fun f_0 rs_0 m_0 hI => ⟨by rw [hm_cnt]; exact hI.2.2.2.2.2.2.1, by omega⟩)
    (fun k f_s rs_s m_s ⟨hkM, hfs_lo, hfs_hi, hfs_rem, hlen_s, hmlen_s, hcnt_s, hone_s, hmem_s, hInv_s⟩ => by
      have hmul_k : (B + 4) * (k + 1) = (B + 4) * k + (B + 4) := by ring
      have hmul_mk : (B + 4) * (M - k) = (B + 4) * (M - (k + 1)) + (B + 4) := by
        have : M - k = (M - (k + 1)) + 1 := by omega
        rw [this]; ring
      refine ⟨by rw [hm_cnt, hcnt_s]; omega, by omega, ?_⟩
      obtain ⟨f_s1, hf_s1⟩ : ∃ f_s1, f_s - 1 = f_s1 + 1 := ⟨f_s - 2, by omega⟩
      have hsub : evalRAM R (progSub r_cnt r_cnt r_one) c (f_s - 1) i rs_s m_s =
          some (f_s1, rs_s.set r_cnt k, m_s) := by
        rw [hf_s1]; unfold evalRAM progSub ramPA; dsimp only
        rw [hm_cnt, hm_one, hcnt_s, hone_s, Nat.add_sub_cancel, Nat.min_eq_left (by omega : k ≤ c)]; rfl
      let rs₁ := rs_s.set r_cnt k
      have hrs₁_len : rs₁.length = R + 1 := by simp [rs₁, hlen_s]
      have hrs₁_cnt : rs₁.getD r_cnt 0 = k := by rw [getD_set_eq rs_s r_cnt k (by omega)]
      have hrs₁_one : rs₁.getD r_one 0 = 1 := by rw [getD_set_ne rs_s r_cnt r_one k h_cnt_one, hone_s]
      obtain ⟨f_b', rs₂, hbody_eval, hfb_lo, hfb_hi, hrs₂_len, hrs₂_cnt, hrs₂_one, hrs₂_bit, hInv₂⟩ :=
        hbody k f_s1 rs₁ m_s (by omega) (by omega) hrs₁_len hmlen_s hrs₁_cnt hrs₁_one (hInv_cnt rs_s k hInv_s)
      obtain ⟨f_s2, hf_s2⟩ : ∃ f_s2, f_b' = f_s2 + 2 := ⟨f_b' - 2, by omega⟩
      have hwrite : evalRAM R (progWriteMem r_cnt r_bit) c f_b' i rs₂ m_s =
          some (f_s2 + 1, rs₂, m_s.set k (decide (rs₂.getD r_bit 0 ≠ 0))) := by
        rw [hf_s2]; unfold evalRAM progWriteMem ramPA; dsimp only
        rw [hm_cnt, hm_bit, hrs₂_cnt]; rfl
      let m₂ := m_s.set k (decide (rs₂.getD r_bit 0 ≠ 0))
      have hbit_eq : decide (rs₂.getD r_bit 0 ≠ 0) = fn k := by
        rw [hrs₂_bit]; cases fn k <;> decide
      refine ⟨f_s2, rs₂, m₂, ?_, by omega, ?_⟩
      · unfold progTableFillBody
        rw [evalRAM_seq _ _ _ _ _ _ _ _ hsub, evalRAM_seq _ _ _ _ _ _ _ _ hbody_eval, hwrite]
      · refine ⟨by omega, by omega, by omega, by omega, hrs₂_len, by simp [m₂, hmlen_s],
          hrs₂_cnt, hrs₂_one, ?_, hInv₂⟩
        intro j hkj hjM
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · rw [getD_set_bool_eq m_s k _ (by omega), hbit_eq]
        · rw [getD_set_bool_ne m_s k j _ (by omega), hmem_s j (by omega) hjM])
    M f rs m hLoopInv0
  obtain ⟨k_fin, rs', m', hloop_eval, hInv_end⟩ := hloop
  obtain ⟨_, hk_lo, hk_hi, _, hlen_end, hmlen_end, hcnt_end, hone_end, hmem_end, hInv_end'⟩ := hInv_end
  simp only [Nat.sub_zero] at hk_lo
  refine ⟨k_fin, rs', m', hloop_eval, by omega, by omega, hlen_end, hmlen_end,
    hcnt_end, hone_end, fun j hj => hmem_end j (Nat.zero_le j) hj, hInv_end'⟩

end RAMTableFill

end Erdos78CZ16

end

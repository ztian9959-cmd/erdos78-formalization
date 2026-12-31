module

public import AG_RAMToTM2
public import AG_VarDegRAM
public import Mod4f_RAM_TableFill

@[expose] public section


/-!
# AG_RAMBridge: Compositional `evalRAMB` Hoare Logic & `progDepth3Var` Bridge

Provides the unified Hoare-style reasoning layer for `AG_RAMToTM2.evalRAMB`:
1. Single-step rules for all 10 `RAMProg` opcodes (`progConst`..`progReadIn`), `seq`, `ite0`.
2. `evalRAMB_whileNZ_bounded`: bounded-iteration loop invariant rule for `.whileNZ`.
3. `evalRAMB_mono_B`: register-bound monotonicity (`B₁ ≤ B₂`).
4. `evalRAMB_forAll`, `evalRAMB_exists`, `evalRAMB_tableFill`: verified `evalRAMB` specs for
   the existing `Mod4c`/`Mod4f` control combinators.
5. `progDepth3Var_evalRAMB_spec`: bridges `AG_VarDegRAM.progDepth3Var` into `evalRAMB R B`
   for ANY register count `17 ≤ R` and bound `B`, preserving registers `≥ 18` and memory `m`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section EvalRAMBHoare

/-- Register-bound invariant predicate: all `R + 1` registers are `≤ B`. -/
abbrev RegsBound (R B : ℕ) (rs : List ℕ) : Prop :=
  ∀ r : Fin (R + 1), rs.getD r.val 0 ≤ B

lemma regsBound_of_forall {R B : ℕ} {rs : List ℕ} (h : ∀ r, rs.getD r 0 ≤ B) :
    RegsBound R B rs := fun r => h r.val

lemma regsBound_set {R B : ℕ} {rs : List ℕ} (hrs : RegsBound R B rs) (idx v : ℕ) (hv : v ≤ B) :
    RegsBound R B (rs.set idx v) := by
  intro r
  by_cases h : r.val = idx
  · subst h
    by_cases hlt : r.val < rs.length
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self (by simp [hlt])]; exact hv
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; exact Nat.zero_le _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h), ← List.getD_eq_getElem?_getD]
    exact hrs r

lemma regsBound_mono {R B₁ B₂ : ℕ} {rs : List ℕ} (hB : B₁ ≤ B₂) (h : RegsBound R B₁ rs) :
    RegsBound R B₂ rs := fun r => (h r).trans hB

lemma getD_set_eq_of_lt (rs : List ℕ) (idx v : ℕ) (h : idx < rs.length) :
    (rs.set idx v).getD idx 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_set_self (by simp [h])]

lemma getD_set_ne_of_ne (rs : List ℕ) (idx j v : ℕ) (h : idx ≠ j) :
    (rs.set idx v).getD j 0 = rs.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

lemma evalRAMB_skip (R B f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    evalRAMB R B .skip f i rs m = some (f, rs, m) := rfl

lemma evalRAMB_op (R B o d a b : ℕ) (ho : o < 10) (f : ℕ) (i : List Bool)
    (rs : List ℕ) (m : List Bool) (hB : RegsBound R B rs) :
    evalRAMB R B (.op o d a b ho) (f + 1) i rs m =
      some (f, (evalOpExt R o d a b i rs m).1, (evalOpExt R o d a b i rs m).2) := by
  simp only [evalRAMB, if_pos hB]

lemma evalRAMB_const {R B d a f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progConst d a) (f + 1) i rs m = some (f, rs.set d a, m) := by
  rw [progConst, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd]

lemma evalRAMB_add {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progAdd d a b) (f + 1) i rs m =
      some (f, rs.set d (rs.getD a 0 + rs.getD b 0), m) := by
  rw [progAdd, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_sub {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progSub d a b) (f + 1) i rs m =
      some (f, rs.set d (rs.getD a 0 - rs.getD b 0), m) := by
  rw [progSub, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_mul {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progMul d a b) (f + 1) i rs m =
      some (f, rs.set d (rs.getD a 0 * rs.getD b 0), m) := by
  rw [progMul, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_div {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progDiv d a b) (f + 1) i rs m =
      some (f, rs.set d (rs.getD a 0 / rs.getD b 0), m) := by
  rw [progDiv, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_mod {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progMod d a b) (f + 1) i rs m =
      some (f, rs.set d (rs.getD a 0 % rs.getD b 0), m) := by
  rw [progMod, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_le {R B d a b f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hb : b < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progLe d a b) (f + 1) i rs m =
      some (f, rs.set d (if rs.getD a 0 ≤ rs.getD b 0 then 1 else 0), m) := by
  rw [progLe, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma evalRAMB_readMem {R B d a f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progReadMem d a) (f + 1) i rs m =
      some (f, rs.set d (if m.getD (rs.getD a 0) false then 1 else 0), m) := by
  rw [progReadMem, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha]

lemma evalRAMB_writeMem {R B d a f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progWriteMem d a) (f + 1) i rs m =
      some (f, rs, memWrite m (rs.getD d 0) (decide (rs.getD a 0 ≠ 0))) := by
  rw [progWriteMem, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha]

lemma evalRAMB_readIn {R B d a f : ℕ} {i : List Bool} {rs : List ℕ} {m : List Bool}
    (hd : d < R + 1) (ha : a < R + 1) (hB : RegsBound R B rs) :
    evalRAMB R B (progReadIn d a) (f + 1) i rs m =
      some (f, rs.set d (if i.getD (rs.getD a 0) false then 1 else 0), m) := by
  rw [progReadIn, evalRAMB_op _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [evalOpExt, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha]

lemma evalRAMB_seq {R B f k1 k2 : ℕ} {g1 g2 : RAMProg} {i : List Bool}
    {rs r1 r2 : List ℕ} {m m1 m2 : List Bool}
    (h1 : evalRAMB R B g1 f i rs m = some (k1, r1, m1))
    (h2 : evalRAMB R B g2 k1 i r1 m1 = some (k2, r2, m2)) :
    evalRAMB R B (.seq g1 g2) f i rs m = some (k2, r2, m2) := by
  simp only [evalRAMB, h1, Option.bind_some, h2]

lemma evalRAMB_ite0_zero {R B q f k : ℕ} {g1 g2 : RAMProg} {i : List Bool}
    {rs rs' : List ℕ} {m m' : List Bool}
    (hq : rs.getD (q % (R + 1)) 0 = 0)
    (h1 : evalRAMB R B g1 f i rs m = some (k, rs', m')) :
    evalRAMB R B (.ite0 q g1 g2) (f + 1) i rs m = some (k, rs', m') := by
  simp only [evalRAMB, if_pos hq, h1]

lemma evalRAMB_ite0_nz {R B q f k : ℕ} {g1 g2 : RAMProg} {i : List Bool}
    {rs rs' : List ℕ} {m m' : List Bool}
    (hq : rs.getD (q % (R + 1)) 0 ≠ 0)
    (h2 : evalRAMB R B g2 f i rs m = some (k + 1, rs', m')) :
    evalRAMB R B (.ite0 q g1 g2) (f + 1) i rs m = some (k, rs', m') := by
  simp only [evalRAMB, if_neg hq, h2]

lemma evalWhileB_mono_iters {R q : ℕ}
    {gb : ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)} :
    ∀ n1 n2 f i rs m res, n1 ≤ n2 →
      evalWhileB R q gb n1 f i rs m = some res →
      evalWhileB R q gb n2 f i rs m = some res := by
  intro n1
  induction n1 with
  | zero => intro n2 f i rs m res _ h; simp [evalWhileB] at h
  | succ n1 ih =>
    intro n2 f i rs m res hle h
    cases n2 with
    | zero => omega
    | succ n2 =>
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        simp only [evalWhileB] at h ⊢
        split_ifs at h ⊢ with hq
        · exact h
        · cases hgb : gb f i rs m with
          | none => simp [hgb] at h
          | some val =>
            rcases val with ⟨k1, r1, m1⟩
            cases k1 with
            | zero => simp [hgb] at h
            | succ k1 =>
              simp only [hgb] at h ⊢
              exact ih n2 k1 i r1 m1 res (by omega) h

/-- Bounded-iteration Hoare rule for `evalRAMB R B (.whileNZ q gb)`. -/
theorem evalRAMB_whileNZ_bounded (R B q : ℕ) (gb : RAMProg) (i : List Bool)
    (Inv : ℕ → ℕ → List ℕ → List Bool → Prop)
    (hzero : ∀ f rs m, Inv 0 f rs m → rs.getD (q % (R + 1)) 0 = 0 ∧ 1 ≤ f)
    (hstep : ∀ n f rs m, Inv (n + 1) f rs m →
      rs.getD (q % (R + 1)) 0 ≠ 0 ∧ 1 ≤ f ∧
      ∃ k' r' m', evalRAMB R B gb (f - 1) i rs m = some (k' + 1, r', m') ∧
        Inv n k' r' m') :
    ∀ n f rs m, Inv n f rs m →
      ∃ k' r' m', evalRAMB R B (.whileNZ q gb) f i rs m = some (k', r', m') ∧
        Inv 0 (k' + 1) r' m' := by
  have haux : ∀ n f rs m, Inv n f rs m →
      ∃ k' r' m', evalWhileB R q (evalRAMB R B gb) (n + 1) f i rs m = some (k', r', m') ∧
        Inv 0 (k' + 1) r' m' ∧ n ≤ f := by
    intro n
    induction n with
    | zero =>
      intro f rs m hInv
      obtain ⟨hq, hf⟩ := hzero f rs m hInv
      cases f with
      | zero => omega
      | succ f =>
        refine ⟨f, rs, m, ?_, hInv, Nat.zero_le _⟩
        simp only [evalWhileB, if_pos hq]
    | succ n ih =>
      intro f rs m hInv
      obtain ⟨hq, hf, k1, r1, m1, hgb, hInv1⟩ := hstep n f rs m hInv
      cases f with
      | zero => omega
      | succ f =>
        simp only [Nat.add_sub_cancel] at hgb
        obtain ⟨k', r', m', hrest, hInv0, hnk⟩ := ih k1 r1 m1 hInv1
        have ⟨hk1, _⟩ := evalRAMB_inv R B gb f i rs m (k1 + 1) r1 m1 hgb
        refine ⟨k', r', m', ?_, hInv0, by omega⟩
        simp only [evalWhileB, if_neg hq, hgb]
        exact hrest
  intro n f rs m hInv
  obtain ⟨k', r', m', hew, hInv0, hnf⟩ := haux n f rs m hInv
  refine ⟨k', r', m', ?_, hInv0⟩
  simp only [evalRAMB]
  exact evalWhileB_mono_iters (n + 1) (f + 1) f i rs m (k', r', m') (by omega) hew

/-- Monotonicity of `evalRAMB` in the register upper bound `B`. -/
theorem evalRAMB_mono_B {R B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (prog : RAMProg) :
    ∀ f i rs m res,
      evalRAMB R B₁ prog f i rs m = some res →
      evalRAMB R B₂ prog f i rs m = some res := by
  induction prog with
  | skip => intro f i rs m res h; exact h
  | op o d a b ho =>
    intro f i rs m res h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      simp only [evalRAMB] at h ⊢
      split_ifs at h with h1
      rw [if_pos (regsBound_mono hB h1)]
      exact h
  | seq g1 g2 ih1 ih2 =>
    intro f i rs m res h
    simp only [evalRAMB, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨⟨k1, r1, m1⟩, h1, h2⟩
    exact ⟨⟨k1, r1, m1⟩, ih1 _ _ _ _ _ h1, ih2 _ _ _ _ _ h2⟩
  | ite0 q g1 g2 ih1 ih2 =>
    intro f i rs m res h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      simp only [evalRAMB] at h ⊢
      split_ifs at h ⊢ with hq
      · exact ih1 _ _ _ _ _ h
      · cases h2 : evalRAMB R B₁ g2 f i rs m with
        | none => simp [h2] at h
        | some val =>
          rcases val with ⟨k1, r1, m1⟩
          cases k1 with
          | zero => simp [h2] at h
          | succ k1 =>
            simp only [h2] at h
            rw [ih2 _ _ _ _ _ h2]
            exact h
  | whileNZ q gb ih =>
    intro f i rs m res h
    simp only [evalRAMB] at h ⊢
    have haux : ∀ n f rs m res,
        evalWhileB R q (evalRAMB R B₁ gb) n f i rs m = some res →
        evalWhileB R q (evalRAMB R B₂ gb) n f i rs m = some res := by
      intro n
      induction n with
      | zero => intro f rs m res h; simp [evalWhileB] at h
      | succ n ihn =>
        intro f rs m res h
        cases f with
        | zero => simp [evalWhileB] at h
        | succ f =>
          simp only [evalWhileB] at h ⊢
          split_ifs at h ⊢ with hq
          · exact h
          · cases hgb : evalRAMB R B₁ gb f i rs m with
            | none => simp [hgb] at h
            | some val =>
              rcases val with ⟨k1, r1, m1⟩
              cases k1 with
              | zero => simp [hgb] at h
              | succ k1 =>
                simp only [hgb] at h
                rw [ih _ _ _ _ _ hgb]
                exact ihn _ _ _ _ h
    exact haux (f + 1) f rs m res h

end EvalRAMBHoare

section ControlCombinatorsB
open scoped Classical

/-- `evalRAMB` specification for `Mod4c.progForAll` (variable-fuel body, arbitrary `R` and frame `Keep`). -/
theorem evalRAMB_forAll (R B r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
    (hcnt_lt : r_cnt < R + 1) (hres_lt : r_res < R + 1)
    (hbit_lt : r_bit < R + 1) (hone_lt : r_one < R + 1)
    (h_cr : r_cnt ≠ r_res) (_h_cb : r_cnt ≠ r_bit) (h_co : r_cnt ≠ r_one)
    (_h_rb : r_res ≠ r_bit) (h_ro : r_res ≠ r_one) (_h_bo : r_bit ≠ r_one)
    (P : ℕ → Prop) [DecidablePred P] (Keep : ℕ → Prop)
    (hK_cnt : ¬ Keep r_cnt) (hK_res : ¬ Keep r_res) (_hK_bit : ¬ Keep r_bit)
    (BodyCost : ℕ) (i : List Bool) (m : List Bool)
    (n f : ℕ) (rs : List ℕ) (hB1 : 1 ≤ B)
    (hlen : rs.length = R + 1) (hB_init : RegsBound R B rs)
    (hcnt : rs.getD r_cnt 0 = n) (hone : rs.getD r_one 0 = 1)
    (hbody : ∀ (k f_b : ℕ) (rs_b : List ℕ),
      k < n →
      BodyCost ≤ f_b →
      rs_b.length = R + 1 →
      RegsBound R B rs_b →
      rs_b.getD r_cnt 0 = k →
      rs_b.getD r_one 0 = 1 →
      (∀ j, Keep j → rs_b.getD j 0 = rs.getD j 0) →
      ∃ rem_b rs_b',
        evalRAMB R B body f_b i rs_b m = some (rem_b, rs_b', m) ∧
        f_b - BodyCost ≤ rem_b ∧
        rs_b'.length = R + 1 ∧
        RegsBound R B rs_b' ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_one 0 = 1 ∧
        (∀ j, Keep j → rs_b'.getD j 0 = rs_b.getD j 0))
    (hf : (BodyCost + 4) * n + 2 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progForAll r_cnt r_res r_bit r_one body) f i rs m = some (rem, rs', m) ∧
      f - ((BodyCost + 4) * n + 2) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_res 0 = (if ∀ k < n, P k then 1 else 0) ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_one 0 = 1 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  have h1 : evalRAMB R B (progConst r_res 1) f i rs m =
      some (f - 1, rs.set r_res 1, m) := by
    cases f with
    | zero => omega
    | succ f =>
      exact evalRAMB_const hres_lt hB_init
  let rs0 := rs.set r_res 1
  have hlen0 : rs0.length = R + 1 := by simp [rs0, hlen]
  have hB0 : RegsBound R B rs0 := regsBound_set hB_init r_res 1 hB1
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    m_c = m ∧
    (BodyCost + 4) * rem_n + 1 ≤ f_c ∧
    f - 1 - (BodyCost + 4) * (n - rem_n) ≤ f_c ∧
    rem_n ≤ n ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_res 0 = (if ∀ k, rem_n ≤ k → k < n → P k then 1 else 0) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv_init : Inv n (f - 1) rs0 m := by
    refine ⟨rfl, by omega, by omega, le_rfl, hlen0, hB0, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne_of_ne _ _ _ _ h_cr.symm, hcnt]
    · rw [getD_set_ne_of_ne _ _ _ _ h_ro, hone]
    · rw [getD_set_eq_of_lt _ _ _ (by omega)]
      simp only [show (∀ k, n ≤ k → k < n → P k) ↔ True from ⟨fun _ => trivial, fun _ k h1 h2 => by omega⟩,
        ↓reduceIte]
    · intro j hjK
      have hjr : r_res ≠ j := fun h => hK_res (h ▸ hjK)
      rw [getD_set_ne_of_ne _ _ _ _ hjr]
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt (progForAllBody r_cnt r_res r_bit r_one body) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, hcnt_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt_lt, hcnt_c], by omega⟩)
    (fun k f_c r_c m_c ⟨hm_c, hf_c, hf_lb, hk_le, hlen_c, hB_c, hcnt_c, hone_c, hres_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by
        rw [Nat.mod_eq_of_lt hcnt_lt, hcnt_c]; omega
      have hmul1 : (BodyCost + 4) * (k + 1) = (BodyCost + 4) * k + (BodyCost + 4) := by ring
      have hmul2 : (BodyCost + 4) * (n - k) = (BodyCost + 4) * (n - (k + 1)) + (BodyCost + 4) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; ring
      refine ⟨hne, by omega, ?_⟩
      -- Step 1: r_cnt := r_cnt - r_one = k
      have hs1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m =
          some (f_c - 2, r_c.set r_cnt k, m) := by
        have hpos : 1 ≤ f_c - 1 := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos]
        rw [evalRAMB_sub hcnt_lt hcnt_lt hone_lt hB_c, hcnt_c, hone_c]; rfl
      let r1 := r_c.set r_cnt k
      have hlen1 : r1.length = R + 1 := by simp [r1, hlen_c]
      have hB1' : RegsBound R B r1 := regsBound_set hB_c r_cnt k (by
        have := hB_c ⟨r_cnt, hcnt_lt⟩; rw [hcnt_c] at this; omega)
      have hcnt1 : r1.getD r_cnt 0 = k := getD_set_eq_of_lt _ _ _ (by omega)
      have hone1 : r1.getD r_one 0 = 1 := by rw [getD_set_ne_of_ne _ _ _ _ h_co, hone_c]
      have hres1 : r1.getD r_res 0 = r_c.getD r_res 0 := getD_set_ne_of_ne _ _ _ _ h_cr
      have hkeep1 : ∀ j, Keep j → r1.getD j 0 = rs.getD j 0 := by
        intro j hjK
        have hjc : r_cnt ≠ j := fun h => hK_cnt (h ▸ hjK)
        rw [getD_set_ne_of_ne _ _ _ _ hjc, hpres_c j hjK]
      -- Step 2: body
      obtain ⟨rem_b, r2, hs2, hrem_b, hlen2, hB2, hbit2, hcnt2, hres2, hone2, hpres2⟩ :=
        hbody k (f_c - 2) r1 (by omega) (by omega) hlen1 hB1' hcnt1 hone1 hkeep1
      -- Step 3: r_res := r_res * r_bit
      have hs3 : evalRAMB R B (progMul r_res r_res r_bit) rem_b i r2 m =
          some (rem_b - 1, r2.set r_res (r2.getD r_res 0 * r2.getD r_bit 0), m) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ rem_b by omega)]
        exact evalRAMB_mul hres_lt hres_lt hbit_lt hB2
      let r3 := r2.set r_res (r2.getD r_res 0 * r2.getD r_bit 0)
      have hres3_val : r2.getD r_res 0 * r2.getD r_bit 0 =
          (if ∀ j, k ≤ j → j < n → P j then 1 else 0) := by
        rw [hres2, hres1, hres_c, hbit2]
        by_cases hPk : P k <;> by_cases hrest : ∀ j, k + 1 ≤ j → j < n → P j
        · rw [if_pos hrest, if_pos hPk, if_pos (fun j h1 h2 => by
            by_cases hjk : j = k
            · subst hjk; exact hPk
            · exact hrest j (by omega) h2)]
        · rw [if_neg hrest, if_pos hPk, if_neg (fun hall => hrest (fun j h1 h2 => hall j (by omega) h2))]
        · rw [if_pos hrest, if_neg hPk, if_neg (fun hall => hPk (hall k le_rfl (by omega)))]
        · rw [if_neg hrest, if_neg hPk, if_neg (fun hall => hPk (hall k le_rfl (by omega)))]
      refine ⟨rem_b - 2, r3, m, ?_, ?_⟩
      · have hrem_eq : rem_b - 1 = (rem_b - 2) + 1 := by omega
        rw [hrem_eq] at hs3
        exact evalRAMB_seq hs1 (evalRAMB_seq hs2 hs3)
      · refine ⟨rfl, by omega, by omega, by omega, by simp [r3, hlen2], ?_, ?_, ?_, ?_, ?_⟩
        · apply regsBound_set hB2
          rw [hres3_val]; split_ifs <;> omega
        · rw [getD_set_ne_of_ne _ _ _ _ h_cr.symm, hcnt2]
        · rw [getD_set_ne_of_ne _ _ _ _ h_ro, hone2]
        · rw [getD_set_eq_of_lt _ _ _ (by omega), hres3_val]
        · intro j hjK
          have hjr : r_res ≠ j := fun h => hK_res (h ▸ hjK)
          rw [getD_set_ne_of_ne _ _ _ _ hjr, hpres2 j hjK, hkeep1 j hjK])
    n (f - 1) rs0 m hInv_init
  obtain ⟨k', r', m', hwl, ⟨hm', _, hf_lb, _, hlen', hB', hcnt', hone', hres', hpres'⟩⟩ := hloop
  cases hm'
  have hsub0 : n - 0 = n := Nat.sub_zero n
  rw [hsub0] at hf_lb
  refine ⟨k', r', evalRAMB_seq h1 hwl, by omega, hlen', hB', ?_, hcnt', hone', hpres'⟩
  rw [hres']
  congr 1; exact propext ⟨fun h k hk => h k (Nat.zero_le k) hk, fun h k _ hk => h k hk⟩

/-- `evalRAMB` specification for `Mod4c.progExists` (variable-fuel body, arbitrary `R` and frame `Keep`). -/
theorem evalRAMB_exists (R B r_cnt r_res r_bit r_one : ℕ) (body : RAMProg)
    (hcnt_lt : r_cnt < R + 1) (hres_lt : r_res < R + 1)
    (hbit_lt : r_bit < R + 1) (hone_lt : r_one < R + 1)
    (h_cr : r_cnt ≠ r_res) (_h_cb : r_cnt ≠ r_bit) (h_co : r_cnt ≠ r_one)
    (_h_rb : r_res ≠ r_bit) (h_ro : r_res ≠ r_one) (_h_bo : r_bit ≠ r_one)
    (P : ℕ → Prop) [DecidablePred P] (Keep : ℕ → Prop)
    (hK_cnt : ¬ Keep r_cnt) (hK_res : ¬ Keep r_res) (_hK_bit : ¬ Keep r_bit)
    (BodyCost : ℕ) (i : List Bool) (m : List Bool)
    (n f : ℕ) (rs : List ℕ) (hB2 : 2 ≤ B)
    (hlen : rs.length = R + 1) (hB_init : RegsBound R B rs)
    (hcnt : rs.getD r_cnt 0 = n) (hone : rs.getD r_one 0 = 1)
    (hbody : ∀ (k f_b : ℕ) (rs_b : List ℕ),
      k < n →
      BodyCost ≤ f_b →
      rs_b.length = R + 1 →
      RegsBound R B rs_b →
      rs_b.getD r_cnt 0 = k →
      rs_b.getD r_one 0 = 1 →
      (∀ j, Keep j → rs_b.getD j 0 = rs.getD j 0) →
      ∃ rem_b rs_b',
        evalRAMB R B body f_b i rs_b m = some (rem_b, rs_b', m) ∧
        f_b - BodyCost ≤ rem_b ∧
        rs_b'.length = R + 1 ∧
        RegsBound R B rs_b' ∧
        rs_b'.getD r_bit 0 = (if P k then 1 else 0) ∧
        rs_b'.getD r_cnt 0 = k ∧
        rs_b'.getD r_res 0 = rs_b.getD r_res 0 ∧
        rs_b'.getD r_one 0 = 1 ∧
        (∀ j, Keep j → rs_b'.getD j 0 = rs_b.getD j 0))
    (hf : (BodyCost + 6) * n + 3 ≤ f) :
    ∃ rem rs',
      evalRAMB R B (progExists r_cnt r_res r_bit r_one body) f i rs m = some (rem, rs', m) ∧
      f - ((BodyCost + 6) * n + 3) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD r_res 0 = (if ∃ k < n, P k then 1 else 0) ∧
      rs'.getD r_cnt 0 = 0 ∧
      rs'.getD r_one 0 = 1 ∧
      (∀ j, Keep j → rs'.getD j 0 = rs.getD j 0) := by
  have h1 : evalRAMB R B (progConst r_res 0) f i rs m =
      some (f - 1, rs.set r_res 0, m) := by
    cases f with
    | zero => omega
    | succ f =>
      exact evalRAMB_const hres_lt hB_init
  let rs0 := rs.set r_res 0
  have hlen0 : rs0.length = R + 1 := by simp [rs0, hlen]
  have hB0 : RegsBound R B rs0 := regsBound_set hB_init r_res 0 (Nat.zero_le _)
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n f_c r_c m_c =>
    m_c = m ∧
    (BodyCost + 6) * rem_n + 2 ≤ f_c ∧
    f - 1 - (BodyCost + 6) * (n - rem_n) ≤ f_c ∧
    rem_n ≤ n ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD r_cnt 0 = rem_n ∧
    r_c.getD r_one 0 = 1 ∧
    r_c.getD r_res 0 = (if ∃ k, rem_n ≤ k ∧ k < n ∧ P k then 1 else 0) ∧
    (∀ j, Keep j → r_c.getD j 0 = rs.getD j 0)
  have hInv_init : Inv n (f - 1) rs0 m := by
    refine ⟨rfl, by omega, by omega, le_rfl, hlen0, hB0, ?_, ?_, ?_, ?_⟩
    · rw [getD_set_ne_of_ne _ _ _ _ h_cr.symm, hcnt]
    · rw [getD_set_ne_of_ne _ _ _ _ h_ro, hone]
    · rw [getD_set_eq_of_lt _ _ _ (by omega)]
      simp only [show ¬ (∃ k, n ≤ k ∧ k < n ∧ P k) from by rintro ⟨k, h1, h2, _⟩; omega, ↓reduceIte]
    · intro j hjK
      have hjr : r_res ≠ j := fun h => hK_res (h ▸ hjK)
      rw [getD_set_ne_of_ne _ _ _ _ hjr]
  have hloop := evalRAMB_whileNZ_bounded R B r_cnt (progExistsBody r_cnt r_res r_bit r_one body) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, hcnt_c, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt hcnt_lt, hcnt_c], by omega⟩)
    (fun k f_c r_c m_c ⟨hm_c, hf_c, hf_lb, hk_le, hlen_c, hB_c, hcnt_c, hone_c, hres_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (r_cnt % (R + 1)) 0 ≠ 0 := by
        rw [Nat.mod_eq_of_lt hcnt_lt, hcnt_c]; omega
      have hmul1 : (BodyCost + 6) * (k + 1) = (BodyCost + 6) * k + (BodyCost + 6) := by ring
      have hmul2 : (BodyCost + 6) * (n - k) = (BodyCost + 6) * (n - (k + 1)) + (BodyCost + 6) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega]; ring
      refine ⟨hne, by omega, ?_⟩
      -- Step 1: r_cnt := k
      have hs1 : evalRAMB R B (progSub r_cnt r_cnt r_one) (f_c - 1) i r_c m =
          some (f_c - 2, r_c.set r_cnt k, m) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f_c - 1 by omega)]
        rw [evalRAMB_sub hcnt_lt hcnt_lt hone_lt hB_c, hcnt_c, hone_c]; rfl
      let r1 := r_c.set r_cnt k
      have hlen1 : r1.length = R + 1 := by simp [r1, hlen_c]
      have hB1' : RegsBound R B r1 := regsBound_set hB_c r_cnt k (by
        have := hB_c ⟨r_cnt, hcnt_lt⟩; rw [hcnt_c] at this; omega)
      have hcnt1 : r1.getD r_cnt 0 = k := getD_set_eq_of_lt _ _ _ (by omega)
      have hone1 : r1.getD r_one 0 = 1 := by rw [getD_set_ne_of_ne _ _ _ _ h_co, hone_c]
      have hres1 : r1.getD r_res 0 = r_c.getD r_res 0 := getD_set_ne_of_ne _ _ _ _ h_cr
      have hkeep1 : ∀ j, Keep j → r1.getD j 0 = rs.getD j 0 := by
        intro j hjK
        have hjc : r_cnt ≠ j := fun h => hK_cnt (h ▸ hjK)
        rw [getD_set_ne_of_ne _ _ _ _ hjc, hpres_c j hjK]
      -- Step 2: body
      obtain ⟨rem_b, r2, hs2, hrem_b, hlen2, hB2', hbit2, hcnt2, hres2, hone2, hpres2⟩ :=
        hbody k (f_c - 2) r1 (by omega) (by omega) hlen1 hB1' hcnt1 hone1 hkeep1
      -- Step 3: ite0 r_bit .skip (progConst r_res 1)
      by_cases hPk : P k
      · have hbit_nz : r2.getD (r_bit % (R + 1)) 0 ≠ 0 := by
          rw [Nat.mod_eq_of_lt hbit_lt, hbit2, if_pos hPk]; decide
        have hs3 : evalRAMB R B (.ite0 r_bit .skip (progConst r_res 1)) rem_b i r2 m =
            some (rem_b - 3, r2.set r_res 1, m) := by
          have hrem3 : rem_b = (rem_b - 3) + 3 := by omega
          rw [hrem3]
          apply evalRAMB_ite0_nz hbit_nz
          rw [show (rem_b - 3) + 2 = ((rem_b - 3) + 1) + 1 by omega]
          exact evalRAMB_const hres_lt hB2'
        let r3 := r2.set r_res 1
        refine ⟨rem_b - 4, r3, m, ?_, ?_⟩
        · have hrem4 : rem_b - 3 = (rem_b - 4) + 1 := by omega
          rw [hrem4] at hs3
          exact evalRAMB_seq hs1 (evalRAMB_seq hs2 hs3)
        · refine ⟨rfl, by omega, by omega, by omega, by simp [r3, hlen2], ?_, ?_, ?_, ?_, ?_⟩
          · exact regsBound_set hB2' r_res 1 (by omega)
          · rw [getD_set_ne_of_ne _ _ _ _ h_cr.symm, hcnt2]
          · rw [getD_set_ne_of_ne _ _ _ _ h_ro, hone2]
          · rw [getD_set_eq_of_lt _ _ _ (by omega), if_pos ⟨k, le_rfl, by omega, hPk⟩]
          · intro j hjK
            have hjr : r_res ≠ j := fun h => hK_res (h ▸ hjK)
            rw [getD_set_ne_of_ne _ _ _ _ hjr, hpres2 j hjK, hkeep1 j hjK]
      · have hbit_z : r2.getD (r_bit % (R + 1)) 0 = 0 := by
          rw [Nat.mod_eq_of_lt hbit_lt, hbit2, if_neg hPk]
        have hs3 : evalRAMB R B (.ite0 r_bit .skip (progConst r_res 1)) rem_b i r2 m =
            some (rem_b - 1, r2, m) := by
          have hrem1 : rem_b = (rem_b - 1) + 1 := by omega
          rw [hrem1]
          exact evalRAMB_ite0_zero hbit_z (evalRAMB_skip _ _ _ _ _ _)
        refine ⟨rem_b - 2, r2, m, ?_, ?_⟩
        · have hrem2 : rem_b - 1 = (rem_b - 2) + 1 := by omega
          rw [hrem2] at hs3
          exact evalRAMB_seq hs1 (evalRAMB_seq hs2 hs3)
        · refine ⟨rfl, by omega, by omega, by omega, hlen2, hB2', hcnt2, hone2, ?_, ?_⟩
          · rw [hres2, hres1, hres_c]
            congr 1; apply propext; constructor
            · rintro ⟨j, hj1, hj2, hPj⟩; exact ⟨j, by omega, hj2, hPj⟩
            · rintro ⟨j, hj1, hj2, hPj⟩
              by_cases hjk : j = k
              · subst hjk; exact absurd hPj hPk
              · exact ⟨j, by omega, hj2, hPj⟩
          · intro j hjK; rw [hpres2 j hjK, hkeep1 j hjK])
    n (f - 1) rs0 m hInv_init
  obtain ⟨k', r', m', hwl, ⟨hm', _, hf_lb, _, hlen', hB', hcnt', hone', hres', hpres'⟩⟩ := hloop
  cases hm'
  have hsub0 : n - 0 = n := Nat.sub_zero n
  rw [hsub0] at hf_lb
  refine ⟨k', r', evalRAMB_seq h1 hwl, by omega, hlen', hB', ?_, hcnt', hone', hpres'⟩
  rw [hres']
  congr 1
  exact propext ⟨fun ⟨k, _, hk, hP⟩ => ⟨k, hk, hP⟩, fun ⟨k, hk, hP⟩ => ⟨k, Nat.zero_le k, hk, hP⟩⟩

end ControlCombinatorsB

section ProgDepth3VarBridge

/-- `evalRAMB` specification for `progEvalCodeVar` (arbitrary `17 ≤ R`, bound `B`). -/
lemma progEvalCodeVar_evalRAMB_spec (R B p : ℕ) (hR : 17 ≤ R) (hp : 0 < p)
    (i m : List Bool) (hB_p2 : p + p * p ≤ B) (k f : ℕ) (rs : List ℕ)
    (hlen : rs.length = R + 1) (hB_init : RegsBound R B rs)
    (hr1 : rs.getD 1 0 = p) (hr3 : rs.getD 3 0 = 1) (hr16 : rs.getD 16 0 = k)
    (hr11 : rs.getD 11 0 < p) (hr12 : rs.getD 12 0 < p) (hr7 : rs.getD 7 0 < p)
    (hf : 10 * k + 1 ≤ f) :
    ∃ rs' : List ℕ,
      evalRAMB R B progEvalCodeVar f i rs m = some (f - (10 * k + 1), rs', m) ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD 11 0 = evalCodeRec p (rs.getD 7 0) k (rs.getD 10 0) (rs.getD 11 0) (rs.getD 12 0) ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → rs'.getD j 0 = rs.getD j 0) := by
  let x := rs.getD 7 0
  let target := evalCodeRec p x k (rs.getD 10 0) (rs.getD 11 0) (rs.getD 12 0)
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun n f_c r_c m_c =>
    m_c = m ∧
    f_c = f - 10 * (k - n) ∧
    n ≤ k ∧
    r_c.length = R + 1 ∧
    RegsBound R B r_c ∧
    r_c.getD 1 0 = p ∧
    r_c.getD 3 0 = 1 ∧
    r_c.getD 7 0 = x ∧
    r_c.getD 16 0 = n ∧
    r_c.getD 11 0 < p ∧
    r_c.getD 12 0 < p ∧
    evalCodeRec p x n (r_c.getD 10 0) (r_c.getD 11 0) (r_c.getD 12 0) = target ∧
    (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → r_c.getD j 0 = rs.getD j 0)
  have hInv0 : Inv k f rs m :=
    ⟨rfl, by simp, le_rfl, hlen, hB_init, hr1, hr3, rfl, hr16, hr11, hr12, rfl, fun _ _ _ _ _ _ => rfl⟩
  have hloop := evalRAMB_whileNZ_bounded R B 16
    (.seq (progEvalCodeStep 10 11 12 7 1 13) (progSub 16 16 3)) i Inv
    (fun f_c r_c m_c ⟨_, hf_c, _, _, _, _, _, _, hr16_c, _, _, _, _⟩ =>
      ⟨by rw [Nat.mod_eq_of_lt (by omega : 16 < R + 1), hr16_c], by omega⟩)
    (fun n f_c r_c m_c ⟨hm_c, hf_c, hn_le, hlen_c, hB_c, hr1_c, hr3_c, hr7_c, hr16_c, hr11_c, hr12_c, hrec_c, hpres_c⟩ => by
      cases hm_c
      have hne : r_c.getD (16 % (R + 1)) 0 ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega : 16 < R + 1), hr16_c]; omega
      refine ⟨hne, by omega, ?_⟩
      let code_v := r_c.getD 10 0
      let acc_v := r_c.getD 11 0
      let xpow_v := r_c.getD 12 0
      have hcode_le : code_v ≤ B := hB_c ⟨10, by omega⟩
      have hdig_lt : code_v % p < p := Nat.mod_lt _ hp
      have hprod1_le : (code_v % p) * xpow_v ≤ p * p := Nat.mul_le_mul hdig_lt.le hr12_c.le
      have hsum1_le : acc_v + (code_v % p) * xpow_v ≤ B := by omega
      have hprod2_le : xpow_v * x ≤ B := by
        have : xpow_v * x ≤ p * p := Nat.mul_le_mul hr12_c.le hr7.le
        omega
      have hf10 : f_c - 1 = (f_c - 10) + 9 := by omega
      -- s1: reg 13 := code % p
      let r1 := r_c.set 13 (code_v % p)
      have hs1 : evalRAMB R B (progMod 13 10 1) ((f_c - 10) + 9) i r_c m = some ((f_c - 10) + 8, r1, m) := by
        rw [evalRAMB_mod (by omega) (by omega) (by omega) hB_c, hr1_c]
      have hB1 : RegsBound R B r1 := regsBound_set hB_c 13 _ (by omega)
      -- s2: reg 10 := code / p
      let r2 := r1.set 10 (code_v / p)
      have hs2 : evalRAMB R B (progDiv 10 10 1) ((f_c - 10) + 8) i r1 m = some ((f_c - 10) + 7, r2, m) := by
        rw [evalRAMB_div (by omega) (by omega) (by omega) hB1]
        dsimp only [r1, r2, code_v]
        rw [getD_set_ne_of_ne r_c 13 10 _ (by decide), getD_set_ne_of_ne r_c 13 1 _ (by decide), hr1_c]
      have hB2 : RegsBound R B r2 := regsBound_set hB1 10 _ ((Nat.div_le_self code_v p).trans hcode_le)
      -- s3: reg 13 := (code % p) * xpow
      let r3 := r2.set 13 ((code_v % p) * xpow_v)
      have hs3 : evalRAMB R B (progMul 13 13 12) ((f_c - 10) + 7) i r2 m = some ((f_c - 10) + 6, r3, m) := by
        rw [evalRAMB_mul (by omega) (by omega) (by omega) hB2]
        dsimp only [r2, r3, r1, xpow_v]
        rw [getD_set_ne_of_ne _ 10 13 _ (by decide), getD_set_eq_of_lt r_c 13 _ (by omega),
          getD_set_ne_of_ne _ 10 12 _ (by decide), getD_set_ne_of_ne r_c 13 12 _ (by decide)]
      have hB3 : RegsBound R B r3 := regsBound_set hB2 13 _ (by omega)
      -- s4: reg 11 := acc + (code % p) * xpow
      let r4 := r3.set 11 (acc_v + (code_v % p) * xpow_v)
      have hs4 : evalRAMB R B (progAdd 11 11 13) ((f_c - 10) + 6) i r3 m = some ((f_c - 10) + 5, r4, m) := by
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB3]
        have hlen2 : r2.length = R + 1 := by simp [r2, r1, hlen_c]
        dsimp only [r3, r4, r2, r1, acc_v]
        rw [getD_set_eq_of_lt r2 13 _ (by omega), getD_set_ne_of_ne _ 13 11 _ (by decide),
          getD_set_ne_of_ne _ 10 11 _ (by decide), getD_set_ne_of_ne r_c 13 11 _ (by decide)]
      have hB4 : RegsBound R B r4 := regsBound_set hB3 11 _ hsum1_le
      -- s5: reg 11 := (acc + (code % p) * xpow) % p
      let acc' := (acc_v + (code_v % p) * xpow_v) % p
      let r5 := r4.set 11 acc'
      have hs5 : evalRAMB R B (progMod 11 11 1) ((f_c - 10) + 5) i r4 m = some ((f_c - 10) + 4, r5, m) := by
        rw [evalRAMB_mod (by omega) (by omega) (by omega) hB4]
        have hlen3 : r3.length = R + 1 := by simp [r3, r2, r1, hlen_c]
        dsimp only [r4, r5, r3, r2, r1, acc']
        rw [getD_set_eq_of_lt r3 11 _ (by omega), getD_set_ne_of_ne _ 11 1 _ (by decide),
          getD_set_ne_of_ne _ 13 1 _ (by decide), getD_set_ne_of_ne _ 10 1 _ (by decide),
          getD_set_ne_of_ne r_c 13 1 _ (by decide), hr1_c]
      have hB5 : RegsBound R B r5 := regsBound_set hB4 11 _ (by have := Nat.mod_lt (acc_v + (code_v % p) * xpow_v) hp; omega)
      -- s6: reg 12 := xpow * x
      let r6 := r5.set 12 (xpow_v * x)
      have hs6 : evalRAMB R B (progMul 12 12 7) ((f_c - 10) + 4) i r5 m = some ((f_c - 10) + 3, r6, m) := by
        rw [evalRAMB_mul (by omega) (by omega) (by omega) hB5]
        dsimp only [r5, r6, r4, r3, r2, r1, xpow_v]
        rw [getD_set_ne_of_ne _ 11 12 _ (by decide), getD_set_ne_of_ne _ 11 12 _ (by decide),
          getD_set_ne_of_ne _ 13 12 _ (by decide), getD_set_ne_of_ne _ 10 12 _ (by decide),
          getD_set_ne_of_ne _ 13 12 _ (by decide), getD_set_ne_of_ne _ 11 7 _ (by decide),
          getD_set_ne_of_ne _ 11 7 _ (by decide), getD_set_ne_of_ne _ 13 7 _ (by decide),
          getD_set_ne_of_ne _ 10 7 _ (by decide), getD_set_ne_of_ne _ 13 7 _ (by decide), hr7_c]
      have hB6 : RegsBound R B r6 := regsBound_set hB5 12 _ hprod2_le
      -- s7: reg 12 := (xpow * x) % p
      let xpow' := (xpow_v * x) % p
      let r7 := r6.set 12 xpow'
      have hs7 : evalRAMB R B (progMod 12 12 1) ((f_c - 10) + 3) i r6 m = some ((f_c - 10) + 2, r7, m) := by
        rw [evalRAMB_mod (by omega) (by omega) (by omega) hB6]
        have hlen5 : r5.length = R + 1 := by simp [r5, r4, r3, r2, r1, hlen_c]
        dsimp only [r6, r7, r5, r4, r3, r2, r1, xpow']
        rw [getD_set_eq_of_lt r5 12 _ (by omega), getD_set_ne_of_ne _ 12 1 _ (by decide),
          getD_set_ne_of_ne _ 11 1 _ (by decide), getD_set_ne_of_ne _ 11 1 _ (by decide),
          getD_set_ne_of_ne _ 13 1 _ (by decide), getD_set_ne_of_ne _ 10 1 _ (by decide),
          getD_set_ne_of_ne _ 13 1 _ (by decide), hr1_c]
      have hB7 : RegsBound R B r7 := regsBound_set hB6 12 _ (by have := Nat.mod_lt (xpow_v * x) hp; omega)
      -- s8: reg 16 := n
      let r8 := r7.set 16 n
      have hs8 : evalRAMB R B (progSub 16 16 3) ((f_c - 10) + 2) i r7 m = some ((f_c - 10) + 1, r8, m) := by
        rw [evalRAMB_sub (by omega) (by omega) (by omega) hB7]
        dsimp only [r7, r8, r6, r5, r4, r3, r2, r1]
        rw [getD_set_ne_of_ne _ 12 16 _ (by decide), getD_set_ne_of_ne _ 12 16 _ (by decide),
          getD_set_ne_of_ne _ 11 16 _ (by decide), getD_set_ne_of_ne _ 11 16 _ (by decide),
          getD_set_ne_of_ne _ 13 16 _ (by decide), getD_set_ne_of_ne _ 10 16 _ (by decide),
          getD_set_ne_of_ne _ 13 16 _ (by decide), getD_set_ne_of_ne _ 12 3 _ (by decide),
          getD_set_ne_of_ne _ 12 3 _ (by decide), getD_set_ne_of_ne _ 11 3 _ (by decide),
          getD_set_ne_of_ne _ 11 3 _ (by decide), getD_set_ne_of_ne _ 13 3 _ (by decide),
          getD_set_ne_of_ne _ 10 3 _ (by decide), getD_set_ne_of_ne _ 13 3 _ (by decide),
          hr16_c, hr3_c]; rfl
      have hB8 : RegsBound R B r8 := regsBound_set hB7 16 _ (by
        have := hB_c ⟨16, by omega⟩; rw [hr16_c] at this; omega)
      refine ⟨f_c - 10, r8, m, ?_, ?_⟩
      · rw [hf10]
        unfold progEvalCodeStep
        exact evalRAMB_seq (evalRAMB_seq hs1 (evalRAMB_seq hs2 (evalRAMB_seq hs3
          (evalRAMB_seq hs4 (evalRAMB_seq hs5 (evalRAMB_seq hs6 hs7)))))) hs8
      · have hlen7 : r7.length = R + 1 := by simp [r7, r6, r5, r4, r3, r2, r1, hlen_c]
        have hlen6 : r6.length = R + 1 := by simp [r6, r5, r4, r3, r2, r1, hlen_c]
        have hlen4 : r4.length = R + 1 := by simp [r4, r3, r2, r1, hlen_c]
        have hlen1 : r1.length = R + 1 := by simp [r1, hlen_c]
        have hpres8 : ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → r8.getD j 0 = r_c.getD j 0 := by
          intro j hj10 hj11 hj12 hj13 hj16
          dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
          rw [getD_set_ne_of_ne _ 16 j _ hj16.symm, getD_set_ne_of_ne _ 12 j _ hj12.symm,
            getD_set_ne_of_ne _ 12 j _ hj12.symm, getD_set_ne_of_ne _ 11 j _ hj11.symm,
            getD_set_ne_of_ne _ 11 j _ hj11.symm, getD_set_ne_of_ne _ 13 j _ hj13.symm,
            getD_set_ne_of_ne _ 10 j _ hj10.symm, getD_set_ne_of_ne _ 13 j _ hj13.symm]
        have hr8_10 : r8.getD 10 0 = code_v / p := by
          dsimp only [r8, r7, r6, r5, r4, r3, r2]
          rw [getD_set_ne_of_ne _ 16 10 _ (by decide), getD_set_ne_of_ne _ 12 10 _ (by decide),
            getD_set_ne_of_ne _ 12 10 _ (by decide), getD_set_ne_of_ne _ 11 10 _ (by decide),
            getD_set_ne_of_ne _ 11 10 _ (by decide), getD_set_ne_of_ne _ 13 10 _ (by decide),
            getD_set_eq_of_lt r1 10 _ (by omega)]
        have hr8_11 : r8.getD 11 0 = acc' := by
          dsimp only [r8, r7, r6, r5]
          rw [getD_set_ne_of_ne _ 16 11 _ (by decide), getD_set_ne_of_ne _ 12 11 _ (by decide),
            getD_set_ne_of_ne _ 12 11 _ (by decide), getD_set_eq_of_lt r4 11 _ (by omega)]
        have hr8_12 : r8.getD 12 0 = xpow' := by
          dsimp only [r8, r7]
          rw [getD_set_ne_of_ne _ 16 12 _ (by decide), getD_set_eq_of_lt r6 12 _ (by omega)]
        refine ⟨rfl, by omega, by omega, by simp [r8, hlen7], hB8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpres8 1 (by decide) (by decide) (by decide) (by decide) (by decide), hr1_c]
        · rw [hpres8 3 (by decide) (by decide) (by decide) (by decide) (by decide), hr3_c]
        · rw [hpres8 7 (by decide) (by decide) (by decide) (by decide) (by decide), hr7_c]
        · exact getD_set_eq_of_lt r7 16 _ (by omega)
        · rw [hr8_11]; exact Nat.mod_lt _ hp
        · rw [hr8_12]; exact Nat.mod_lt _ hp
        · rw [hr8_10, hr8_11, hr8_12]; exact hrec_c
        · intro j hj10 hj11 hj12 hj13 hj16
          rw [hpres8 j hj10 hj11 hj12 hj13 hj16, hpres_c j hj10 hj11 hj12 hj13 hj16])
    k f rs m hInv0
  obtain ⟨k', r', m', hwl, ⟨hm', hf_end, _, hlen', hB', _, _, _, _, _, _, hrec_end, hpres_end⟩⟩ := hloop
  cases hm'
  have hk'_eq : k' = f - (10 * k + 1) := by omega
  subst hk'_eq
  exact ⟨r', hwl, hlen', hB', hrec_end, hpres_end⟩

private lemma evalCodeRec_lt_p (p x : ℕ) (hp : 0 < p) :
    ∀ k code acc xpow, acc < p → evalCodeRec p x k code acc xpow < p
  | 0, _, _, _, hacc => hacc
  | k + 1, code, acc, xpow, _ =>
    evalCodeRec_lt_p p x hp k (code / p) ((acc + (code % p) * xpow) % p) ((xpow * x) % p)
      (Nat.mod_lt _ hp)

/-- `evalRAMB` specification for `progClauseBitVar` (arbitrary `17 ≤ R`, bound `B`). -/
lemma progClauseBitVar_evalRAMB_spec (R B d p w : ℕ) (hR : 17 ≤ R) (hp : 0 < p) (hw_le_p : w ≤ p)
    (i m : List Bool) (hB_p2 : p + p * p ≤ B) (hB_wp : w * p + p ≤ B)
    (f : ℕ) (rs : List ℕ) (hlen : rs.length = R + 1) (hB_init : RegsBound R B rs)
    (hr1 : rs.getD 1 0 = p) (hr3 : rs.getD 3 0 = 1) (hr14 : rs.getD 14 0 = 0)
    (hr15 : rs.getD 15 0 = d) (hx_lt : rs.getD 7 0 < w)
    (hf : 10 * d + 8 ≤ f) :
    ∃ rs' : List ℕ,
      evalRAMB R B progClauseBitVar f i rs m = some (f - (10 * d + 8), rs', m) ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD 9 0 =
        (if m.getD (rs.getD 7 0 * p + evalCodeRec p (rs.getD 7 0) d (rs.getD 4 0)
            (rs.getD 5 0 % p) (rs.getD 7 0 % p)) false = true then 1 else 0) ∧
      (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → rs'.getD j 0 = rs.getD j 0) := by
  let code := rs.getD 4 0
  let b := rs.getD 5 0
  let x := rs.getD 7 0
  have hx_lt_p : x < p := lt_of_lt_of_le hx_lt hw_le_p
  have hf_eq : f = (f - (10 * d + 8)) + (10 * d + 8) := by omega
  let f' := f - (10 * d + 8)
  -- s1: reg 10 := code + 0
  let r1 := rs.set 10 code
  have hs1 : evalRAMB R B (progAdd 10 4 14) (f' + (10 * d + 8)) i rs m =
      some (f' + (10 * d + 7), r1, m) := by
    rw [show f' + (10 * d + 8) = (f' + (10 * d + 7)) + 1 by omega,
      evalRAMB_add (by omega) (by omega) (by omega) hB_init, hr14]
    rfl
  have hB1 : RegsBound R B r1 := regsBound_set hB_init 10 _ (hB_init ⟨4, by omega⟩)
  -- s2: reg 11 := b % p
  let r2 := r1.set 11 (b % p)
  have hs2 : evalRAMB R B (progMod 11 5 1) (f' + (10 * d + 7)) i r1 m =
      some (f' + (10 * d + 6), r2, m) := by
    rw [show f' + (10 * d + 7) = (f' + (10 * d + 6)) + 1 by omega,
      evalRAMB_mod (by omega) (by omega) (by omega) hB1]
    dsimp only [r1, r2, b]
    rw [getD_set_ne_of_ne _ 10 5 _ (by decide), getD_set_ne_of_ne _ 10 1 _ (by decide), hr1]
  have hB2 : RegsBound R B r2 := regsBound_set hB1 11 _ (by have := Nat.mod_lt b hp; omega)
  -- s3: reg 12 := x % p
  let r3 := r2.set 12 (x % p)
  have hs3 : evalRAMB R B (progMod 12 7 1) (f' + (10 * d + 6)) i r2 m =
      some (f' + (10 * d + 5), r3, m) := by
    rw [show f' + (10 * d + 6) = (f' + (10 * d + 5)) + 1 by omega,
      evalRAMB_mod (by omega) (by omega) (by omega) hB2]
    dsimp only [r2, r3, r1, x]
    rw [getD_set_ne_of_ne _ 11 7 _ (by decide), getD_set_ne_of_ne _ 10 7 _ (by decide),
      getD_set_ne_of_ne _ 11 1 _ (by decide), getD_set_ne_of_ne _ 10 1 _ (by decide), hr1]
  have hB3 : RegsBound R B r3 := regsBound_set hB2 12 _ (by have := Nat.mod_lt x hp; omega)
  -- s4: reg 16 := d + 0
  let r4 := r3.set 16 d
  have hs4 : evalRAMB R B (progAdd 16 15 14) (f' + (10 * d + 5)) i r3 m =
      some (f' + (10 * d + 4), r4, m) := by
    rw [show f' + (10 * d + 5) = (f' + (10 * d + 4)) + 1 by omega,
      evalRAMB_add (by omega) (by omega) (by omega) hB3]
    dsimp only [r3, r4, r2, r1]
    rw [getD_set_ne_of_ne _ 12 15 _ (by decide), getD_set_ne_of_ne _ 11 15 _ (by decide),
      getD_set_ne_of_ne _ 10 15 _ (by decide), getD_set_ne_of_ne _ 12 14 _ (by decide),
      getD_set_ne_of_ne _ 11 14 _ (by decide), getD_set_ne_of_ne _ 10 14 _ (by decide),
      hr14, hr15]
    rfl
  have hB4 : RegsBound R B r4 := regsBound_set hB3 16 _ (by have := hB_init ⟨15, by omega⟩; rw [hr15] at this; exact this)
  have hlen4 : r4.length = R + 1 := by simp [r4, r3, r2, r1, hlen]
  -- s5: progEvalCodeVar
  have hr4_1 : r4.getD 1 0 = p := by
    dsimp only [r4, r3, r2, r1]
    rw [getD_set_ne_of_ne _ 16 1 _ (by decide), getD_set_ne_of_ne _ 12 1 _ (by decide),
      getD_set_ne_of_ne _ 11 1 _ (by decide), getD_set_ne_of_ne _ 10 1 _ (by decide), hr1]
  have hr4_3 : r4.getD 3 0 = 1 := by
    dsimp only [r4, r3, r2, r1]
    rw [getD_set_ne_of_ne _ 16 3 _ (by decide), getD_set_ne_of_ne _ 12 3 _ (by decide),
      getD_set_ne_of_ne _ 11 3 _ (by decide), getD_set_ne_of_ne _ 10 3 _ (by decide), hr3]
  have hr4_7 : r4.getD 7 0 = x := by
    dsimp only [r4, r3, r2, r1]
    rw [getD_set_ne_of_ne _ 16 7 _ (by decide), getD_set_ne_of_ne _ 12 7 _ (by decide),
      getD_set_ne_of_ne _ 11 7 _ (by decide), getD_set_ne_of_ne _ 10 7 _ (by decide)]
  have hr4_10 : r4.getD 10 0 = code := by
    dsimp only [r4, r3, r2, r1]
    rw [getD_set_ne_of_ne _ 16 10 _ (by decide), getD_set_ne_of_ne _ 12 10 _ (by decide),
      getD_set_ne_of_ne _ 11 10 _ (by decide), getD_set_eq_of_lt rs 10 _ (by omega)]
  have hr4_11 : r4.getD 11 0 = b % p := by
    have hlen1 : r1.length = R + 1 := by simp [r1, hlen]
    dsimp only [r4, r3, r2]
    rw [getD_set_ne_of_ne _ 16 11 _ (by decide), getD_set_ne_of_ne _ 12 11 _ (by decide),
      getD_set_eq_of_lt r1 11 _ (by omega)]
  have hr4_12 : r4.getD 12 0 = x % p := by
    have hlen2 : r2.length = R + 1 := by simp [r2, r1, hlen]
    dsimp only [r4, r3]
    rw [getD_set_ne_of_ne _ 16 12 _ (by decide), getD_set_eq_of_lt r2 12 _ (by omega)]
  have hr4_16 : r4.getD 16 0 = d := by
    have hlen3 : r3.length = R + 1 := by simp [r3, r2, r1, hlen]
    exact getD_set_eq_of_lt r3 16 _ (by omega)
  obtain ⟨r5, hs5, hlen5, hB5, hr5_11, hr5_pres⟩ :=
    progEvalCodeVar_evalRAMB_spec R B p hR hp i m hB_p2 d (f' + (10 * d + 4)) r4
      hlen4 hB4 hr4_1 hr4_3 hr4_16
      (by rw [hr4_11]; exact Nat.mod_lt _ hp)
      (by rw [hr4_12]; exact Nat.mod_lt _ hp)
      (by rw [hr4_7]; exact hx_lt_p) (by omega)
  rw [hr4_7, hr4_10, hr4_11, hr4_12] at hr5_11
  have hsub5 : f' + (10 * d + 4) - (10 * d + 1) = f' + 3 := by omega
  rw [hsub5] at hs5
  let val := evalCodeRec p x d code (b % p) (x % p)
  have hval_lt : val < p := evalCodeRec_lt_p p x hp d code (b % p) (x % p) (Nat.mod_lt _ hp)
  have hxp_le : x * p ≤ w * p := Nat.mul_le_mul_right p hx_lt.le
  -- s6: reg 13 := x * p
  let r6 := r5.set 13 (x * p)
  have hs6 : evalRAMB R B (progMul 13 7 1) (f' + 3) i r5 m = some (f' + 2, r6, m) := by
    rw [show f' + 3 = (f' + 2) + 1 by omega,
      evalRAMB_mul (by omega) (by omega) (by omega) hB5,
      hr5_pres 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pres 1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4_7, hr4_1]
  have hB6 : RegsBound R B r6 := regsBound_set hB5 13 _ (by omega)
  -- s7: reg 13 := x * p + val
  let r7 := r6.set 13 (x * p + val)
  have hs7 : evalRAMB R B (progAdd 13 13 11) (f' + 2) i r6 m = some (f' + 1, r7, m) := by
    rw [show f' + 2 = (f' + 1) + 1 by omega,
      evalRAMB_add (by omega) (by omega) (by omega) hB6]
    dsimp only [r6, r7, val]
    rw [getD_set_eq_of_lt r5 13 _ (by omega), getD_set_ne_of_ne r5 13 11 _ (by decide), hr5_11]
  have hB7 : RegsBound R B r7 := regsBound_set hB6 13 _ (by omega)
  -- s8: reg 9 := m[x * p + val]
  let r8 := r7.set 9 (if m.getD (x * p + val) false = true then 1 else 0)
  have hs8 : evalRAMB R B (progReadMem 9 13) (f' + 1) i r7 m = some (f', r8, m) := by
    rw [evalRAMB_readMem (by omega) (by omega) hB7]
    have hlen6 : r6.length = R + 1 := by simp [r6, hlen5]
    dsimp only [r7, r8]
    rw [getD_set_eq_of_lt r6 13 _ (by omega)]
  have hB8 : RegsBound R B r8 := regsBound_set hB7 9 _ (by split_ifs <;> omega)
  refine ⟨r8, ?_, by simp [r8, r7, r6, hlen5], hB8, ?_, ?_⟩
  · conv_lhs => rw [hf_eq]
    unfold progClauseBitVar
    exact evalRAMB_seq hs1 (evalRAMB_seq hs2 (evalRAMB_seq hs3 (evalRAMB_seq hs4
      (evalRAMB_seq hs5 (evalRAMB_seq hs6 (evalRAMB_seq hs7 hs8))))))
  · have hlen7 : r7.length = R + 1 := by simp [r7, r6, hlen5]
    exact getD_set_eq_of_lt r7 9 _ (by omega)
  · intro j hj9 hj10 hj11 hj12 hj13 hj16
    rw [getD_set_ne_of_ne _ 9 j _ hj9.symm, getD_set_ne_of_ne _ 13 j _ hj13.symm,
      getD_set_ne_of_ne _ 13 j _ hj13.symm, hr5_pres j hj10 hj11 hj12 hj13 hj16,
      getD_set_ne_of_ne _ 16 j _ hj16.symm, getD_set_ne_of_ne _ 12 j _ hj12.symm,
      getD_set_ne_of_ne _ 11 j _ hj11.symm, getD_set_ne_of_ne _ 10 j _ hj10.symm]

/-- **Bridged `evalRAMB` Theorem for `AG_VarDegRAM.progDepth3Var` (any `17 ≤ R`, any bound `B`)**:
Runs `progDepth3Var` inside any register pool `R ≥ 17`, preserving memory `m` and all registers `≥ 18`! -/
theorem progDepth3Var_evalRAMB_spec (R B d f p w : ℕ) (hR : 17 ≤ R)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hp : 0 < p) (hw_le_p : w ≤ p) (hlen : rs.length = R + 1)
    (hB_init : RegsBound R B rs)
    (hr1 : rs.getD 1 0 = p) (hr2 : rs.getD 2 0 = w)
    (hr3 : rs.getD 3 0 = 1) (hr4 : rs.getD 4 0 = p ^ d)
    (hr14 : rs.getD 14 0 = 0) (hr15 : rs.getD 15 0 = d)
    (hB_2 : 2 ≤ B) (hB_p2 : p + p * p ≤ B) (hB_wp : w * p + p ≤ B)
    (hf : (((((10 * d + 8) + 4) * w + 3) + 6) * p + 4 + 4) * p ^ d + 2 ≤ f) :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAMB R B progDepth3Var f i rs m = some (rem, rs', m) ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      rs'.getD 0 0 =
        (if ∀ code < p ^ d, ∃ b < p, ∀ x < w,
          m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true
         then 1 else 0) ∧
      (∀ j, j ≥ 18 → rs'.getD j 0 = rs.getD j 0) := by
  let Bx : ℕ := 10 * d + 8
  let Bb : ℕ := (Bx + 4) * w + 3
  let Bc : ℕ := (Bb + 6) * p + 4
  let KeepOuter : ℕ → Prop := fun j => j = 1 ∨ j = 2 ∨ j = 14 ∨ j = 15 ∨ 18 ≤ j
  have houter := evalRAMB_forAll R B 4 0 6 3
    (.seq (progAdd 5 1 14)
      (progExists 5 6 8 3
        (.seq (progAdd 7 2 14)
          (progForAll 7 8 9 3 progClauseBitVar))))
    (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun code => ∃ b < p, ∀ x < w,
      m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
    KeepOuter (by decide) (by decide) (by decide)
    Bc i m (p ^ d) f rs (by omega) hlen hB_init hr4 hr3 ?_ hf
  · obtain ⟨rem, rs', hev, _, hlen', hB', hr0', _, _, hpres'⟩ := houter
    exact ⟨rem, rs', hev, hlen', hB', hr0', fun j hj => hpres' j (Or.inr (Or.inr (Or.inr (Or.inr hj))))⟩
  · -- Middle body: given reg 4 = code, compute `∃ b < p, ∀ x < w, ...` into reg 6
    intro code f_c rs_c _ hfc hlen_c hB_c hr4_c hr3_c hkeep_c
    have hr1_c : rs_c.getD 1 0 = p := (hkeep_c 1 (Or.inl rfl)).trans hr1
    have hr2_c : rs_c.getD 2 0 = w := (hkeep_c 2 (Or.inr (Or.inl rfl))).trans hr2
    have hr14_c : rs_c.getD 14 0 = 0 := (hkeep_c 14 (Or.inr (Or.inr (Or.inl rfl)))).trans hr14
    have hr15_c : rs_c.getD 15 0 = d := (hkeep_c 15 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hr15
    -- Step 1: reg 5 := p + 0
    let rs1 := rs_c.set 5 p
    have hs1 : evalRAMB R B (progAdd 5 1 14) f_c i rs_c m = some (f_c - 1, rs1, m) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f_c by omega)]
      rw [evalRAMB_add (by omega) (by omega) (by omega) hB_c, hr1_c, hr14_c, Nat.add_zero]
    have hlen1 : rs1.length = R + 1 := by simp [rs1, hlen_c]
    have hB1 : RegsBound R B rs1 := regsBound_set hB_c 5 p (by
      have := hB_c ⟨1, by omega⟩; rw [hr1_c] at this; exact this)
    -- Step 2: progExists on reg 5
    let KeepMid : ℕ → Prop := fun j => j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 14 ∨ j = 15 ∨ 18 ≤ j
    have hmid := evalRAMB_exists R B 5 6 8 3
      (.seq (progAdd 7 2 14) (progForAll 7 8 9 3 progClauseBitVar))
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun b => ∀ x < w, m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
      KeepMid (by decide) (by decide) (by decide)
      Bb i m p (f_c - 1) rs1 hB_2 hlen1 hB1
      (getD_set_eq_of_lt _ _ _ (by omega))
      (by rw [getD_set_ne_of_ne _ 5 3 _ (by decide), hr3_c]) ?_ (by omega)
    · obtain ⟨rem_m, rs_m, hm_ev, hrem_m, hlen_m, hB_m, hr6_m, _, hr3_m, hpres_m⟩ := hmid
      refine ⟨rem_m, rs_m, evalRAMB_seq hs1 hm_ev, by omega, hlen_m, hB_m, hr6_m, ?_, ?_, hr3_m, ?_⟩
      · rw [hpres_m 4 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 4 _ (by decide), hr4_c]
      · rw [hpres_m 0 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 0 _ (by decide)]
      · intro j hjK
        have hjM : KeepMid j := by
          rcases hjK with rfl | rfl | rfl | rfl | hj18
          · simp [KeepMid]
          · simp [KeepMid]
          · simp [KeepMid]
          · simp [KeepMid]
          · simp [KeepMid, hj18]
        have hj5 : 5 ≠ j := by rcases hjK with rfl | rfl | rfl | rfl | hj18 <;> omega
        rw [hpres_m j hjM, getD_set_ne_of_ne _ 5 j _ hj5]
    · -- Inner body: given reg 5 = b, compute `∀ x < w, ...` into reg 8
      intro b f_b rs_b _ hfb hlen_b hB_b hr5_b hr3_b hkeep_b
      have hr1_b : rs_b.getD 1 0 = p := by
        rw [hkeep_b 1 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 1 _ (by decide), hr1_c]
      have hr2_b : rs_b.getD 2 0 = w := by
        rw [hkeep_b 2 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 2 _ (by decide), hr2_c]
      have hr4_b : rs_b.getD 4 0 = code := by
        rw [hkeep_b 4 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 4 _ (by decide), hr4_c]
      have hr14_b : rs_b.getD 14 0 = 0 := by
        rw [hkeep_b 14 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 14 _ (by decide), hr14_c]
      have hr15_b : rs_b.getD 15 0 = d := by
        rw [hkeep_b 15 (by simp [KeepMid]), getD_set_ne_of_ne _ 5 15 _ (by decide), hr15_c]
      -- Step 1: reg 7 := w + 0
      let rs2 := rs_b.set 7 w
      have hs2 : evalRAMB R B (progAdd 7 2 14) f_b i rs_b m = some (f_b - 1, rs2, m) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f_b by omega)]
        rw [evalRAMB_add (by omega) (by omega) (by omega) hB_b, hr2_b, hr14_b, Nat.add_zero]
      have hlen2 : rs2.length = R + 1 := by simp [rs2, hlen_b]
      have hB2 : RegsBound R B rs2 := regsBound_set hB_b 7 w (by
        have := hB_b ⟨2, by omega⟩; rw [hr2_b] at this; exact this)
      let KeepIn : ℕ → Prop := fun j =>
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 14 ∨ j = 15 ∨ 18 ≤ j
      have hinner := evalRAMB_forAll R B 7 8 9 3 progClauseBitVar
        (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun x => m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
        KeepIn (by decide) (by decide) (by decide)
        Bx i m w (f_b - 1) rs2 (by omega) hlen2 hB2
        (getD_set_eq_of_lt _ _ _ (by omega))
        (by rw [getD_set_ne_of_ne _ 7 3 _ (by decide), hr3_b]) ?_ (by omega)
      · obtain ⟨rem_i, rs_i, hi_ev, hrem_i, hlen_i, hB_i, hr8_i, _, hr3_i, hpres_i⟩ := hinner
        refine ⟨rem_i, rs_i, evalRAMB_seq hs2 hi_ev, by omega, hlen_i, hB_i, hr8_i, ?_, ?_, hr3_i, ?_⟩
        · rw [hpres_i 5 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 5 _ (by decide), hr5_b]
        · rw [hpres_i 6 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 6 _ (by decide)]
        · intro j hjM
          have hjI : KeepIn j := by
            rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | hj18
            · simp [KeepIn]
            · simp [KeepIn]
            · simp [KeepIn]
            · simp [KeepIn]
            · simp [KeepIn]
            · simp [KeepIn]
            · simp [KeepIn, hj18]
          have hj7 : 7 ≠ j := by
            rcases hjM with rfl | rfl | rfl | rfl | rfl | rfl | hj18 <;> omega
          rw [hpres_i j hjI, getD_set_ne_of_ne _ 7 j _ hj7]
      · -- Clause-bit body
        intro x f_x rs_x hx_lt hfx hlen_x hB_x hr7_x hr3_x hkeep_x
        have hr1_x : rs_x.getD 1 0 = p := by
          rw [hkeep_x 1 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 1 _ (by decide), hr1_b]
        have hr4_x : rs_x.getD 4 0 = code := by
          rw [hkeep_x 4 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 4 _ (by decide), hr4_b]
        have hr5_x : rs_x.getD 5 0 = b := by
          rw [hkeep_x 5 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 5 _ (by decide), hr5_b]
        have hr14_x : rs_x.getD 14 0 = 0 := by
          rw [hkeep_x 14 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 14 _ (by decide), hr14_b]
        have hr15_x : rs_x.getD 15 0 = d := by
          rw [hkeep_x 15 (by simp [KeepIn]), getD_set_ne_of_ne _ 7 15 _ (by decide), hr15_b]
        obtain ⟨rs_x', hx_ev, hlen_x', hB_x', hr9_x', hpres_x'⟩ :=
          progClauseBitVar_evalRAMB_spec R B d p w hR hp hw_le_p i m hB_p2 hB_wp f_x rs_x
            hlen_x hB_x hr1_x hr3_x hr14_x hr15_x (by omega) hfx
        rw [hr7_x, hr4_x, hr5_x] at hr9_x'
        refine ⟨f_x - (10 * d + 8), rs_x', hx_ev, le_rfl, hlen_x', hB_x', hr9_x', ?_, ?_, ?_, ?_⟩
        · rw [hpres_x' 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr7_x]
        · exact hpres_x' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hpres_x' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr3_x]
        · intro j hjI
          have hne : j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 16 := by
            rcases hjI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj18 <;> omega
          exact hpres_x' j hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2

end ProgDepth3VarBridge

end Erdos78CZ16

end

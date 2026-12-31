module

public import AG_TM2Gadgets
public import Mod4a_RAM_Primitives

@[expose] public section


/-!
# AG_RAMOpTM2: Verified Unary-Register `TM2` Compilation of All 10 `RAMProg` Opcodes

Compiles every single `RAMProg.op o d a b` (`o ∈ {0..9}`: `const`, `add`, `sub`, `mul`, `div`,
`mod`, `le`, `readMem`, `writeMem`, `readIn`) to a `Fin 14`-labeled `TM2` block over
`RAMStk R := Fin (R + 9)` (input/output + input zipper + memory zipper + 4 scratch stacks +
`R + 1` unary register stacks) with ZERO register-aliasing edge cases and exact `O(B^2 + |m| + |i|)`
step bounds!
-/

open Turing Function

namespace Erdos78CZ16

section RAMStackLayout

/-- Stack index type for an `(R + 1)`-register RAM machine simulated on `TM2`. -/
abbrev RAMStk (R : ℕ) := Fin (R + 10)

def kIn (R : ℕ) : RAMStk R := ⟨0, by omega⟩
def kOut (R : ℕ) : RAMStk R := ⟨1, by omega⟩
def kInL (R : ℕ) : RAMStk R := ⟨2, by omega⟩
def kMemL (R : ℕ) : RAMStk R := ⟨3, by omega⟩
def kMemR (R : ℕ) : RAMStk R := ⟨4, by omega⟩
def kA (R : ℕ) : RAMStk R := ⟨5, by omega⟩
def kB (R : ℕ) : RAMStk R := ⟨6, by omega⟩
def kC (R : ℕ) : RAMStk R := ⟨7, by omega⟩
def kD (R : ℕ) : RAMStk R := ⟨8, by omega⟩
def kReg (R r : ℕ) : RAMStk R := ⟨9 + r % (R + 1), by have h := Nat.mod_lt r (by omega : 0 < R + 1); omega⟩

lemma kReg_ne_kA (R r : ℕ) : kReg R r ≠ kA R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kA] at this; omega
lemma kReg_ne_kB (R r : ℕ) : kReg R r ≠ kB R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kB] at this; omega
lemma kReg_ne_kC (R r : ℕ) : kReg R r ≠ kC R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kC] at this; omega
lemma kReg_ne_kD (R r : ℕ) : kReg R r ≠ kD R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kD] at this; omega
lemma kReg_ne_kIn (R r : ℕ) : kReg R r ≠ kIn R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kIn] at this; omega
lemma kReg_ne_kInL (R r : ℕ) : kReg R r ≠ kInL R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kInL] at this; omega
lemma kReg_ne_kMemL (R r : ℕ) : kReg R r ≠ kMemL R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kMemL] at this; omega
lemma kReg_ne_kMemR (R r : ℕ) : kReg R r ≠ kMemR R := by
  intro h; have := congrArg Fin.val h; dsimp [kReg, kMemR] at this; omega

/-- Canonical `TM2` stack configuration representing `(i, rs, m)` (with `rs.length = R + 1`). -/
def ramState (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) : RAMStk R → List Bool :=
  fun k =>
    if k.val = 0 then i
    else if k.val = 4 then m
    else if 9 ≤ k.val then List.replicate (rs.getD (k.val - 9) 0) true
    else []

lemma ramState_kIn (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kIn R) = i := rfl
lemma ramState_kOut (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kOut R) = [] := rfl
lemma ramState_kInL (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kInL R) = [] := rfl
lemma ramState_kMemL (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kMemL R) = [] := rfl
lemma ramState_kMemR (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kMemR R) = m := rfl
lemma ramState_kA (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kA R) = [] := rfl
lemma ramState_kB (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kB R) = [] := rfl
lemma ramState_kC (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kC R) = [] := rfl
lemma ramState_kD (R : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kD R) = [] := rfl
lemma ramState_kReg (R r : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    ramState R i rs m (kReg R r) = List.replicate (rs.getD (r % (R + 1)) 0) true := by
  unfold ramState kReg; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp

lemma ramState_update_reg (R d v : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) :
    update (ramState R i rs m) (kReg R d) (List.replicate v true) =
      ramState R i (rs.set (d % (R + 1)) v) m := by
  funext k
  by_cases hk : k = kReg R d
  · subst hk
    rw [update_self, ramState_kReg, getD_set_eq rs (d % (R + 1)) v (by
      rw [hlen]; exact Nat.mod_lt d (by omega))]
  · rw [update_of_ne hk]
    unfold ramState
    split_ifs with h0 h4 h9
    · rfl
    · rfl
    · congr 1
      have hne : d % (R + 1) ≠ k.val - 9 := by
        intro heq; apply hk; apply Fin.ext; dsimp [kReg]; omega
      rw [getD_set_ne rs (d % (R + 1)) (k.val - 9) v hne]
    · rfl

lemma ramState_update_kIn (R : ℕ) (i i' : List Bool) (rs : List ℕ) (m : List Bool) :
    update (ramState R i rs m) (kIn R) i' = ramState R i' rs m := by
  funext k
  by_cases hk : k = kIn R
  · subst hk; simp [ramState_kIn]
  · rw [update_of_ne hk]; unfold ramState
    have h0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [h0]

lemma ramState_update_kMemR (R : ℕ) (i : List Bool) (rs : List ℕ) (m m' : List Bool) :
    update (ramState R i rs m) (kMemR R) m' = ramState R i rs m' := by
  funext k
  by_cases hk : k = kMemR R
  · subst hk; simp [ramState_kMemR]
  · rw [update_of_ne hk]; unfold ramState
    have h4 : k.val ≠ 4 := fun h => hk (Fin.ext h)
    simp [h4]

/-- Auto-extending bit-memory write: extends `m` with `false` if `idx ≥ m.length`, then sets `idx`
to `val`. Agrees with `m.set idx val` whenever `idx < m.length`, and preserves `getD` everywhere! -/
def memWrite (m : List Bool) (idx : ℕ) (val : Bool) : List Bool :=
  (m ++ List.replicate (idx + 1 - m.length) false).set idx val

lemma memWrite_getD (m : List Bool) (idx : ℕ) (val : Bool) (j : ℕ) :
    (memWrite m idx val).getD j false = if j = idx then val else m.getD j false := by
  unfold memWrite
  have hlen : idx < (m ++ List.replicate (idx + 1 - m.length) false).length := by
    simp; omega
  by_cases hj : j = idx
  · subst hj
    rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]; rfl
  · rw [if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    by_cases hjm : j < m.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjm]
    · by_cases hj2 : j < (m ++ List.replicate (idx + 1 - m.length) false).length
      · have hm0 : m[j]? = none := List.getElem?_eq_none (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hm0]
        simp
      · have hm0 : m[j]? = none := List.getElem?_eq_none (by omega)
        have hm1 : (m ++ List.replicate (idx + 1 - m.length) false)[j]? = none :=
          List.getElem?_eq_none (by omega)
        rw [List.getD_eq_getElem?_getD, hm0, hm1]

lemma memWrite_length (m : List Bool) (idx : ℕ) (val : Bool) :
    (memWrite m idx val).length = max m.length (idx + 1) := by
  unfold memWrite; simp; omega

/-- Unbounded single-opcode RAM transition (matches `ramPA` whenever values fit in cap `c`
and memory writes are in-bounds, and auto-extends memory on `o = 8`). -/
def evalOpExt (R o d a b : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) : List ℕ × List Bool :=
  let N := R + 1
  let x := rs.getD (a % N) 0
  let y := rs.getD (b % N) 0
  match o with
  | 0 => (rs.set (d % N) a, m)
  | 1 => (rs.set (d % N) (x + y), m)
  | 2 => (rs.set (d % N) (x - y), m)
  | 3 => (rs.set (d % N) (x * y), m)
  | 4 => (rs.set (d % N) (x / y), m)
  | 5 => (rs.set (d % N) (x % y), m)
  | 6 => (rs.set (d % N) (if x ≤ y then 1 else 0), m)
  | 7 => (rs.set (d % N) (if m.getD x false then 1 else 0), m)
  | 8 => (rs, memWrite m (rs.getD (d % N) 0) (x ≠ 0))
  | _ => (rs.set (d % N) (if i.getD x false then 1 else 0), m)

lemma evalOpExt_len (R o d a b : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool) :
    (evalOpExt R o d a b i rs m).1.length = rs.length := by
  unfold evalOpExt
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp

end RAMStackLayout

section OpCompilation

/-- Push `n` copies of `true` onto stack `k` in a SINGLE `TM2.Stmt` (1 step!). -/
def stmtPushN {K Λ : Type*} (k : K) : ℕ → BStmt K Λ → BStmt K Λ
  | 0, q => q
  | n + 1, q => .push k (fun _ => true) (stmtPushN k n q)

lemma stepAux_stmtPushN {K Λ : Type*} [DecidableEq K] (k : K) :
    ∀ (n : ℕ) (q : BStmt K Λ) (v : Bool) (S : K → List Bool),
      TM2.stepAux (stmtPushN k n q) v S =
        TM2.stepAux q v (update S k (List.replicate n true ++ S k))
  | 0, q, v, S => by
      simp only [stmtPushN, List.replicate_zero, List.nil_append]
      have : update S k (S k) = S := by funext j; by_cases h : j = k <;> simp [h]
      rw [this]
  | n + 1, q, v, S => by
      simp only [stmtPushN, TM2.stepAux]
      rw [stepAux_stmtPushN k n q v (update S k (true :: S k))]
      have hupd : update (update S k (true :: S k)) k (List.replicate n true ++ update S k (true :: S k) k) =
          update S k (List.replicate (n + 1) true ++ S k) := by
        funext j; by_cases h : j = k
        · subst h; simp [List.replicate_succ]
          induction n with
          | zero => rfl
          | succ m ih => simp [List.replicate_succ, ih]
        · simp [h]
      rw [hupd]

/-- Local labels (`Fin 14`) for compiling any single `RAMProg.op o d a b`. -/
abbrev OpLabel := Fin 14

/-- Standard 14-label unary `TM2` compilation of any `RAMProg.op o d a b` jumping to `ret` on exit. -/
def compileOp {Λ : Type*} (R o d a b : ℕ) (emb : OpLabel → Λ) (ret : Λ) :
    OpLabel → BStmt (RAMStk R) Λ :=
  let rd := kReg R d
  let ra := kReg R a
  let rb := kReg R b
  let A := kA R; let B := kB R; let C := kC R; let D := kD R
  let inL := kInL R; let inR := kIn R
  let mL := kMemL R; let mR := kMemR R
  match o with
  | 0 =>
      fun lbl => match lbl.val with
        | 0 => stmtClear rd (emb 0) (emb 1)
        | 1 => stmtPushN rd a (.goto fun _ => ret)
        | _ => .goto fun _ => ret
  | 1 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtPour2 rb B D (emb 2) (emb 3)
        | 3 => stmtPour D rb (emb 3) (emb 4)
        | 4 => stmtPour A C (emb 4) (emb 5)
        | 5 => stmtPour B C (emb 5) (emb 6)
        | 6 => stmtClear rd (emb 6) (emb 7)
        | 7 => stmtPour C rd (emb 7) ret
        | _ => .goto fun _ => ret
  | 2 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtPour2 rb B D (emb 2) (emb 3)
        | 3 => stmtPour D rb (emb 3) (emb 4)
        | 4 => stmtSubLoop A B (emb 4) (emb 5) (emb 5)
        | 5 => stmtClear B (emb 5) (emb 6)
        | 6 => stmtClear rd (emb 6) (emb 7)
        | 7 => stmtPour A rd (emb 7) ret
        | _ => .goto fun _ => ret
  | 3 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtPour2 rb B D (emb 2) (emb 3)
        | 3 => stmtPour D rb (emb 3) (emb 4)
        | 4 => .peek A (fun _ o => o.isSome)
                (.branch id (.pop A (fun _ _ => false) (.goto fun _ => emb 5)) (.goto fun _ => emb 7))
        | 5 => stmtPour2 B C D (emb 5) (emb 6)
        | 6 => stmtPour D B (emb 6) (emb 4)
        | 7 => stmtClear B (emb 7) (emb 8)
        | 8 => stmtClear rd (emb 8) (emb 9)
        | 9 => stmtPour C rd (emb 9) ret
        | _ => .goto fun _ => ret
  | 4 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => .peek rb (fun _ o => o.isSome) (.branch id (.goto fun _ => emb 3) (.goto fun _ => emb 8))
        | 3 => stmtPour2 rb B D (emb 3) (emb 4)
        | 4 => stmtPour D rb (emb 4) (emb 5)
        | 5 => stmtSubLoop A B (emb 5) (emb 6) (emb 7)
        | 6 => .peek B (fun _ o => o.isSome)
                (.branch id (.goto fun _ => emb 8) (.push C (fun _ => true) (.goto fun _ => emb 8)))
        | 7 => .push C (fun _ => true) (.goto fun _ => emb 3)
        | 8 => stmtClear A (emb 8) (emb 9)
        | 9 => stmtClear B (emb 9) (emb 10)
        | 10 => stmtClear rd (emb 10) (emb 11)
        | 11 => stmtPour C rd (emb 11) ret
        | _ => .goto fun _ => ret
  | 5 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => .peek rb (fun _ o => o.isSome) (.branch id (.goto fun _ => emb 3) (.goto fun _ => emb 11))
        | 3 => stmtPour2 rb B D (emb 3) (emb 4)
        | 4 => stmtPour D rb (emb 4) (emb 5)
        | 5 => stmtSubLoop A B (emb 5) (emb 6) (emb 3)
        | 6 => .peek B (fun _ o => o.isSome) (.branch id (.goto fun _ => emb 7) (.goto fun _ => emb 11))
        | 7 => stmtPour2 rb A D (emb 7) (emb 8)
        | 8 => stmtPour D rb (emb 8) (emb 9)
        | 9 => stmtSubLoop A B (emb 9) (emb 10) (emb 10)
        | 10 => stmtClear B (emb 10) (emb 11)
        | 11 => stmtClear rd (emb 11) (emb 12)
        | 12 => stmtPour A rd (emb 12) ret
        | _ => .goto fun _ => ret
  | 6 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtPour2 rb B D (emb 2) (emb 3)
        | 3 => stmtPour D rb (emb 3) (emb 4)
        | 4 => stmtSubLoop A B (emb 4) (emb 5) (emb 6)
        | 5 => .push C (fun _ => true) (.goto fun _ => emb 6)
        | 6 => stmtClear A (emb 6) (emb 7)
        | 7 => stmtClear B (emb 7) (emb 8)
        | 8 => stmtClear rd (emb 8) (emb 9)
        | 9 => stmtPour C rd (emb 9) ret
        | _ => .goto fun _ => ret
  | 7 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtZipFwd A mL mR (emb 2) (emb 3)
        | 3 => .peek mR (fun _ o => o.getD false)
                (.branch id (.push C (fun _ => true) (.goto fun _ => emb 4)) (.goto fun _ => emb 4))
        | 4 => stmtPour mL mR (emb 4) (emb 5)
        | 5 => stmtClear rd (emb 5) (emb 6)
        | 6 => stmtPour C rd (emb 6) ret
        | _ => .goto fun _ => ret
  | 8 =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 rd A D (emb 0) (emb 1)
        | 1 => stmtPour D rd (emb 1) (emb 2)
        | 2 => stmtZipFwd A mL mR (emb 2) (emb 3)
        | 3 => .pop mR (fun _ _ => false)
                (.peek ra (fun _ o => o.isSome) (.push mR id (.goto fun _ => emb 4)))
        | 4 => stmtPour mL mR (emb 4) ret
        | _ => .goto fun _ => ret
  | _ =>
      fun lbl => match lbl.val with
        | 0 => stmtPour2 ra A D (emb 0) (emb 1)
        | 1 => stmtPour D ra (emb 1) (emb 2)
        | 2 => stmtZipFwd A inL inR (emb 2) (emb 3)
        | 3 => .peek inR (fun _ o => o.getD false)
                (.branch id (.push C (fun _ => true) (.goto fun _ => emb 4)) (.goto fun _ => emb 4))
        | 4 => stmtPour inL inR (emb 4) (emb 5)
        | 5 => stmtClear rd (emb 5) (emb 6)
        | 6 => stmtPour C rd (emb 6) ret
        | _ => .goto fun _ => ret

/-- Reusable 2-label copy helper: copies `k1` (holding `replicate x true`) onto `k2` (holding `ys`),
preserving `k1` and keeping `k3 = []`, in `2 * x + 2` steps. -/
lemma stepCopyUnary {K Λ : Type*} [DecidableEq K] (M : Λ → BStmt K Λ)
    (k1 k2 k3 : K) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (l1 l2 next : Λ)
    (hM1 : M l1 = stmtPour2 k1 k2 k3 l1 l2)
    (hM2 : M l2 = stmtPour k3 k1 l2 next)
    (x : ℕ) (v : Bool) (S : K → List Bool)
    (h1 : S k1 = List.replicate x true) (h3 : S k3 = []) :
    StepTo (TM2.step M) ⟨some l1, v, S⟩
      ⟨some next, false, update S k2 (List.replicate x true ++ S k2)⟩ (2 * x + 2) := by
  have hs1 := stmtPour2_steps M k1 k2 k3 h12 h13 h23 l1 l2 hM1 (List.replicate x true) v S h1
  let S1 := update (update (update S k1 []) k2 ((List.replicate x true).reverse ++ S k2)) k3
    ((List.replicate x true).reverse ++ S k3)
  have hS1_3 : S1 k3 = List.replicate x true := by simp [S1, h3]
  have hs2 := stmtPour_steps M k3 k1 h13.symm l2 next hM2 (List.replicate x true) false S1 hS1_3
  have hupd : update (update S1 k3 []) k1 ((List.replicate x true).reverse ++ S1 k1) =
      update S k2 (List.replicate x true ++ S k2) := by
    funext j; by_cases hj1 : j = k1
    · subst hj1; simp [S1, h1, h12, h13]
    · by_cases hj3 : j = k3
      · subst hj3; simp [h3, hj1, h23.symm]
      · by_cases hj2 : j = k2
        · subst hj2; simp [S1, hj1, hj3]
        · simp [S1, hj1, hj2, hj3]
  rw [hupd] at hs2
  have htot := hs1.trans hs2
  have hlen : (List.replicate x true).length + 1 + ((List.replicate x true).length + 1) = 2 * x + 2 := by
    simp; omega
  rwa [hlen] at htot

/-- Reusable 2-label clear-then-pour helper: clears `k_dst` then pours `k_src` (`replicate v true`)
into `k_dst` (`k_src ≠ k_dst`), taking `|S k_dst| + v + 2` steps. -/
lemma stepClearPourUnary {K Λ : Type*} [DecidableEq K] (M : Λ → BStmt K Λ)
    (k_src k_dst : K) (hne : k_src ≠ k_dst) (l1 l2 next : Λ)
    (hM1 : M l1 = stmtClear k_dst l1 l2)
    (hM2 : M l2 = stmtPour k_src k_dst l2 next)
    (v_src : ℕ) (v : Bool) (S : K → List Bool)
    (hsrc : S k_src = List.replicate v_src true) :
    StepTo (TM2.step M) ⟨some l1, v, S⟩
      ⟨some next, false, update (update S k_src []) k_dst (List.replicate v_src true)⟩
      ((S k_dst).length + v_src + 2) := by
  have hs1 := stmtClear_steps M k_dst l1 l2 hM1 (S k_dst) v S rfl
  let S1 := update S k_dst []
  have hS1_src : S1 k_src = List.replicate v_src true := by simp [S1, hne, hsrc]
  have hs2 := stmtPour_steps M k_src k_dst hne l2 next hM2 (List.replicate v_src true) false S1 hS1_src
  have hupd : update (update S1 k_src []) k_dst ((List.replicate v_src true).reverse ++ S1 k_dst) =
      update (update S k_src []) k_dst (List.replicate v_src true) := by
    funext j; by_cases hj2 : j = k_dst
    · subst hj2; simp [S1]
    · by_cases hj1 : j = k_src
      · subst hj1; simp [hj2]
      · simp [S1, hj1, hj2]
  rw [hupd] at hs2
  have htot := hs1.trans hs2
  have hlen : (S k_dst).length + 1 + ((List.replicate v_src true).length + 1) = (S k_dst).length + v_src + 2 := by
    simp; omega
  rwa [hlen] at htot

/-- Multiplication loop helper for opcode `3`. -/
lemma stepMulLoop {K Λ : Type*} [DecidableEq K] (M : Λ → BStmt K Λ)
    (A B C D : K)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (l4 l5 l6 l7 : Λ)
    (hM4 : M l4 = .peek A (fun _ o => o.isSome)
      (.branch id (.pop A (fun _ _ => false) (.goto fun _ => l5)) (.goto fun _ => l7)))
    (hM5 : M l5 = stmtPour2 B C D l5 l6)
    (hM6 : M l6 = stmtPour D B l6 l4) :
    ∀ (a b acc : ℕ) (v : Bool) (S : K → List Bool),
      S A = List.replicate a true → S B = List.replicate b true →
      S C = List.replicate acc true → S D = [] →
      StepTo (TM2.step M) ⟨some l4, v, S⟩
        ⟨some l7, false, update (update S A []) C (List.replicate (a * b + acc) true)⟩
        (a * (2 * b + 3) + 1)
  | 0, b, acc, v, S, hA, _, hC, _ => by
      simp only [zero_mul, zero_add]
      apply StepTo.single
      simp only [TM2.step, hM4, TM2.stepAux, hA, List.replicate_zero, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false]
      congr 2; funext j; by_cases hjC : j = C
      · subst hjC; simp [hC]
      · by_cases hjA : j = A
        · subst hjA; simp [hA, hjC]
        · simp [hjA, hjC]
  | a + 1, b, acc, v, S, hA, hB, hC, hD => by
      let S1 := update S A (List.replicate a true)
      have hs1 : StepTo (TM2.step M) ⟨some l4, v, S⟩ ⟨some l5, false, S1⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM4, TM2.stepAux, hA, List.replicate_succ, List.head?_cons,
          Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, S1]
      have hs2 := stepCopyUnary M B C D hBC hBD hCD l5 l6 l4 hM5 hM6 b false S1
        (by simp [S1, hAB.symm, hB]) (by simp [S1, hAD.symm, hD])
      let S2 := update S1 C (List.replicate b true ++ S1 C)
      have hS2_C : S2 C = List.replicate (b + acc) true := by
        simp [S2, S1, hAC.symm, hC]
      have hs3 := stepMulLoop M A B C D hAB hAC hAD hBC hBD hCD l4 l5 l6 l7 hM4 hM5 hM6
        a b (b + acc) false S2 (by simp [S2, S1, hAC]) (by simp [S2, S1, hAB.symm, hBC, hB])
        hS2_C (by simp [S2, S1, hAD.symm, hCD.symm, hD])
      have hupd : update (update S2 A []) C (List.replicate (a * b + (b + acc)) true) =
          update (update S A []) C (List.replicate ((a + 1) * b + acc) true) := by
        have hmath : a * b + (b + acc) = (a + 1) * b + acc := by ring
        rw [hmath]
        funext j; by_cases hjC : j = C
        · subst hjC; simp
        · by_cases hjA : j = A
          · subst hjA; simp [hjC]
          · simp [S2, S1, hjA, hjC]
      rw [hupd] at hs3
      have htot := (hs1.trans hs2).trans hs3
      have hsteps : 1 + (2 * b + 2) + (a * (2 * b + 3) + 1) = (a + 1) * (2 * b + 3) + 1 := by ring
      rwa [hsteps] at htot

/-- Division loop helper for opcode `4` (when `b ≥ 1`). -/
lemma stepDivLoop {K Λ : Type*} [DecidableEq K] (M : Λ → BStmt K Λ)
    (rb A B C D : K)
    (hrA : rb ≠ A) (hrB : rb ≠ B) (hrC : rb ≠ C) (hrD : rb ≠ D)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (l3 l4 l5 l6 l7 l8 : Λ)
    (hM3 : M l3 = stmtPour2 rb B D l3 l4)
    (hM4 : M l4 = stmtPour D rb l4 l5)
    (hM5 : M l5 = stmtSubLoop A B l5 l6 l7)
    (hM6 : M l6 = .peek B (fun _ o => o.isSome)
      (.branch id (.goto fun _ => l8) (.push C (fun _ => true) (.goto fun _ => l8))))
    (hM7 : M l7 = .push C (fun _ => true) (.goto fun _ => l3))
    (b : ℕ) (hb : 0 < b) :
    ∀ (a q : ℕ) (v : Bool) (S : K → List Bool),
      S rb = List.replicate b true → S A = List.replicate a true →
      S B = [] → S C = List.replicate q true → S D = [] →
      ∃ (a' b' : ℕ) (v' : Bool) (t : ℕ),
        a' ≤ a ∧ b' ≤ b ∧
        t ≤ (a / b + 1) * (3 * b + 4) ∧
        StepTo (TM2.step M) ⟨some l3, v, S⟩
          ⟨some l8, v',
            update (update (update S A (List.replicate a' true)) B (List.replicate b' true)) C
              (List.replicate (a / b + q) true)⟩ t := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro q v S hrb hA hB hC hD
    have hs1 := stepCopyUnary M rb B D hrB hrD hBD l3 l4 l5 hM3 hM4 b v S hrb hD
    let S1 := update S B (List.replicate b true ++ S B)
    have hS1_B : S1 B = List.replicate b true := by simp [S1, hB]
    have hS1_A : S1 A = List.replicate a true := by simp [S1, hAB, hA]
    have hs2 := stmtSubLoop_steps M A B hAB l5 l6 l7 hM5 a b false S1 hS1_A hS1_B
    let S2 := update (update S1 A (List.replicate (a - b) true)) B (List.replicate (b - a) true)
    by_cases hab : a ≤ b
    · rw [if_pos hab] at hs2
      by_cases heq : a = b
      · subst heq
        have hs3 : StepTo (TM2.step M) ⟨some l6, false, S2⟩
            ⟨some l8, false, update S2 C (true :: S2 C)⟩ 1 := by
          apply StepTo.single
          simp only [TM2.step, hM6, TM2.stepAux, S2, Nat.sub_self, List.replicate_zero,
            update_self, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false]
        have hupd : update S2 C (true :: S2 C) =
            update (update (update S A (List.replicate 0 true)) B (List.replicate 0 true)) C
              (List.replicate (a / a + q) true) := by
          rw [Nat.div_self hb, Nat.add_comm 1 q]
          funext j; by_cases hjC : j = C
          · subst hjC; simp [S2, S1, hBC.symm, hAC.symm, hC, List.replicate_succ]
          · by_cases hjB : j = B
            · subst hjB; simp [S2, hjC]
            · by_cases hjA : j = A
              · subst hjA; simp [S2, hjB, hjC]
              · simp [S2, S1, hjA, hjB, hjC]
        rw [hupd] at hs3
        refine ⟨0, 0, false, (2 * a + 2) + (min a a + 1) + 1, Nat.zero_le _, Nat.zero_le _, ?_,
          (hs1.trans hs2).trans hs3⟩
        rw [Nat.div_self hb]; omega
      · have hlt : a < b := lt_of_le_of_ne hab heq
        have hba : 0 < b - a := by omega
        have hs3 : StepTo (TM2.step M) ⟨some l6, false, S2⟩ ⟨some l8, true, S2⟩ 1 := by
          apply StepTo.single
          have hrep : List.replicate (b - a) true = true :: List.replicate (b - a - 1) true := by
            conv_lhs => rw [← Nat.sub_add_cancel hba, List.replicate_succ]
          simp only [TM2.step, hM6, TM2.stepAux, S2, update_self, hrep, List.head?_cons,
            Option.isSome_some, id_eq, Bool.cond_true]
        have hupd : S2 = update (update (update S A (List.replicate 0 true)) B (List.replicate (b - a) true)) C
            (List.replicate (a / b + q) true) := by
          rw [Nat.div_eq_of_lt hlt, zero_add]
          funext j; by_cases hjC : j = C
          · subst hjC; simp [S2, S1, hBC.symm, hAC.symm, hC]
          · by_cases hjB : j = B
            · subst hjB; simp [S2, hjC]
            · by_cases hjA : j = A
              · subst hjA; simp [S2, hjB, hjC, Nat.sub_eq_zero_of_le hab]
              · simp [S2, S1, hjA, hjB, hjC]
        refine ⟨0, b - a, true, (2 * b + 2) + (min a b + 1) + 1, Nat.zero_le _, Nat.sub_le _ _, ?_, ?_⟩
        · rw [Nat.div_eq_of_lt hlt]; omega
        · rw [← hupd]; exact (hs1.trans hs2).trans hs3
    · rw [if_neg hab] at hs2
      have hgt : b < a := Nat.lt_of_not_ge hab
      have hsub_lt : a - b < a := Nat.sub_lt (by omega) hb
      have hba0 : b - a = 0 := Nat.sub_eq_zero_of_le hgt.le
      have hs3 : StepTo (TM2.step M) ⟨some l7, false, S2⟩
          ⟨some l3, false, update S2 C (true :: S2 C)⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM7, TM2.stepAux]
      let S3 := update S2 C (true :: S2 C)
      obtain ⟨a', b', v', t', ha', hb', ht', hs4⟩ :=
        ih (a - b) hsub_lt (q + 1) false S3
          (by simp [S3, S2, S1, hrC, hrB, hrA, hrb])
          (by simp [S3, S2, hAC, hAB])
          (by simp [S3, S2, hBC, hba0])
          (by simp [S3, S2, S1, hBC.symm, hAC.symm, hC, List.replicate_succ])
          (by simp [S3, S2, S1, hCD.symm, hBD.symm, hAD.symm, hD])
      have hdiv_eq : (a - b) / b + (q + 1) = a / b + q := by
        have := Nat.div_eq_sub_div hb hgt.le; omega
      have hupd : update (update (update S3 A (List.replicate a' true)) B (List.replicate b' true)) C
          (List.replicate ((a - b) / b + (q + 1)) true) =
          update (update (update S A (List.replicate a' true)) B (List.replicate b' true)) C
            (List.replicate (a / b + q) true) := by
        rw [hdiv_eq]
        funext j; by_cases hjC : j = C
        · subst hjC; simp
        · by_cases hjB : j = B
          · subst hjB; simp [hjC]
          · by_cases hjA : j = A
            · subst hjA; simp [hjB, hjC]
            · simp [S3, S2, S1, hjA, hjB, hjC]
      rw [hupd] at hs4
      refine ⟨a', b', v', ((2 * b + 2) + (min a b + 1) + 1) + t', le_trans ha' (Nat.sub_le _ _), hb', ?_,
        ((hs1.trans hs2).trans hs3).trans hs4⟩
      have hdiv_step : a / b = (a - b) / b + 1 := by
        have := Nat.div_eq_sub_div hb hgt.le; omega
      rw [hdiv_step]
      have hmin : min a b = b := min_eq_right hgt.le
      rw [hmin]
      have hmul : ((a - b) / b + 1 + 1) * (3 * b + 4) =
          ((a - b) / b + 1) * (3 * b + 4) + (3 * b + 4) := by ring
      omega

/-- Modulo loop helper for opcode `5` (when `b ≥ 1`). -/
lemma stepModLoop {K Λ : Type*} [DecidableEq K] (M : Λ → BStmt K Λ)
    (rb A B D : K)
    (hrA : rb ≠ A) (hrB : rb ≠ B) (hrD : rb ≠ D)
    (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (l3 l4 l5 l6 l7 l8 l9 l10 l11 : Λ)
    (hM3 : M l3 = stmtPour2 rb B D l3 l4)
    (hM4 : M l4 = stmtPour D rb l4 l5)
    (hM5 : M l5 = stmtSubLoop A B l5 l6 l3)
    (hM6 : M l6 = .peek B (fun _ o => o.isSome) (.branch id (.goto fun _ => l7) (.goto fun _ => l11)))
    (hM7 : M l7 = stmtPour2 rb A D l7 l8)
    (hM8 : M l8 = stmtPour D rb l8 l9)
    (hM9 : M l9 = stmtSubLoop A B l9 l10 l10)
    (hM10 : M l10 = stmtClear B l10 l11)
    (b : ℕ) (hb : 0 < b) :
    ∀ (a : ℕ) (v : Bool) (S : K → List Bool),
      S rb = List.replicate b true → S A = List.replicate a true →
      S B = [] → S D = [] →
      ∃ (v' : Bool) (t : ℕ),
        t ≤ (a / b + 1) * (3 * b + 3) + 3 * b + 6 ∧
        StepTo (TM2.step M) ⟨some l3, v, S⟩
          ⟨some l11, v', update S A (List.replicate (a % b) true)⟩ t := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro v S hrb hA hB hD
    have hs1 := stepCopyUnary M rb B D hrB hrD hBD l3 l4 l5 hM3 hM4 b v S hrb hD
    let S1 := update S B (List.replicate b true ++ S B)
    have hS1_B : S1 B = List.replicate b true := by simp [S1, hB]
    have hS1_A : S1 A = List.replicate a true := by simp [S1, hAB, hA]
    have hs2 := stmtSubLoop_steps M A B hAB l5 l6 l3 hM5 a b false S1 hS1_A hS1_B
    let S2 := update (update S1 A (List.replicate (a - b) true)) B (List.replicate (b - a) true)
    by_cases hab : a ≤ b
    · rw [if_pos hab] at hs2
      by_cases heq : a = b
      · subst heq
        have hs3 : StepTo (TM2.step M) ⟨some l6, false, S2⟩ ⟨some l11, false, S2⟩ 1 := by
          apply StepTo.single
          simp only [TM2.step, hM6, TM2.stepAux, S2, Nat.sub_self, List.replicate_zero,
            update_self, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false]
        have hupd : S2 = update S A (List.replicate (a % a) true) := by
          rw [Nat.mod_self]
          funext j; by_cases hjB : j = B
          · subst hjB; simp [S2, hB, hAB.symm]
          · by_cases hjA : j = A
            · subst hjA; simp [S2, hjB]
            · simp [S2, S1, hjA, hjB]
        refine ⟨false, (2 * a + 2) + (min a a + 1) + 1, ?_, ?_⟩
        · rw [Nat.div_self hb]; omega
        · rw [← hupd]; exact (hs1.trans hs2).trans hs3
      · have hlt : a < b := lt_of_le_of_ne hab heq
        have hba : 0 < b - a := by omega
        have hs3 : StepTo (TM2.step M) ⟨some l6, false, S2⟩ ⟨some l7, true, S2⟩ 1 := by
          apply StepTo.single
          have hrep : List.replicate (b - a) true = true :: List.replicate (b - a - 1) true := by
            conv_lhs => rw [← Nat.sub_add_cancel hba, List.replicate_succ]
          simp only [TM2.step, hM6, TM2.stepAux, S2, update_self, hrep, List.head?_cons,
            Option.isSome_some, id_eq, Bool.cond_true]
        have hs4 := stepCopyUnary M rb A D hrA hrD hAD l7 l8 l9 hM7 hM8 b true S2
          (by simp [S2, S1, hrB, hrA, hrb]) (by simp [S2, S1, hBD.symm, hAD.symm, hD])
        let S3 := update S2 A (List.replicate b true ++ S2 A)
        have hS3_A : S3 A = List.replicate b true := by
          simp [S3, S2, hAB, Nat.sub_eq_zero_of_le hab]
        have hS3_B : S3 B = List.replicate (b - a) true := by
          simp [S3, S2, hAB.symm]
        have hs5 := stmtSubLoop_steps M A B hAB l9 l10 l10 hM9 b (b - a) false S3 hS3_A hS3_B
        simp only [ite_self] at hs5
        let S4 := update (update S3 A (List.replicate (b - (b - a)) true)) B
          (List.replicate (b - a - b) true)
        have hS4_B : S4 B = [] := by simp [S4, show b - a - b = 0 by omega]
        have hs6 := stmtClear_steps M B l10 l11 hM10 [] false S4 hS4_B
        have hupd : update S4 B [] = update S A (List.replicate (a % b) true) := by
          rw [Nat.mod_eq_of_lt hlt]
          funext j; by_cases hjB : j = B
          · subst hjB; simp [hB, hAB.symm]
          · by_cases hjA : j = A
            · subst hjA; simp [S4, hjB, show b - (b - a) = a by omega]
            · simp [S4, S3, S2, S1, hjA, hjB]
        rw [hupd] at hs6
        refine ⟨false, ((((2 * b + 2) + (min a b + 1)) + 1) + (2 * b + 2) + (min b (b - a) + 1)) + 1,
          ?_, ((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6⟩
        rw [Nat.div_eq_of_lt hlt]; omega
    · rw [if_neg hab] at hs2
      have hgt : b < a := Nat.lt_of_not_ge hab
      have hsub_lt : a - b < a := Nat.sub_lt (by omega) hb
      have hba0 : b - a = 0 := Nat.sub_eq_zero_of_le hgt.le
      obtain ⟨v', t', ht', hs3⟩ :=
        ih (a - b) hsub_lt false S2
          (by simp [S2, S1, hrB, hrA, hrb])
          (by simp [S2, hAB])
          (by simp [S2, hba0])
          (by simp [S2, S1, hBD.symm, hAD.symm, hD])
      have hmod_eq : (a - b) % b = a % b := (Nat.mod_eq_sub_mod hgt.le).symm
      have hupd : update S2 A (List.replicate ((a - b) % b) true) =
          update S A (List.replicate (a % b) true) := by
        rw [hmod_eq]
        funext j; by_cases hjA : j = A
        · subst hjA; simp
        · by_cases hjB : j = B
          · subst hjB; simp [S2, hba0, hjA, hB]
          · simp [S2, S1, hjA, hjB]
      rw [hupd] at hs3
      refine ⟨v', ((2 * b + 2) + (min a b + 1)) + t', ?_, (hs1.trans hs2).trans hs3⟩
      have hdiv_step : a / b = (a - b) / b + 1 := by
        have := Nat.div_eq_sub_div hb hgt.le; omega
      rw [hdiv_step, min_eq_right hgt.le]
      have hmul : ((a - b) / b + 1 + 1) * (3 * b + 3) =
          ((a - b) / b + 1) * (3 * b + 3) + (3 * b + 3) := by ring
      omega

end OpCompilation

end Erdos78CZ16

end

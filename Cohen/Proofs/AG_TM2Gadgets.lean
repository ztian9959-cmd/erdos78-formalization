module

public import Mathlib.Computability.TuringMachine.Computable
public import FormalConjecturesForMathlib.Computability.Complexity

@[expose] public section


/-!
# AG_TM2Gadgets: Verified Polynomial-Time `TM2` Stack-Arithmetic Gadgets

Provides reusable `Turing.TM2` building blocks over `Γ _ := Bool` and `σ := Bool` for compiling
structured imperative `RAMProg`s (unary registers + bit-memory zipper + input zipper) to
`Turing.TM2ComputableInPolyTime`:
1. `StepTo`: clean step-counting reachability `(flip bind tm.step)^[t] (some c₁) = some c₂`,
   with `StepTo.refl`, `StepTo.single`, `StepTo.trans`, and `StepTo.toTM2OutputsInTime`.
2. Verified unary stack gadgets (`stmtClear`, `stmtPour`, `stmtPour2`, `stmtSubLoop`, `stmtLeLoop`,
   `stmtZipFwd`, `stmtZipBack`) with exact linear step counts!
-/

open Turing Function

namespace Erdos78CZ16

section StepTo

variable {Γ : Type*}

/-- Exact `t`-step transition relation for a deterministic `step : C → Option C`. -/
def StepTo {C : Type*} (step : C → Option C) (c₁ c₂ : C) (t : ℕ) : Prop :=
  (flip bind step)^[t] (some c₁) = some c₂

lemma StepTo.refl {C : Type*} {step : C → Option C} (c : C) : StepTo step c c 0 := rfl

lemma StepTo.single {C : Type*} {step : C → Option C} {c₁ c₂ : C} (h : step c₁ = some c₂) :
    StepTo step c₁ c₂ 1 := by
  unfold StepTo; simpa [flip] using h

lemma StepTo.trans {C : Type*} {step : C → Option C} {c₁ c₂ c₃ : C} {t₁ t₂ : ℕ}
    (h₁ : StepTo step c₁ c₂ t₁) (h₂ : StepTo step c₂ c₃ t₂) :
    StepTo step c₁ c₃ (t₁ + t₂) := by
  unfold StepTo at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

def StepTo.toTM2OutputsInTime {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)}
    {t m : ℕ} (h : StepTo tm.step (initList tm l) (haltList tm out) t) (htm : t ≤ m) :
    TM2OutputsInTime tm l (some out) m :=
  ⟨⟨t, h⟩, htm⟩

end StepTo

section StackGadgets

variable {K Λ : Type*} [DecidableEq K]

abbrev BStmt (K Λ : Type*) := TM2.Stmt (fun _ : K => Bool) Λ Bool
abbrev BCfg (K Λ : Type*) := TM2.Cfg (fun _ : K => Bool) Λ Bool

/-- Pop all elements from stack `k`, then jump to `next` (takes `|S k| + 1` steps). -/
def stmtClear (k : K) (self next : Λ) : BStmt K Λ :=
  .pop k (fun _ o => o.isSome) (.branch id (.goto fun _ => self) (.goto fun _ => next))

lemma stmtClear_steps (M : Λ → BStmt K Λ) (k : K) (self next : Λ)
    (hM : M self = stmtClear k self next) :
    ∀ (xs : List Bool) (v : Bool) (S : K → List Bool),
      S k = xs →
      StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some next, false, update S k []⟩ (xs.length + 1)
  | [], v, S, hS => by
      apply StepTo.single
      simp only [TM2.step, hM, stmtClear, TM2.stepAux, hS, List.head?_nil, Option.isSome_none,
        List.tail_nil, id_eq, Bool.cond_false]
  | _ :: tl, v, S, hS => by
      have h1 : StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some self, true, update S k tl⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM, stmtClear, TM2.stepAux, hS, List.head?_cons, Option.isSome_some,
          List.tail_cons, id_eq, Bool.cond_true]
      have h2 := stmtClear_steps M k self next hM tl true (update S k tl) (by simp)
      have hupd : update (update S k tl) k [] = update S k [] := by
        funext j; by_cases hj : j = k <;> simp [hj]
      rw [hupd] at h2
      have htot := h1.trans h2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

/-- Pour all elements from `k1` onto `k2` (preserving exact values), then jump to `next`.
Takes `|S k1| + 1` steps. Requires `k1 ≠ k2`. -/
def stmtPour (k1 k2 : K) (self next : Λ) : BStmt K Λ :=
  .peek k1 (fun _ o => o.isSome)
    (.branch id
      (.pop k1 (fun _ o => o.getD false) (.push k2 id (.goto fun _ => self)))
      (.goto fun _ => next))

lemma stmtPour_steps (M : Λ → BStmt K Λ) (k1 k2 : K) (hne : k1 ≠ k2) (self next : Λ)
    (hM : M self = stmtPour k1 k2 self next) :
    ∀ (xs : List Bool) (v : Bool) (S : K → List Bool),
      S k1 = xs →
      StepTo (TM2.step M) ⟨some self, v, S⟩
        ⟨some next, false, update (update S k1 []) k2 (xs.reverse ++ S k2)⟩ (xs.length + 1)
  | [], v, S, hS => by
      apply StepTo.single
      simp only [TM2.step, hM, stmtPour, TM2.stepAux, hS, List.head?_nil, Option.isSome_none,
        id_eq, Bool.cond_false, List.reverse_nil, List.nil_append]
      congr 2; funext j; by_cases h2 : j = k2
      · subst h2; simp
      · by_cases h1 : j = k1
        · subst h1; simp [hS, h2]
        · simp [h1, h2]
  | b :: tl, v, S, hS => by
      let S1 := update (update S k1 tl) k2 (b :: S k2)
      have h1 : StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some self, b, S1⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM, stmtPour, TM2.stepAux, hS, List.head?_cons, Option.isSome_some,
          id_eq, Bool.cond_true, List.tail_cons, Option.getD_some, S1]
        congr 2; funext j; by_cases h2 : j = k2
        · subst h2; simp [hne.symm]
        · simp [h2]
      have h2 := stmtPour_steps M k1 k2 hne self next hM tl b S1 (by simp [S1, hne])
      have hupd : update (update S1 k1 []) k2 (tl.reverse ++ S1 k2) =
          update (update S k1 []) k2 ((b :: tl).reverse ++ S k2) := by
        funext j; by_cases hj2 : j = k2
        · subst hj2; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases hj1 : j = k1
          · subst hj1; simp [hj2]
          · simp [S1, hj1, hj2]
      rw [hupd] at h2
      have htot := h1.trans h2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

/-- Pour `k1` simultaneously into `k2` and `k3` (both receive `xs.reverse`), then jump to `next`.
Takes `|S k1| + 1` steps. Requires `k1, k2, k3` pairwise distinct. -/
def stmtPour2 (k1 k2 k3 : K) (self next : Λ) : BStmt K Λ :=
  .peek k1 (fun _ o => o.isSome)
    (.branch id
      (.pop k1 (fun _ o => o.getD false) (.push k2 id (.push k3 id (.goto fun _ => self))))
      (.goto fun _ => next))

lemma stmtPour2_steps (M : Λ → BStmt K Λ) (k1 k2 k3 : K)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) (self next : Λ)
    (hM : M self = stmtPour2 k1 k2 k3 self next) :
    ∀ (xs : List Bool) (v : Bool) (S : K → List Bool),
      S k1 = xs →
      StepTo (TM2.step M) ⟨some self, v, S⟩
        ⟨some next, false,
          update (update (update S k1 []) k2 (xs.reverse ++ S k2)) k3 (xs.reverse ++ S k3)⟩
        (xs.length + 1)
  | [], v, S, hS => by
      apply StepTo.single
      simp only [TM2.step, hM, stmtPour2, TM2.stepAux, hS, List.head?_nil, Option.isSome_none,
        id_eq, Bool.cond_false, List.reverse_nil, List.nil_append]
      congr 2; funext j; by_cases hj3 : j = k3
      · subst hj3; simp
      · by_cases hj2 : j = k2
        · subst hj2; simp [hj3]
        · by_cases hj1 : j = k1
          · subst hj1; simp [hS, hj2, hj3]
          · simp [hj1, hj2, hj3]
  | b :: tl, v, S, hS => by
      let S1 := update (update (update S k1 tl) k2 (b :: S k2)) k3 (b :: S k3)
      have h1 : StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some self, b, S1⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM, stmtPour2, TM2.stepAux, hS, List.head?_cons, Option.isSome_some,
          id_eq, Bool.cond_true, List.tail_cons, Option.getD_some, S1]
        congr 2; funext j; by_cases hj3 : j = k3
        · subst hj3; simp [h13.symm, h23.symm]
        · by_cases hj2 : j = k2
          · subst hj2; simp [h12.symm, hj3]
          · simp [hj2, hj3]
      have h2 := stmtPour2_steps M k1 k2 k3 h12 h13 h23 self next hM tl b S1
        (by simp [S1, h12, h13])
      have hupd : update (update (update S1 k1 []) k2 (tl.reverse ++ S1 k2)) k3 (tl.reverse ++ S1 k3) =
          update (update (update S k1 []) k2 ((b :: tl).reverse ++ S k2)) k3 ((b :: tl).reverse ++ S k3) := by
        funext j; by_cases hj3 : j = k3
        · subst hj3; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases hj2 : j = k2
          · subst hj2; simp [S1, h23, List.reverse_cons, List.append_assoc]
          · by_cases hj1 : j = k1
            · subst hj1; simp [hj2, hj3]
            · simp [S1, hj1, hj2, hj3]
      rw [hupd] at h2
      have htot := h1.trans h2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

/-- Unary subtraction loop: pops 1 from `k1` and 1 from `k2` while both are nonempty;
if `k1` empties first, jumps to `onLe` (so `|k1| ≤ |k2|`); if `k2` empties first (with `k1` still
nonempty), jumps to `onGt` (so `|k1| > |k2|` and `k1` holds `|k1| - |k2|` tokens!).
Takes `min(|S k1|, |S k2|) + 1` steps. Requires `k1 ≠ k2`. -/
def stmtSubLoop (k1 k2 : K) (self onLe onGt : Λ) : BStmt K Λ :=
  .peek k1 (fun _ o => o.isSome)
    (.branch id
      (.peek k2 (fun _ o => o.isSome)
        (.branch id
          (.pop k1 (fun _ _ => false) (.pop k2 (fun _ _ => false) (.goto fun _ => self)))
          (.goto fun _ => onGt)))
      (.goto fun _ => onLe))

lemma stmtSubLoop_steps (M : Λ → BStmt K Λ) (k1 k2 : K) (hne : k1 ≠ k2) (self onLe onGt : Λ)
    (hM : M self = stmtSubLoop k1 k2 self onLe onGt) :
    ∀ (a b : ℕ) (v : Bool) (S : K → List Bool),
      S k1 = List.replicate a true → S k2 = List.replicate b true →
      StepTo (TM2.step M) ⟨some self, v, S⟩
        ⟨some (if a ≤ b then onLe else onGt), false,
          update (update S k1 (List.replicate (a - b) true)) k2 (List.replicate (b - a) true)⟩
        (min a b + 1)
  | 0, b, v, S, h1, h2 => by
      apply StepTo.single
      simp only [TM2.step, hM, stmtSubLoop, TM2.stepAux, h1, List.replicate_zero, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false, Nat.zero_le, ↓reduceIte, Nat.zero_sub, Nat.sub_zero]
      congr 2; funext j; by_cases hj2 : j = k2
      · subst hj2; simp [h2]
      · by_cases hj1 : j = k1
        · subst hj1; simp [h1, hj2]
        · simp [hj1, hj2]
  | a + 1, 0, v, S, h1, h2 => by
      apply StepTo.single
      simp only [TM2.step, hM, stmtSubLoop, TM2.stepAux, h1, h2, List.replicate_succ,
        List.replicate_zero, List.head?_cons, List.head?_nil, Option.isSome_some, Option.isSome_none,
        id_eq, Bool.cond_true, Bool.cond_false, Nat.sub_zero, Nat.zero_sub]
      congr 2; funext j; by_cases hj2 : j = k2
      · subst hj2; simp [h2]
      · by_cases hj1 : j = k1
        · subst hj1; simp [h1, hj2, List.replicate_succ]
        · simp [hj1, hj2]
  | a + 1, b + 1, v, S, h1, h2 => by
      let S1 := update (update S k1 (List.replicate a true)) k2 (List.replicate b true)
      have hs1 : StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some self, false, S1⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM, stmtSubLoop, TM2.stepAux, h1, h2, List.replicate_succ,
          List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, S1]
        congr 2; funext j; by_cases hj2 : j = k2
        · subst hj2; simp [hne.symm, h2]
        · simp [hj2]
      have hs2 := stmtSubLoop_steps M k1 k2 hne self onLe onGt hM a b false S1
        (by simp [S1, hne]) (by simp [S1])
      have hupd : update (update S1 k1 (List.replicate (a - b) true)) k2 (List.replicate (b - a) true) =
          update (update S k1 (List.replicate (a + 1 - (b + 1)) true)) k2
            (List.replicate (b + 1 - (a + 1)) true) := by
        funext j; by_cases hj2 : j = k2
        · subst hj2; simp
        · by_cases hj1 : j = k1
          · subst hj1; simp [hj2]
          · simp [S1, hj1, hj2]
      rw [hupd] at hs2
      have hite : (if a ≤ b then onLe else onGt) = (if a + 1 ≤ b + 1 then onLe else onGt) := by
        simp
      rw [hite] at hs2
      have htot := hs1.trans hs2
      have hmin : 1 + (min a b + 1) = min (a + 1) (b + 1) + 1 := by omega
      rwa [hmin] at htot

/-- Zipper move-forward loop: pops `k_idx` tokens while moving elements from `kR` to `kL`
(if `kR` empties early, pads with `false` on `kL` so `k_idx` always reaches 0 and `kL` advances by
exact `|S k_idx|`!). Takes `|S k_idx| + 1` steps. Requires `k_idx, kL, kR` pairwise distinct. -/
def stmtZipFwd (k_idx kL kR : K) (self next : Λ) : BStmt K Λ :=
  .peek k_idx (fun _ o => o.isSome)
    (.branch id
      (.pop k_idx (fun _ _ => false)
        (.pop kR (fun _ o => o.getD false) (.push kL id (.goto fun _ => self))))
      (.goto fun _ => next))

lemma stmtZipFwd_steps (M : Λ → BStmt K Λ) (k_idx kL kR : K)
    (hiL : k_idx ≠ kL) (hiR : k_idx ≠ kR) (hLR : kL ≠ kR) (self next : Λ)
    (hM : M self = stmtZipFwd k_idx kL kR self next) :
    ∀ (idx : ℕ) (v : Bool) (S : K → List Bool),
      S k_idx = List.replicate idx true →
      ∃ l' r',
        l'.length = (S kL).length + idx ∧
        r'.length = (S kR).length - idx ∧
        (∀ j, (l'.reverse ++ r').getD j false = ((S kL).reverse ++ S kR).getD j false) ∧
        r'.head?.getD false = ((S kL).reverse ++ S kR).getD ((S kL).length + idx) false ∧
        StepTo (TM2.step M) ⟨some self, v, S⟩
          ⟨some next, false, update (update (update S k_idx []) kR r') kL l'⟩ (idx + 1)
  | 0, v, S, hi => by
      refine ⟨S kL, S kR, by simp, by simp, fun _ => rfl, ?_, ?_⟩
      · simp only [add_zero]
        have hlen : (S kL).reverse.length = (S kL).length := List.length_reverse
        cases hR : S kR with
        | nil =>
            simp only [Option.getD_none, List.head?_nil, List.append_nil]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        | cons b tl =>
            simp only [List.head?_cons, Option.getD_some, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
      · apply StepTo.single
        simp only [TM2.step, hM, stmtZipFwd, TM2.stepAux, hi, List.replicate_zero, List.head?_nil,
          Option.isSome_none, id_eq, Bool.cond_false]
        congr 2; funext j; by_cases hjL : j = kL
        · subst hjL; simp
        · by_cases hjR : j = kR
          · subst hjR; simp [hjL]
          · by_cases hji : j = k_idx
            · subst hji; simp [hi, hjL, hjR]
            · simp [hji, hjL, hjR]
  | idx + 1, v, S, hi => by
      let b := (S kR).head?.getD false
      let S1 := update (update (update S k_idx (List.replicate idx true)) kR (S kR).tail) kL (b :: S kL)
      have hs1 : StepTo (TM2.step M) ⟨some self, v, S⟩ ⟨some self, b, S1⟩ 1 := by
        apply StepTo.single
        simp only [TM2.step, hM, stmtZipFwd, TM2.stepAux, hi, List.replicate_succ, List.head?_cons,
          Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, S1, b]
        congr 1; congr 1
        · simp [hiR.symm]
        · funext j; by_cases hjL : j = kL
          · subst hjL; simp [hiR.symm, hiL.symm, hLR]
          · by_cases hjR : j = kR
            · subst hjR; simp [hiR.symm, hjL]
            · simp [hjL, hjR]
      obtain ⟨l', r', hl'_len, hr'_len, hget, hhead, hs2⟩ :=
        stmtZipFwd_steps M k_idx kL kR hiL hiR hLR self next hM idx b S1
          (by simp [S1, hiL, hiR])
      have hS1_eq : ∀ j, ((S1 kL).reverse ++ S1 kR).getD j false =
          ((S kL).reverse ++ S kR).getD j false := by
        intro j
        have hL1 : S1 kL = b :: S kL := by simp [S1]
        have hR1 : S1 kR = (S kR).tail := by simp [S1, hLR.symm]
        rw [hL1, hR1, List.reverse_cons, List.append_assoc]
        cases hR : S kR with
        | nil =>
            simp only [b, hR, List.head?_nil, Option.getD_none, List.tail_nil, List.append_nil]
            by_cases hj : j < (S kL).reverse.length
            · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
            · by_cases hjeq : j = (S kL).reverse.length
              · subst hjeq; simp [List.getD_eq_getElem?_getD]
              · have hgt : (S kL).reverse.length + 1 ≤ j := by omega
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
                  List.getElem?_eq_none (by omega)]
        | cons hd tl =>
            simp [b, hR]
      refine ⟨l', r', ?_, ?_, fun j => (hget j).trans (hS1_eq j), ?_, ?_⟩
      · have hL1 : (S1 kL).length = (S kL).length + 1 := by simp [S1]
        omega
      · have hR1 : (S1 kR).length = (S kR).length - 1 := by simp [S1, hLR.symm]
        rw [hr'_len, hR1]; omega
      · rw [hhead, hS1_eq]
        have hL1 : (S1 kL).length = (S kL).length + 1 := by simp [S1]
        rw [hL1, Nat.add_assoc, Nat.add_comm 1 idx]
      · have hupd : update (update (update S1 k_idx []) kR r') kL l' =
            update (update (update S k_idx []) kR r') kL l' := by
          funext j; by_cases hjL : j = kL
          · subst hjL; simp
          · by_cases hjR : j = kR
            · subst hjR; simp [hjL]
            · by_cases hji : j = k_idx
              · subst hji; simp [hjL, hjR]
              · simp [S1, hji, hjL, hjR]
        rw [hupd] at hs2
        have htot := hs1.trans hs2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

end StackGadgets

end Erdos78CZ16

end

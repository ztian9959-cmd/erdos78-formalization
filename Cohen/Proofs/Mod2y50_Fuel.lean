module

public import AG_RAMToTM2

@[expose] public section

/-! Padding execution budgets without changing registers or memory. -/
namespace Erdos78CZ16

theorem fuel50 (R B : ℕ) (p : RAMProg) (d : ℕ) :
    ∀ f i rs m k s t, evalRAMB R B p f i rs m = some (k,s,t) →
      evalRAMB R B p (f+d) i rs m = some (k+d,s,t) := by
  induction p with
  | skip => simp [evalRAMB]
  | op o x a b ho =>
    intro f i rs m k s t h
    cases f <;> simp [evalRAMB,Nat.succ_add] at h ⊢
    grind
  | seq p q hp hq =>
    intro f i rs m k s t h
    rw [evalRAMB] at h ⊢
    cases e : evalRAMB R B p f i rs m with
    | none => simp [e] at h
    | some v =>
      obtain ⟨j,u,w⟩ := v
      rw [hp _ _ _ _ _ _ _ e]
      rw [e] at h
      exact hq j i u w k s t h
  | ite0 r p q hp hq =>
    intro f i rs m k s t h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [Nat.succ_add,evalRAMB]
      rw [evalRAMB] at h
      split at h
      · rename_i hz
        rw [if_pos hz]
        exact hp _ _ _ _ _ _ _ h
      · rename_i hn
        rw [if_neg hn]
        split at h
        · rename_i j u w e
          rw [hq _ _ _ _ _ _ _ e,Nat.succ_add]
          cases h
          rfl
        · contradiction
  | whileNZ r p hp =>
    suffices aux : ∀ n f i rs m k s t,
        evalWhileB R r (evalRAMB R B p) n f i rs m = some (k,s,t) →
        evalWhileB R r (evalRAMB R B p) (n+d) (f+d) i rs m = some (k+d,s,t) by
      intro f i rs m k s t h
      rw [evalRAMB, Nat.add_right_comm]
      exact aux (f+1) f i rs m k s t h
    intro n
    induction n with
    | zero => simp [evalWhileB]
    | succ n ih =>
      intro f i rs m k s t h
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        rw [Nat.succ_add,Nat.succ_add,evalWhileB]
        rw [evalWhileB] at h
        split at h
        · rename_i hz
          rw [if_pos hz]
          cases h
          rfl
        · rename_i hn
          rw [if_neg hn]
          split at h
          · rename_i j u w e
            rw [hp _ _ _ _ _ _ _ e,Nat.succ_add]
            exact ih _ _ _ _ _ _ _ h
          · contradiction


theorem budget50 {R B f F k : ℕ} {p : RAMProg} {i m t : List Bool} {rs s : List ℕ}
    (h : evalRAMB R B p f i rs m = some (k,s,t)) (hf : f ≤ F) :
    evalRAMB R B p F i rs m = some (k + (F-f),s,t) := by
  simpa only [Nat.add_sub_of_le hf] using fuel50 R B p (F-f) f i rs m k s t h


/-- Compose independent runs, carrying any unused budget into the second run. -/
theorem seq50 {R B f g k j : ℕ} {p q : RAMProg} {i m t u : List Bool} {rs s v : List ℕ}
    (h : evalRAMB R B p f i rs m = some (k,s,t))
    (h₂ : evalRAMB R B q g i s t = some (j,v,u)) :
    evalRAMB R B (.seq p q) (f+g) i rs m = some (j+k,v,u) := by
  rw [evalRAMB, fuel50 R B p g _ _ _ _ _ _ _ h, Nat.add_comm k g]
  exact fuel50 R B q k _ _ _ _ _ _ _ h₂

/-- Allow a larger external budget and independent bounds for both components. -/
theorem seqBudget50 {R B f g F k j : ℕ} {p q : RAMProg} {i m t u : List Bool} {rs s v : List ℕ}
    (h : evalRAMB R B p f i rs m = some (k,s,t))
    (h₂ : evalRAMB R B q g i s t = some (j,v,u)) (hf : f+g ≤ F) :
    evalRAMB R B (.seq p q) F i rs m = some (j+k+(F-(f+g)),v,u) :=
  budget50 (seq50 h h₂) hf

#print axioms seq50
#print axioms seqBudget50
#print axioms fuel50
#print axioms budget50
end Erdos78CZ16



end

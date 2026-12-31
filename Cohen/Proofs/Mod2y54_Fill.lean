module

public import Mod2y53_Digits
public import Mod2y50_Fuel

@[expose] public section

/-! Descending table fill under bounded RAM semantics with auto-extending memory. -/
namespace Erdos78CZ16

theorem fill54 (R B c b o M T : ℕ) (p : RAMProg) (i : List Bool)
    (z : Fin M → Bool) (P : List ℕ → Prop)
    (hc : c < R+1) (hb : b < R+1) (ho : o < R+1)
    (bit : ∀ (j : Fin M) (r : List ℕ) (m : List Bool),
      P r → RegsBound R B r → r.getD c 0 = j.val+1 → r.getD o 0 = 1 →
      ∃ k s t, evalRAMB R B p T i (r.set c j.val) m = some (k,s,t) ∧
        P s ∧ RegsBound R B s ∧ s.getD c 0 = j.val ∧ s.getD o 0 = 1 ∧
        decide (s.getD b 0 ≠ 0) = z j ∧
        ∀ l : Fin M, j < l → t.getD l.val false = m.getD l.val false)
    (f : ℕ) (rs : List ℕ) (m : List Bool) (hP : P rs) (hr : RegsBound R B rs)
    (hcnt : rs.getD c 0 = M) (hone : rs.getD o 0 = 1) (hf : (T+4)*M+1 ≤ f) :
    ∃ k s t, evalRAMB R B (progTableFill c b o p) f i rs m = some (k,s,t) ∧
      P s ∧ RegsBound R B s ∧ s.getD c 0 = 0 ∧ s.getD o 0 = 1 ∧
      ∀ j : Fin M, z j = t.getD j.val false := by
  let I := fun (n g : ℕ) (r : List ℕ) (u : List Bool) =>
    n ≤ M ∧ (T+4)*n+1 ≤ g ∧ P r ∧ RegsBound R B r ∧ r.getD c 0 = n ∧
    r.getD o 0 = 1 ∧ ∀ j : Fin M, n ≤ j.val → z j = u.getD j.val false
  have init : I M f rs m := ⟨le_rfl,hf,hP,hr,hcnt,hone,fun j h => False.elim (j.isLt.not_ge h)⟩
  suffices h : ∃ k s t, evalRAMB R B (progTableFill c b o p) f i rs m = some (k,s,t) ∧
      I 0 (k+1) s t by
    obtain ⟨k,s,t,e,_,_,a,b1,c1,o1,hz⟩ := h
    exact ⟨k,s,t,e,a,b1,c1,o1,fun j => hz j (Nat.zero_le _)⟩
  refine evalRAMB_whileNZ_bounded R B c (progTableFillBody c b o p) i I ?_ ?_ M f rs m init
  · rintro g r u ⟨_,h,_,_,a,_⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt hc],by simpa using h⟩
  · rintro n g r u ⟨hn,hg,a,hr1,hc1,ho1,hz⟩
    rw [Nat.mul_succ] at hg
    let j : Fin M := ⟨n,hn⟩
    obtain ⟨k,s,t,e,hs,hsb,hsc,hso,hval,keep⟩ := bit j r u a hr1 hc1 ho1
    change s.getD c 0 = n at hsc
    let d := g - (T+3)
    have sub := evalRAMB_sub (f := T+d+1) (i := i) (m := u) hc hc ho hr1
    rw [hc1,ho1,Nat.add_sub_cancel] at sub
    have run := fuel50 R B p (d+1) _ _ _ _ _ _ _ e
    rw [← Nat.add_assoc, ← Nat.add_assoc] at run
    have wr := evalRAMB_writeMem (f := k+d) (i := i) (m := t) hc hb hsb
    rw [hsc,hval] at wr
    refine ⟨by rw [Nat.mod_eq_of_lt hc,hc1]; omega,by omega,k+d-1,s,memWrite t n (z j),?_,
      by omega,by unfold d; omega,hs,hsb,hsc,hso,?_⟩
    · unfold progTableFillBody
      rw [show g-1 = T+d+1+1 by unfold d; omega,show k+d-1+1 = k+d by unfold d; omega]
      exact evalRAMB_seq sub (evalRAMB_seq run wr)
    · intro l hl
      rw [memWrite_getD]
      split
      · rename_i he
        rw [show l = j from Fin.ext he]
      · rename_i he
        rw [keep l (show n < l.val by omega)]
        exact hz l (by omega)

#print axioms fill54
end Erdos78CZ16


end

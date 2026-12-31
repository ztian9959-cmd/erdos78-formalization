module

public import Mod2y57_Row

@[expose] public section

/-! Link the single-row obligation to the actual explicit coloring. -/
namespace Erdos78CZ16
theorem color58 (N R B T F : ℕ) (hm : 68 ≤ scaleM N) (hR : 17 ≤ R)
    (hB : N ≤ B) (hf : (T+4)*N+1+41*N^4 ≤ F)
    (i : List Bool) (rs : List ℕ) (m : List Bool) (bit : RAMProg)
    (Q : List ℕ → Prop) (a : ℕ) (ha : 210 ≤ a+8) (hk : a+8 = scaleK N)
    (x : Fin (2^(wideField (a+8)*2^outerDx (a+8))))
    (y : Fin (2^guvInputBits (fullNMin (a+8)) ((outerN (a+8))^40) (fullE (a+8)))) :
    let P := fullP (a+8)
    let d := fullD (a+8)
    let w := P - loss45 P d
    let p := explicitPrime P
    let z := fun r => explicitRow a (by omega) x (rowArg57 (a+8) ha y r)
    let I := fun r : List ℕ => Q r ∧ r.length = R+1 ∧ r.getD 1 0 = p ∧
      r.getD 2 0 = w ∧ r.getD 4 0 = p^d ∧ r.getD 15 0 = d
    I rs → RegsBound R B rs → rs.getD 14 0 = w*p →
    rs.getD 3 0 = 1 →
    (∀ (j : Fin (w*p)) (r : List ℕ) (u : List Bool),
      I r → RegsBound R B r → r.getD 14 0 = j.val+1 → r.getD 3 0 = 1 →
      ∃ k s t, evalRAMB R B bit T i (r.set 14 j.val) u = some (k,s,t) ∧
        I s ∧ RegsBound R B s ∧ s.getD 14 0 = j.val ∧ s.getD 3 0 = 1 ∧
        decide (s.getD 0 0 ≠ 0) = z j ∧
        ∀ l : Fin (w*p), j < l → t.getD l.val false = u.getD l.val false) →
    ∃ k s t, evalRAMB R B (pipeline55 bit) F i rs m = some (k,s,t) ∧
      (∀ j, s.getD j 0 ≤ B) ∧
      decide (s.getD 0 0 ≠ 0) = explicitColorOf a ha x y := by
  intro P d w p z I hi hr hc ho hbit
  have h := pipeline55_spec N R B T F hm hR hB hf i rs m bit Q
  rw [← hk] at h
  obtain ⟨k,s,t,e,b,v⟩ := h z hi hr hc ho hbit
  exact ⟨k,s,t,e,b,v.trans (color57 a ha x y).symm⟩

#print axioms color58
end Erdos78CZ16

end

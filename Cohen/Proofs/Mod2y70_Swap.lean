module

public import Mod2y69_Round

@[expose] public section

/-! Swap the coefficient array pointers and reload the loop count without copying memory. -/
namespace Erdos78CZ16

def swap70 : RAMProg :=
  .seq (progAdd 23 39 28) (.seq (progAdd 39 40 28)
    (.seq (progAdd 40 23 28) (progAdd 36 37 28)))

theorem swap70_spec (R B : ℕ) (i m : List Bool) (s : List ℕ) (hR : 40 ≤ R)
    (hl : s.length = R+1) (hr : RegsBound R B s) (hz : s.getD 28 0 = 0) :
    ∃ t, evalRAMB R B swap70 4 i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 39 0 = s.getD 40 0 ∧
      t.getD 40 0 = s.getD 39 0 ∧ t.getD 36 0 = s.getD 37 0 ∧
      ∀ j, j ≠ 23 → j ≠ 36 → j ≠ 39 → j ≠ 40 → t.getD j 0 = s.getD j 0 := by
  have cp (r : List ℕ) (br : RegsBound R B r) (lr : r.length = R+1)
      (zr : r.getD 28 0 = 0) (d a : ℕ) (hd : d ≤ 40) (ha : a ≤ 40) :
      ∃ t, evalRAMB R B (progAdd d a 28) 1 i r m = some (0,t,m) ∧
        t.length = R+1 ∧ RegsBound R B t ∧ t.getD d 0 = r.getD a 0 ∧
        ∀ j, j ≠ d → t.getD j 0 = r.getD j 0 := by
    have e := evalRAMB_add (d:=d) (a:=a) (b:=28) (i:=i) (m:=m) (f:=0)
      (by omega) (by omega) (by omega) br
    rw [zr,Nat.add_zero] at e
    exact ⟨_,e,by simp [lr],regsBound_set br _ _ (br ⟨a,by omega⟩),
      getD_set_eq_of_lt _ _ _ (by omega),fun j h => getD_set_ne_of_ne _ _ _ _ (Ne.symm h)⟩
  obtain ⟨a,e1,l1,b1,v1,g1⟩ := cp s hr hl hz 23 39 (by decide) (by decide)
  obtain ⟨b,e2,l2,b2,v2,g2⟩ := cp a b1 l1 ((g1 28 (by decide)).trans hz) 39 40 (by decide) (by decide)
  obtain ⟨c,e3,l3,b3,v3,g3⟩ := cp b b2 l2
    (by rw [g2 28 (by decide),g1 28 (by decide),hz]) 40 23 (by decide) (by decide)
  obtain ⟨t,e4,l4,b4,v4,g4⟩ := cp c b3 l3
    (by rw [g3 28 (by decide),g2 28 (by decide),g1 28 (by decide),hz]) 36 37 (by decide) (by decide)
  refine ⟨t,seq50 e1 (seq50 e2 (seq50 e3 e4)),l4,b4,?_,?_,?_,?_⟩
  · rw [g4 39 (by decide),g3 39 (by decide),v2,g1 40 (by decide)]
  · rw [g4 40 (by decide),v3,g2 23 (by decide),v1]
  · rw [v4,g3 37 (by decide),g2 37 (by decide),g1 37 (by decide)]
  · intro j h1 h2 h3 h4
    rw [g4 j h2,g3 j h4,g2 j h3,g1 j h1]

#print axioms swap70_spec
end Erdos78CZ16

end

module

public import Mod2y54_Fill

@[expose] public section

/-! Register 14 counts down to the zero required by the evaluator. -/
namespace Erdos78CZ16

def pipeline55 (bit : RAMProg) : RAMProg :=
  .seq (progTableFill 14 0 3 bit) progDepth3Var

theorem pipeline55_spec (N R B T F : ℕ) (hm : 68 ≤ scaleM N) (hR : 17 ≤ R)
    (hB : N ≤ B) (hf : (T+4)*N+1+41*N^4 ≤ F)
    (i : List Bool) (rs : List ℕ) (m : List Bool) (bit : RAMProg)
    (Q : List ℕ → Prop) :
    let P := fullP (scaleK N)
    let d := fullD (scaleK N)
    let w := P - loss45 P d
    let p := explicitPrime P
    letI : Fact p.Prime := ⟨(explicitPrime_spec P).1⟩
    let I := fun r : List ℕ => Q r ∧ r.length = R+1 ∧ r.getD 1 0 = p ∧
      r.getD 2 0 = w ∧ r.getD 4 0 = p^d ∧ r.getD 15 0 = d
    ∀ z : Fin (w*p) → Bool, I rs → RegsBound R B rs → rs.getD 14 0 = w*p →
    rs.getD 3 0 = 1 →
    (∀ (j : Fin (w*p)) (r : List ℕ) (u : List Bool),
      I r → RegsBound R B r → r.getD 14 0 = j.val+1 → r.getD 3 0 = 1 →
      ∃ k s t, evalRAMB R B bit T i (r.set 14 j.val) u = some (k,s,t) ∧
        I s ∧ RegsBound R B s ∧ s.getD 14 0 = j.val ∧ s.getD 3 0 = 1 ∧
        decide (s.getD 0 0 ≠ 0) = z j ∧
        ∀ l : Fin (w*p), j < l → t.getD l.val false = u.getD l.val false) →
    ∃ k s t, evalRAMB R B (pipeline55 bit) F i rs m = some (k,s,t) ∧
      (∀ j, s.getD j 0 ≤ B) ∧
      decide (s.getD 0 0 ≠ 0) = depth3ResilientBool (rsPartIndexed p d w) z := by
  intro P d w p I z hi hr hc ho hbit
  let : Fact p.Prime := ⟨(explicitPrime_spec P).1⟩
  have hp : 1 < p := (explicitPrime_spec P).1.one_lt
  have hw : w ≤ p := (Nat.sub_le P _).trans
    (Nat.lt_two_pow_self.trans (explicitPrime_spec P).2.1).le
  have hd : 2 ≤ d := by unfold d fullD scaleK; omega
  have hM : w*p ≤ N := calc
    w*p ≤ p*p := Nat.mul_le_mul_right p hw
    _ = p^2 := (pow_two _).symm
    _ ≤ p^d := Nat.pow_le_pow_right (by omega) hd
    _ ≤ N := codes51 N hm
  obtain ⟨k,s,t,e,⟨_,hl,h1,h2,h4,h15⟩,hb,h14,h3,hz⟩ :=
    fill54 R B 14 0 3 (w*p) T bit i z I (by omega) (by omega) (by omega)
      hbit ((T+4)*N+1) rs m hi hr hc ho (by gcongr)
  obtain ⟨j,v,ev,_,bv,out,_⟩ := depth52 N R B (41*N^4) hm hR hB le_rfl i s t
    hl hb h1 h2 h3 h4 h14 h15
  refine ⟨_,v,t,seqBudget50 e ev hf,bv,?_⟩
  have ht := table53 p d w z t hz
  rw [out]
  split
  · rename_i h
    simp [ht.mpr h]
  · rename_i h
    have hn := mt ht.mp h
    simp [Bool.eq_false_iff.mpr hn]

#print axioms pipeline55_spec
end Erdos78CZ16

end

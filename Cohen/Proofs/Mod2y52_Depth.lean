module

public import Mod2y51_Scale

@[expose] public section

/-! Concrete depth-three evaluator with linear register bounds. -/
namespace Erdos78CZ16
open scoped Classical

theorem depth52 (N R B f : ℕ) (hm : 68 ≤ scaleM N) (hR : 17 ≤ R)
    (hB : N ≤ B) (hf : 41*N^4 ≤ f)
    (i : List Bool) (rs : List ℕ) (m : List Bool) :
    let P := fullP (scaleK N)
    let d := fullD (scaleK N)
    let w := P - loss45 P d
    let p := explicitPrime P
    rs.length = R + 1 → RegsBound R B rs →
    rs.getD 1 0 = p → rs.getD 2 0 = w →
    rs.getD 3 0 = 1 → rs.getD 4 0 = p ^ d →
    rs.getD 14 0 = 0 → rs.getD 15 0 = d →
    ∃ (rem : ℕ) (s : List ℕ),
      evalRAMB R B progDepth3Var f i rs m = some (rem,s,m) ∧
      s.length = R + 1 ∧ (∀ j, s.getD j 0 ≤ B) ∧
      s.getD 0 0 =
        (if ∀ code < p ^ d, ∃ b < p, ∀ x < w,
          m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true
         then 1 else 0) ∧
      (∀ j, j ≥ 18 → s.getD j 0 = rs.getD j 0) := by
  intro P d w p hlen hi h1 h2 h3 h4 h14 h15
  have hp : 1 < p := (explicitPrime_spec P).1.one_lt
  have hw : w ≤ p := (Nat.sub_le P _).trans
    (Nat.lt_two_pow_self.trans (explicitPrime_spec P).2.1).le
  have hd : 3 ≤ d := by unfold d fullD scaleK; omega
  have hsq : p+p*p ≤ B := calc
    _ ≤ p^3 := by nlinarith [Nat.mul_le_mul_left (p*p) hp]
    _ ≤ p^d := Nat.pow_le_pow_right (by omega) hd
    _ ≤ N := codes51 N hm
    _ ≤ B := hB
  have hwp : w*p+p ≤ B := by
    rw [Nat.add_comm]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right p hw) _).trans hsq
  obtain ⟨rem,s,he,hl,hb,hout,keep⟩ :=
    progDepth3Var_evalRAMB_spec R B d f p w hR i rs m (by omega) hw hlen hi
      h1 h2 h3 h4 h14 h15 (by omega) hsq hwp ((resources51 N w hm hw).2.2.trans hf)
  refine ⟨rem,s,he,hl,?_,hout,keep⟩
  intro j
  by_cases hj : j < R+1
  · exact hb ⟨j,hj⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

#print axioms depth52
end Erdos78CZ16

end

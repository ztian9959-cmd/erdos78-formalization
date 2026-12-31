module

public import Mod2y62_Seed

@[expose] public section

/-! Direct seed serialization from register 14, without building the modulus. -/
namespace Erdos78CZ16

theorem seedRAM63 (k b R B f a : ℕ) (i m : List Bool) (s : List ℕ)
    (hR : 22 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h18 : s.getD 18 0 = 2*3^k+6*3^b)
    (h19 : s.getD 19 0 = a) (ha : a+(2*3^k+6*3^b) ≤ B)
    (hB : 2 ≤ B) (hf : 7*(2*3^k+6*3^b)+3 ≤ f) :
    let S := 2*3^k+6*3^b
    let z := binSeedEquiv k b (rowSeed40 (2^S) (s.getD 14 0))
    ∃ j t u, evalRAMB R B prepare60 f i s m = some (j,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ l, l < 18 ∨ 22 < l → t.getD l 0 = s.getD l 0) ∧
      MemBinField u (a+6*3^b) k z.1 ∧ Triple62 u a b z.2 ∧
      ∀ l, l < a ∨ a+S ≤ l → u.getD l false = m.getD l false := by
  intro S z
  let v := s.getD 14 0
  have hv : v ≤ B := hr ⟨14,by omega⟩
  have e1 := evalRAMB_mul (d:=20) (a:=14) (b:=3) (f:=f-2+1) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hr
  rw [h3,mul_one] at e1
  have b1 := regsBound_set hr 20 v hv
  have e2 := evalRAMB_const (d:=21) (a:=2) (f:=f-2) (i:=i) (m:=m) (by omega) b1
  have b2 := regsBound_set b1 21 2 hB
  have keep (j : ℕ) (hj : j ≠ 20) (hj1 : j ≠ 21) :
      ((s.set 20 v).set 21 2).getD j 0 = s.getD j 0 := by
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm hj1),getD_set_ne_of_ne _ _ _ _ (Ne.symm hj)]
  obtain ⟨j,t,u,e,l,bnd,_,_,kt,bits,out⟩ := bits59_spec R B (f-2) a S v i m _ hR
    (by simp [hl]) b2 ((keep 3 (by decide) (by decide)).trans h3)
    ((keep 18 (by decide) (by decide)).trans h18)
    ((keep 19 (by decide) (by decide)).trans h19)
    (by rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by omega)])
    (by rw [getD_set_eq_of_lt _ _ _ (by simp [hl]; omega)]) ha (by unfold S; omega)
  have run := evalRAMB_seq e1 (evalRAMB_seq e2 e)
  rw [show f-2+1+1 = f by omega] at run
  obtain ⟨left,right⟩ := seed62 u a k b v bits
  refine ⟨j,t,u,run,l,bnd,?_,left,right,out⟩
  intro q hq
  exact (kt q (by omega) (by omega) (by omega) (by omega)).trans (keep q (by omega) (by omega))

#print axioms seedRAM63
end Erdos78CZ16

end

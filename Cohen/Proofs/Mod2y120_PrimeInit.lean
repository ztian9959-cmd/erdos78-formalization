module

public import Mod2y119_OuterInit

@[expose] public section

/-! Produce the least prime above 2^P and initialize the table loop. -/
namespace Erdos78CZ16

def primeInit120 : RAMProg :=
  .seq (progPow 1 5 14 3) (.seq (progAdd 1 1 3)
    (.seq (progNextPrime 1 4 14 6 3) outerInit119))

def primeFuel120 (B : ℕ) := (4*B+2)+(1+((16*B+8)*(B+1)+4+(4*B+5)))

theorem primeInit120_spec {R N B : ℕ} (s : List ℕ) (i m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 15 ≤ R) (cap : N ≤ B)
    (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (two : s.getD 5 0 = 2)
    (arg : s.getD 14 0 = fullP (scaleK N))
    (cnt : s.getD 2 0 = count57 (scaleK N))
    (depth : s.getD 15 0 = fullD (scaleK N)) :
    ∃ f t, evalRAMB R B primeInit120 (primeFuel120 B) i s m = some (f,t,m) ∧
      outer117 R (scaleK N) t ∧ RegsBound R B t ∧
      t.getD 14 0 = size57 (scaleK N) ∧ t.getD 3 0 = 1 ∧
      ∀ j, 6 < j → j ≠ 14 → t.getD j 0 = s.getD j 0 := by
  let P := fullP (scaleK N)
  let p := explicitPrime P
  have hp : 1 < p := (explicitPrime_spec P).1.one_lt
  have lt : 2^P < p := (explicitPrime_spec P).2.1
  have bound : 2*2^P ≤ B := calc
    _ ≤ p*p := Nat.mul_le_mul hp lt.le
    _ = p^2 := (pow_two p).symm
    _ ≤ p^(fullD (scaleK N)) := Nat.pow_le_pow_right (by omega) (by unfold fullD scaleK; omega)
    _ ≤ B := (codes51 N hm).trans cap
  have small : 2^P ≤ B := by omega
  have exp : P ≤ B := Nat.lt_two_pow_self.le.trans small
  obtain ⟨_,u,e1,_,lu,bu,pu,_,ku⟩ := progPow_spec R B 1 5 14 3
    (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j => j ≠ 1 ∧ j ≠ 14) (by simp) (by simp) 2 P (4*B+2) i s m hl hb
    (fun j hj => (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans small)
    two arg one (by omega)
  have ou := (ku 3 (by decide)).trans one
  have e2 := evalRAMB_add (d:=1) (a:=1) (b:=3) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) bu
  rw [pu,ou] at e2
  let v := u.set 1 (2^P+1)
  have lv : v.length = R+1 := by simp [v,lu]
  have bv : RegsBound R B v := regsBound_set bu 1 _ (by have := Nat.two_pow_pos P; omega)
  have kv (j : ℕ) (a : j ≠ 1) (b : j ≠ 14) : v.getD j 0 = s.getD j 0 :=
    (getD_set_ne_of_ne u 1 j _ (by omega)).trans (ku j ⟨a,b⟩)
  obtain ⟨_,w,e3,lw,bw,pw,kw⟩ := progNextPrime_spec R B 1 4 14 6 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j => j ≠ 1 ∧ j ≠ 4 ∧ j ≠ 14 ∧ j ≠ 6)
    (by simp) (by simp) (by simp) (by simp)
    P ((16*B+8)*(B+1)+4) i v m lv bv bound
    (getD_set_eq_of_lt _ _ _ (by omega)) ((kv 3 (by decide) (by decide)).trans one)
    (by gcongr)
  obtain ⟨_,t,e4,out,bt,sz,ot,kt⟩ := outerInit119_spec w i m hm hr cap lw bw pw
    ((kw 2 (by decide)).trans ((kv 2 (by decide) (by decide)).trans cnt))
    ((kw 15 (by decide)).trans ((kv 15 (by decide) (by decide)).trans depth))
  refine ⟨_,t,seq50 e1 (seq50 e2 (seq50 e3 e4)),out,bt,sz,ot,?_⟩
  intro j hj ne
  exact (kt j (by omega) (by omega) ne).trans
    ((kw j ⟨by omega,by omega,ne,by omega⟩).trans (kv j (by omega) ne))

#print axioms primeInit120_spec
end Erdos78CZ16

end

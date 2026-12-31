module

public import Mod2y121_CountInit

@[expose] public section

/-! Initialize the outer table from the scale and its ternary power. -/
namespace Erdos78CZ16

def depthInit122 : RAMProg :=
  .seq (progConst 15 40000) (
    .seq (progMul 15 15 7) (
    .seq (progConst 14 200000) (
    .seq (progMul 14 14 7) (
    .seq (progMul 14 14 8) (
    .seq (progConst 3 1) (
    .seq (progConst 5 2) (countInit121)))))))

theorem depthInit122_spec {R N B : ℕ} (s : List ℕ) (i m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 15 ≤ R) (cap : N ≤ B)
    (hl : s.length = R+1) (hb : RegsBound R B s)
    (scale : s.getD 7 0 = scaleK N) (dx : s.getD 8 0 = outerDx (scaleK N)) :
    ∃ f t, evalRAMB R B depthInit122 (6*B+17+primeFuel120 B) i s m = some (f,t,m) ∧
      outer117 R (scaleK N) t ∧ RegsBound R B t ∧
      t.getD 14 0 = size57 (scaleK N) ∧ t.getD 3 0 = 1 ∧
      ∀ j, 6 < j → j ≠ 14 → j ≠ 15 → t.getD j 0 = s.getD j 0 := by
  let k := scaleK N
  have hk : 210 ≤ k := scaleK_ge_210 hm
  have pb : 200000*k*outerDx k ≤ B :=
    Nat.lt_two_pow_self.le.trans ((explicitPrime_spec (fullP k)).2.1.le.trans
      ((scale_params_lt_N hm).2.2.2.1.le.trans cap))
  have mid : 200000*k ≤ B :=
    (Nat.le_mul_of_pos_right _ (show 0 < outerDx k from Nat.pow_pos (by decide))).trans pb
  have db : 40000*k ≤ B := by omega
  have reg (j : ℕ) (h : j ≤ 15) : j < R+1 := by omega
  have e1 := evalRAMB_const (a:=40000) (f:=0) (i:=i) (m:=m)
    (reg 15 (by decide)) hb
  let s1 := s.set 15 (40000)
  have b1 : RegsBound R B s1 := regsBound_set hb 15 _ (by omega)
  have e2 := evalRAMB_mul (f:=0) (i:=i) (m:=m)
    (reg 15 (by decide)) (reg 15 (by decide)) (reg 7 (by decide)) b1
  have a2 : s1.getD 15 0 = 40000 := getD_set_eq_of_lt _ _ _ (by simp [hl]; omega)
  have x2 : s1.getD 7 0 = k := by simp (disch := decide) only [s1,getD_set_ne_of_ne]; exact scale
  rw [a2,x2] at e2
  let s2 := s1.set 15 (40000*k)
  have b2 : RegsBound R B s2 := regsBound_set b1 15 _ db
  have e3 := evalRAMB_const (a:=200000) (f:=0) (i:=i) (m:=m)
    (reg 14 (by decide)) b2
  let s3 := s2.set 14 (200000)
  have b3 : RegsBound R B s3 := regsBound_set b2 14 _ (by omega)
  have e4 := evalRAMB_mul (f:=0) (i:=i) (m:=m)
    (reg 14 (by decide)) (reg 14 (by decide)) (reg 7 (by decide)) b3
  have a4 : s3.getD 14 0 = 200000 := getD_set_eq_of_lt _ _ _ (by simp [s1,s2,hl]; omega)
  have x4 : s3.getD 7 0 = k := by simp (disch := decide) only [s1,s2,s3,getD_set_ne_of_ne]; exact scale
  rw [a4,x4] at e4
  let s4 := s3.set 14 (200000*k)
  have b4 : RegsBound R B s4 := regsBound_set b3 14 _ mid
  have e5 := evalRAMB_mul (f:=0) (i:=i) (m:=m)
    (reg 14 (by decide)) (reg 14 (by decide)) (reg 8 (by decide)) b4
  have a5 : s4.getD 14 0 = 200000*k := getD_set_eq_of_lt _ _ _ (by simp [s1,s2,s3,hl]; omega)
  have x5 : s4.getD 8 0 = outerDx k := by simp (disch := decide) only [s1,s2,s3,s4,getD_set_ne_of_ne]; exact dx
  rw [a5,x5] at e5
  let s5 := s4.set 14 (200000*k*outerDx k)
  have b5 : RegsBound R B s5 := regsBound_set b4 14 _ pb
  have e6 := evalRAMB_const (a:=1) (f:=0) (i:=i) (m:=m)
    (reg 3 (by decide)) b5
  let s6 := s5.set 3 (1)
  have b6 : RegsBound R B s6 := regsBound_set b5 3 _ (by omega)
  have e7 := evalRAMB_const (a:=2) (f:=0) (i:=i) (m:=m)
    (reg 5 (by decide)) b6
  let s7 := s6.set 5 (2)
  have b7 : RegsBound R B s7 := regsBound_set b6 5 _ (by omega)
  have l7 : s7.length = R+1 := by simp [s7,s6,s5,s4,s3,s2,s1,hl]
  obtain ⟨_,t,e8,out,bt,sz,ot,kt⟩ := countInit121_spec s7 i m hm hr cap l7 b7
    (by simp (disch := first | decide | simp [s6,s5,s4,s3,s2,s1,hl]; omega) only [s7,s6,s5,s4,s3,s2,s1,getD_set_ne_of_ne,getD_set_eq_of_lt])
    (getD_set_eq_of_lt s6 5 _ (by simp [s6,s5,s4,s3,s2,s1,hl]; omega))
    (by simp (disch := first | decide | simp [s6,s5,s4,s3,s2,s1,hl]; omega) only [s7,s6,s5,s4,s3,s2,s1,getD_set_ne_of_ne,getD_set_eq_of_lt,fullP,k])
    (by simp (disch := first | decide | simp [s6,s5,s4,s3,s2,s1,hl]; omega) only [s7,s6,s5,s4,s3,s2,s1,getD_set_ne_of_ne,getD_set_eq_of_lt,fullD,k])
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 e8)))))) (by omega),
    out,bt,sz,ot,?_⟩
  intro j hj a b
  rw [kt j hj a]
  simp [s7,s6,s5,s4,s3,s2,s1,Ne.symm a,Ne.symm b,show 3 ≠ j by omega,show 5 ≠ j by omega]

#print axioms depthInit122_spec
end Erdos78CZ16

end

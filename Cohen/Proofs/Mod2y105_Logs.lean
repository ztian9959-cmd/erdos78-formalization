module

public import Mod2y104_Packed

@[expose] public section

/-! Compute both design parameters using the power already returned by the second logarithm. -/
namespace Erdos78CZ16

def logs105 : RAMProg :=
  .seq (progClog 6 7 21 5 8 3)
    (.seq (progAdd 6 6 3) (.seq (progDiv 6 6 21)
      (.seq (progClog 9 10 22 6 8 3) (.seq (progAdd 6 10 10) (progPow 7 21 6 3)))))

def keep105 (j : ℕ) := j < 6 ∨ 10 < j

theorem logs105_spec {R B : ℕ} (L : ℕ) (s : List ℕ) (i m : List Bool)
    (hr : 22 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (cap : designSize L ≤ B)
    (one : s.getD 3 0 = 1) (two : s.getD 21 0 = 2)
    (three : s.getD 22 0 = 3) (arg : s.getD 5 0 = 2*L) :
    ∃ f t, evalRAMB R B logs105 (16*B+15) i s m = some (f,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      t.getD 10 0 = 3^designIndex L ∧ t.getD 7 0 = designSize L ∧
      ∀ j, keep105 j → t.getD j 0 = s.getD j 0 := by
  let u := Nat.clog 2 (2*L)
  let v := (u+1)/2
  let d := 3^designIndex L
  have eq : Nat.clog 3 v = designIndex L := (designIndex_eq_clog L).symm
  have hu : u ≤ 2*d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (design_lower L)
  have hd : 2*d < designSize L := Nat.lt_two_pow_self
  have hp : 2^u ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans cap
  have hd' : Nat.clog 3 v < 3^Nat.clog 3 v := Nat.lt_pow_self (by decide)
  have hp' : 3^Nat.clog 3 v ≤ B := by rw [eq]; change d ≤ B; omega
  have reg (j : ℕ) (hj : j ≤ 22) : j < R+1 := by omega
  obtain ⟨_,s1,e1,_,l1,b1,r1,_,k1⟩ := progClog_spec R B 6 7 21 5 8 3
    (reg 6 (by decide)) (reg 7 (by decide)) (reg 21 (by decide)) (reg 5 (by decide)) (reg 8 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    keep105 (by unfold keep105; decide) (by unfold keep105; decide) (by unfold keep105; decide) 2 (2*L) (6*B+5) (by decide) i s m hl hb
    (show u ≤ B by omega) hp two arg one (by change 6*u+5 ≤ _; omega)
  have o1 := (k1 3 (by unfold keep105; decide)).trans one
  have t1 := (k1 21 (by unfold keep105; decide)).trans two
  have e2 := evalRAMB_add (f:=0) (i:=i) (m:=m) (reg 6 (by decide)) (reg 6 (by decide)) (reg 3 (by decide)) b1
  rw [r1,o1] at e2
  let s2 := s1.set 6 (u+1)
  have b2 : RegsBound R B s2 := regsBound_set b1 6 (u+1) (by omega)
  have e3 := evalRAMB_div (f:=0) (i:=i) (m:=m) (reg 6 (by decide)) (reg 6 (by decide)) (reg 21 (by decide)) b2
  unfold s2 at e3
  rw [getD_set_eq_of_lt _ _ _ (by omega), getD_set_ne_of_ne _ _ _ _ (by decide),t1] at e3
  let s3 := s2.set 6 v
  have b3 : RegsBound R B s3 := regsBound_set b2 6 v ((Nat.div_le_self _ _).trans (by omega))
  have l3 : s3.length = R+1 := by simp [s3,s2,l1]
  have k3 (j : ℕ) (hj : keep105 j) : s3.getD j 0 = s.getD j 0 := by
    have ne : 6 ≠ j := by unfold keep105 at hj; omega
    unfold s3 s2
    rw [getD_set_ne_of_ne _ _ _ _ ne,getD_set_ne_of_ne _ _ _ _ ne,k1 j hj]
  obtain ⟨_,s4,e4,_,l4,b4,_,p4,k4⟩ := progClog_spec R B 9 10 22 6 8 3
    (reg 9 (by decide)) (reg 10 (by decide)) (reg 22 (by decide)) (reg 6 (by decide)) (reg 8 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    keep105 (by unfold keep105; decide) (by unfold keep105; decide) (by unfold keep105; decide) 3 v (6*B+5) (by decide) i s3 m l3 b3
    (by omega) hp' ((k3 22 (by unfold keep105; decide)).trans three)
    (getD_set_eq_of_lt s2 6 v (by simp [s2,l1]; omega))
    ((k3 3 (by unfold keep105; decide)).trans one) (by omega)
  rw [eq] at p4
  have e5 := evalRAMB_add (f:=0) (i:=i) (m:=m) (reg 6 (by decide)) (reg 10 (by decide)) (reg 10 (by decide)) b4
  rw [p4,← two_mul] at e5
  let s5 := s4.set 6 (2*d)
  have l5 : s5.length = R+1 := by simp [s5,l4]
  have b5 : RegsBound R B s5 := regsBound_set b4 6 (2*d) (by omega)
  have k5 (j : ℕ) (hj : keep105 j) : s5.getD j 0 = s.getD j 0 := by
    unfold s5
    rw [getD_set_ne_of_ne _ _ _ _ (by unfold keep105 at hj; omega),k4 j hj,k3 j hj]
  obtain ⟨_,t,e6,_,lt,bt,pt,_,kt⟩ := progPow_spec R B 7 21 6 3
    (reg 7 (by decide)) (reg 21 (by decide)) (reg 6 (by decide)) (reg 3 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 7 ∧ j ≠ 6) (by simp) (by simp) 2 (2*d) (4*B+2) i s5 m l5 b5
    (fun j hj => (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans cap)
    ((k5 21 (by unfold keep105; decide)).trans two)
    (getD_set_eq_of_lt _ _ _ (by omega)) ((k5 3 (by unfold keep105; decide)).trans one) (by omega)
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))) (by omega),
    lt,bt,?_,pt,?_⟩
  · rw [kt 10 (by decide)]
    exact (getD_set_ne_of_ne s4 6 10 _ (by decide)).trans p4
  · intro j hj
    exact (kt j (by unfold keep105 at hj; omega)).trans (k5 j hj)

#print axioms logs105_spec
end Erdos78CZ16

end

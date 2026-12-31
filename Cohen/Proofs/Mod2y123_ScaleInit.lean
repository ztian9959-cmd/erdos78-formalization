module

public import Mod2y122_DepthInit

@[expose] public section

/-! Uniform scale computation, including empty and singleton inputs. -/
namespace Erdos78CZ16

private theorem logBound123 (b n : ℕ) (hb : 1 < b) :
    Nat.clog b n ≤ n ∧ b ^ Nat.clog b n ≤ b*n+1 := by
  by_cases h : 1 < n
  · have lt := Nat.pow_pred_clog_lt_self b h
    have pos := Nat.clog_pos hb h
    constructor
    · have := (Nat.lt_pow_self (n := (Nat.clog b n).pred) hb).trans lt
      rw [Nat.pred_eq_sub_one] at this
      omega
    · calc
        _ = b * b^(Nat.clog b n).pred := by
          conv => lhs; rw [← Nat.succ_pred_eq_of_pos pos, pow_succ']
        _ ≤ b*n := Nat.mul_le_mul_left _ lt.le
        _ ≤ _ := by omega
  · interval_cases n <;> simp

def scaleInit123 : RAMProg :=
  .seq (progClog 11 8 5 10 7 3) (.seq (progClog 12 8 5 11 7 3)
    (.seq (progClog 13 8 6 12 7 3) (.seq (progMul 7 6 13)
      (.seq (progConst 11 7) (progAdd 7 7 11)))))

theorem scaleInit123_spec {R N B : ℕ} (s : List ℕ) (i m : List Bool)
    (hr : 15 ≤ R) (cap : 3*N+7 ≤ B) (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (two : s.getD 5 0 = 2) (three : s.getD 6 0 = 3)
    (arg : s.getD 10 0 = N) :
    ∃ f t, evalRAMB R B scaleInit123 (18*B+18) i s m = some (f,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 7 0 = scaleK N ∧
      t.getD 8 0 = outerDx (scaleK N) ∧ t.getD 13 0 = scaleM N ∧
      t.getD 9 0 = s.getD 9 0 ∧ t.getD 10 0 = N := by
  let x := Nat.clog 2 N
  let y := Nat.clog 2 x
  have reg (j : ℕ) (h : j ≤ 15) : j < R+1 := by omega
  obtain ⟨h1,p1⟩ := logBound123 2 N (by decide)
  obtain ⟨_,s1,e1,_,l1,b1,r1,pow1,k1⟩ := progClog_spec R B 11 8 5 10 7 3
    (reg 11 (by decide)) (reg 8 (by decide)) (reg 5 (by decide)) (reg 10 (by decide)) (reg 7 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 11 ∧ j ≠ 8 ∧ j ≠ 7) (by simp) (by simp) (by simp)
    2 N (6*B+5) (by decide) i s m hl hb
    (by omega) (by omega) two
    arg one (by omega)
  obtain ⟨h2,p2⟩ := logBound123 2 x (by decide)
  obtain ⟨_,s2,e2,_,l2,b2,r2,pow2,k2⟩ := progClog_spec R B 12 8 5 11 7 3
    (reg 12 (by decide)) (reg 8 (by decide)) (reg 5 (by decide)) (reg 11 (by decide)) (reg 7 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 12 ∧ j ≠ 8 ∧ j ≠ 7) (by simp) (by simp) (by simp)
    2 x (6*B+5) (by decide) i s1 m l1 b1
    (by omega) (by omega) ((k1 5 (by decide)).trans two)
    r1 ((k1 3 (by decide)).trans one) (by omega)
  obtain ⟨h3,p3⟩ := logBound123 3 y (by decide)
  obtain ⟨_,s3,e3,_,l3,b3,r3,pow3,k3⟩ := progClog_spec R B 13 8 6 12 7 3
    (reg 13 (by decide)) (reg 8 (by decide)) (reg 6 (by decide)) (reg 12 (by decide)) (reg 7 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 13 ∧ j ≠ 8 ∧ j ≠ 7) (by simp) (by simp) (by simp)
    3 y (6*B+5) (by decide) i s2 m l2 b2
    (by omega) (by omega) ((k2 6 (by decide)).trans ((k1 6 (by decide)).trans three))
    r2 ((k2 3 (by decide)).trans ((k1 3 (by decide)).trans one)) (by omega)
  have e4 := evalRAMB_mul (f:=0) (i:=i) (m:=m) (reg 7 (by decide)) (reg 6 (by decide)) (reg 13 (by decide)) b3
  rw [k3 6 (by decide),k2 6 (by decide),k1 6 (by decide),three,r3] at e4
  let u := s3.set 7 (3*Nat.clog 3 y)
  have bu : RegsBound R B u := regsBound_set b3 7 _ (by omega)
  have e5 := evalRAMB_const (a:=7) (f:=0) (i:=i) (m:=m) (reg 11 (by decide)) bu
  let v := u.set 11 7
  have bv : RegsBound R B v := regsBound_set bu 11 _ (by omega)
  have e6 := evalRAMB_add (f:=0) (i:=i) (m:=m) (reg 7 (by decide)) (reg 7 (by decide)) (reg 11 (by decide)) bv
  have a7 : v.getD 7 0 = 3*Nat.clog 3 y :=
    (getD_set_ne_of_ne u 11 7 _ (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega))
  have a11 : v.getD 11 0 = 7 := getD_set_eq_of_lt u 11 _ (by simp [u,l3]; omega)
  rw [a7,a11] at e6
  have bound : 3*Nat.clog 3 y+7 ≤ B := by omega
  refine ⟨_,v.set 7 (scaleK N),seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))) (by omega),
    by simp [v,u,l3],regsBound_set bv 7 _ bound,
    getD_set_eq_of_lt v 7 _ (by simp [v,u,l3]; omega),?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [v,u,getD_set_ne_of_ne]
  · rw [pow3,outerDx,show (scaleK N-7)/3 = scaleM N by unfold scaleK; omega]
    rfl
  · exact r3
  · rw [k3 9 (by decide),k2 9 (by decide),k1 9 (by decide)]
  · rw [k3 10 (by decide),k2 10 (by decide),k1 10 (by decide),arg]

#print axioms scaleInit123_spec
end Erdos78CZ16

end

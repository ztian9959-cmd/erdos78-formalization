module

public import Mod2y117_Pipeline

@[expose] public section

/-! Initialize the outer loop from the prime, count and depth. -/
namespace Erdos78CZ16

-- Use the future row counter as the destructive exponent register.
def outerInit119 : RAMProg :=
  .seq (progConst 3 1) (.seq (progMul 14 15 3)
    (.seq (progPow 4 1 14 3) (progMul 14 2 1)))

theorem outerInit119_spec {R N B : ℕ} (s : List ℕ) (i m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 15 ≤ R) (cap : N ≤ B)
    (hl : s.length = R+1) (hb : RegsBound R B s)
    (prime : s.getD 1 0 = explicitPrime (fullP (scaleK N)))
    (cnt : s.getD 2 0 = count57 (scaleK N))
    (depth : s.getD 15 0 = fullD (scaleK N)) :
    ∃ f t, evalRAMB R B outerInit119 (4*B+5) i s m = some (f,t,m) ∧
      outer117 R (scaleK N) t ∧ RegsBound R B t ∧
      t.getD 14 0 = size57 (scaleK N) ∧ t.getD 3 0 = 1 ∧
      ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 14 → t.getD j 0 = s.getD j 0 := by
  let k := scaleK N
  let p := explicitPrime (fullP k)
  let d := fullD k
  have hp : 1 < p := (explicitPrime_spec _).1.one_lt
  have powB : p^d ≤ B := (codes51 N hm).trans cap
  have hd : d ≤ B := (Nat.lt_pow_self hp).le.trans powB
  have hsize : size57 k ≤ B :=
    (Nat.mul_le_mul_right p (Nat.sub_le (fullP k) (loss45 (fullP k) d))).trans
      ((scale_params_lt_N hm).2.2.2.2.1.le.trans cap)
  have e1 := evalRAMB_const (d:=3) (a:=1) (f:=0) (i:=i) (m:=m) (by omega) hb
  let u := s.set 3 1
  have bu : RegsBound R B u := regsBound_set hb 3 1 (by
    have : p ≤ B := (scale_params_lt_N hm).2.2.2.1.le.trans cap
    omega)
  have e2 := evalRAMB_mul (d:=14) (a:=15) (b:=3) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) bu
  have one : u.getD 3 0 = 1 := getD_set_eq_of_lt _ _ _ (by omega)
  have du : u.getD 15 0 = d := (getD_set_ne_of_ne s 3 15 _ (by decide)).trans depth
  rw [du,one,mul_one] at e2
  let v := u.set 14 d
  have lv : v.length = R+1 := by simp [v,u,hl]
  have bv : RegsBound R B v := regsBound_set bu 14 d hd
  have kv (j : ℕ) (a : j ≠ 3) (b : j ≠ 14) : v.getD j 0 = s.getD j 0 := by
    simp [v,u,Ne.symm a,Ne.symm b]
  obtain ⟨_,w,e3,_,lw,bw,pw,_,kw⟩ := progPow_spec R B 4 1 14 3
    (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j => j ≠ 4 ∧ j ≠ 14) (by simp) (by simp) p d (4*B+2) i v m lv bv
    (fun j hj => (Nat.pow_le_pow_right (by omega : 0 < p) hj).trans powB)
    ((kv 1 (by decide) (by decide)).trans prime)
    (getD_set_eq_of_lt u 14 d (by simp [u,hl]; omega))
    ((getD_set_ne_of_ne u 14 3 _ (by decide)).trans one) (by omega)
  have keep (j : ℕ) (a : j ≠ 3) (b : j ≠ 4) (c : j ≠ 14) :
      w.getD j 0 = s.getD j 0 := (kw j ⟨b,c⟩).trans (kv j a c)
  have wp : w.getD 1 0 = p := (keep 1 (by decide) (by decide) (by decide)).trans prime
  have wc : w.getD 2 0 = count57 k := (keep 2 (by decide) (by decide) (by decide)).trans cnt
  have e4 := evalRAMB_mul (d:=14) (a:=2) (b:=1) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) bw
  rw [wc,wp] at e4
  refine ⟨_,w.set 14 (size57 k),seqBudget50 e1 (seq50 e2 (seq50 e3 e4)) (by omega),
    ⟨by simp [lw],?_,?_,?_,?_⟩,regsBound_set bw 14 _ hsize,
    getD_set_eq_of_lt _ _ _ (by omega),?_,?_⟩
  · exact (getD_set_ne_of_ne _ _ _ _ (by decide)).trans wp
  · exact (getD_set_ne_of_ne _ _ _ _ (by decide)).trans wc
  · exact (getD_set_ne_of_ne _ _ _ _ (by decide)).trans pw
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),keep 15 (by decide) (by decide) (by decide),depth]
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),kw 3 (by decide)]
    exact (getD_set_ne_of_ne u 14 3 _ (by decide)).trans one
  · intro j a b c
    rw [getD_set_ne_of_ne _ _ _ _ (by omega),keep j a b c]

#print axioms outerInit119_spec
end Erdos78CZ16

end

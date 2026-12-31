module

public import Mod2y120_PrimeInit

@[expose] public section

/-! Compute the row count before the destructive prime search. -/
namespace Erdos78CZ16

def countInit121 : RAMProg :=
  .seq (progAdd 1 14 5) (.seq (progMul 1 1 15) (.seq (progConst 4 3)
    (.seq (progAdd 1 1 4) (.seq (progClog 2 4 5 1 6 3)
      (.seq (progSub 2 14 2) primeInit120)))))

private theorem bounds121 (P l n B a : ℕ)
    (room : a+(P+3)*(32*2^l+1) ≤ n/65536) (nb : n ≤ B) :
    P+3 ≤ B ∧ 2^l ≤ B := by
  have ha : P+3 ≤ (P+3)*(32*2^l+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 32*2^l+1 ≤ (P+3)*(32*2^l+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

theorem countInit121_spec {R N B : ℕ} (s : List ℕ) (i m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 15 ≤ R) (cap : N ≤ B)
    (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (two : s.getD 5 0 = 2)
    (arg : s.getD 14 0 = fullP (scaleK N))
    (depth : s.getD 15 0 = fullD (scaleK N)) :
    ∃ f t, evalRAMB R B countInit121 (6*B+10+primeFuel120 B) i s m = some (f,t,m) ∧
      outer117 R (scaleK N) t ∧ RegsBound R B t ∧
      t.getD 14 0 = size57 (scaleK N) ∧ t.getD 3 0 = 1 ∧
      ∀ j, 6 < j → j ≠ 14 → t.getD j 0 = s.getD j 0 := by
  let k := scaleK N
  let P := fullP k
  let d := fullD k
  let n := outerN k
  let x := (P+2)*d+3
  let l := Nat.clog 2 x
  have room : Nat.clog 2 (n+1)+(P+3)*(32*2^l+1) ≤ n/65536 :=
    (full_params_ok k (scaleK_ge_210 hm)).2.2.2.2.2.2
  have hn : n ≤ n^40 := (pow_one n).symm.le.trans
    (Nat.pow_le_pow_right (by unfold n outerN; positivity) (by decide))
  have nb : n ≤ B := hn.trans ((scale_params_lt_N hm).2.2.1.le.trans cap)
  obtain ⟨pB,powB⟩ := bounds121 P l n B _ room nb
  have lb : l ≤ B := Nat.lt_two_pow_self.le.trans powB
  have xb : x ≤ B := (Nat.le_pow_clog (by decide : 1 < 2) x).trans powB
  have reg (j : ℕ) (h : j ≤ 15) : j < R+1 := by omega
  have e1 := evalRAMB_add (f:=0) (i:=i) (m:=m) (reg 1 (by decide)) (reg 14 (by decide)) (reg 5 (by decide)) hb
  rw [arg,two] at e1
  let u := s.set 1 (P+2)
  have bu : RegsBound R B u := regsBound_set hb 1 _ (by omega)
  have e2 := evalRAMB_mul (f:=0) (i:=i) (m:=m) (reg 1 (by decide)) (reg 1 (by decide)) (reg 15 (by decide)) bu
  have du : u.getD 15 0 = d := (getD_set_ne_of_ne s 1 15 _ (by decide)).trans depth
  have au : u.getD 1 0 = P+2 := getD_set_eq_of_lt _ _ _ (by omega)
  rw [au,du] at e2
  let v := u.set 1 ((P+2)*d)
  have bv : RegsBound R B v := regsBound_set bu 1 _ (by unfold x at xb; omega)
  have e3 := evalRAMB_const (a:=3) (f:=0) (i:=i) (m:=m) (reg 4 (by decide)) bv
  let w := v.set 4 3
  have bw : RegsBound R B w := regsBound_set bv 4 _ (by omega)
  have e4 := evalRAMB_add (f:=0) (i:=i) (m:=m) (reg 1 (by decide)) (reg 1 (by decide)) (reg 4 (by decide)) bw
  have aw : w.getD 1 0 = (P+2)*d := (getD_set_ne_of_ne v 4 1 _ (by decide)).trans
    (getD_set_eq_of_lt u 1 _ (by simp [u,hl]; omega))
  have cw : w.getD 4 0 = 3 := getD_set_eq_of_lt v 4 _ (by simp [v,u,hl]; omega)
  rw [aw,cw] at e4
  let z := w.set 1 x
  have bz : RegsBound R B z := regsBound_set bw 1 _ xb
  have lz : z.length = R+1 := by simp [z,w,v,u,hl]
  have kz (j : ℕ) (a : j ≠ 1) (b : j ≠ 4) : z.getD j 0 = s.getD j 0 := by
    simp [z,w,v,u,Ne.symm a,Ne.symm b]
  obtain ⟨_,q,e5,_,lq,bq,rq,_,kq⟩ := progClog_spec R B 2 4 5 1 6 3
    (reg 2 (by decide)) (reg 4 (by decide)) (reg 5 (by decide)) (reg 1 (by decide)) (reg 6 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 6) (by simp) (by simp) (by simp)
    2 x (6*B+5) (by decide) i z m lz bz lb powB
    ((kz 5 (by decide) (by decide)).trans two)
    (getD_set_eq_of_lt w 1 _ (by simp [w,v,u,hl]; omega))
    ((kz 3 (by decide) (by decide)).trans one) (by change 6*l+5 ≤ _; omega)
  have e6 := evalRAMB_sub (f:=0) (i:=i) (m:=m) (reg 2 (by decide)) (reg 14 (by decide)) (reg 2 (by decide)) bq
  have aq : q.getD 14 0 = P := (kq 14 (by decide)).trans ((kz 14 (by decide) (by decide)).trans arg)
  rw [aq,rq] at e6
  let y := q.set 2 (P-l)
  have by' : RegsBound R B y := regsBound_set bq 2 _ (by omega)
  have ky (j : ℕ) (a : j ≠ 1) (b : j ≠ 2) (c : j ≠ 4) (e : j ≠ 6) :
      y.getD j 0 = s.getD j 0 :=
    (getD_set_ne_of_ne q 2 j _ (by omega)).trans ((kq j ⟨b,c,e⟩).trans (kz j a c))
  obtain ⟨_,t,e7,out,bt,sz,ot,kt⟩ := primeInit120_spec y i m hm hr cap (by simp [y,lq]) by'
    ((ky 3 (by decide) (by decide) (by decide) (by decide)).trans one)
    ((ky 5 (by decide) (by decide) (by decide) (by decide)).trans two)
    ((ky 14 (by decide) (by decide) (by decide) (by decide)).trans arg)
    (getD_set_eq_of_lt q 2 (P-l) (by omega))
    ((ky 15 (by decide) (by decide) (by decide) (by decide)).trans depth)
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 e7))))) (by omega),
    out,bt,sz,ot,?_⟩
  intro j hj ne
  exact (kt j hj ne).trans (ky j (by omega) (by omega) (by omega) (by omega))

#print axioms countInit121_spec
end Erdos78CZ16

end

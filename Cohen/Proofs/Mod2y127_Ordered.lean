module

public import Mod2y126_Vertices

@[expose] public section

/-! Saturating subtraction turns two failure bits and one validity bit into one guard. -/
namespace Erdos78CZ16

def ordered127 (p : RAMProg) : RAMProg :=
  .seq (progLe 0 18 16) (.seq (progSub 17 17 0)
    (.seq (progLe 0 10 18) (.seq (progSub 0 17 0) (.ite0 0 .skip p))))

def stable127 (j : ℕ) := j ≠ 0 ∧ j ≠ 17

theorem ordered127_spec {R B N u y F : ℕ} (p : RAMProg) (s : List ℕ) (i : List Bool)
    (hr : 18 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (size : s.getD 10 0 = N)
    (ok : s.getD 17 0 = if u < N then 1 else 0)
    (left : u < N → s.getD 16 0 = u) (right : s.getD 18 0 = y)
    (answer : Bool)
    (go : u < y → y < N → ∀ z : List ℕ, z.length = R+1 → RegsBound R B z →
      z.getD 16 0 = u → z.getD 18 0 = y → (∀ j, stable127 j → z.getD j 0 = s.getD j 0) →
      ∃ f t m, evalRAMB R B p F i z [] = some (f,t,m) ∧
        (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = answer) :
    ∃ f t m, evalRAMB R B (ordered127 p) (F+6) i s [] = some (f,t,m) ∧
      (∀ j, t.getD j 0 ≤ B) ∧
      decide (t.getD 0 0 ≠ 0) = if u < y ∧ y < N then answer else false := by
  have cap : 1 ≤ B := one ▸ (show s.getD 3 0 ≤ B from hb ⟨3,by omega⟩)
  have reg (j : ℕ) (h : j ≤ 18) : j < R+1 := by omega
  let x := s.getD 16 0
  let a : ℕ := if y ≤ x then 1 else 0
  let b : ℕ := (if u < N then 1 else 0) - a
  let c : ℕ := if N ≤ y then 1 else 0
  have ha : a ≤ B := by unfold a; split <;> omega
  have hb' : b ≤ B := by unfold b; split <;> omega
  have hc : c ≤ B := by unfold c; split <;> omega
  have e1 := evalRAMB_le (f:=0) (i:=i) (m:=[]) (reg 0 (by decide)) (reg 18 (by decide)) (reg 16 (by decide)) hb
  rw [right] at e1
  let q := s.set 0 a
  have bq : RegsBound R B q := regsBound_set hb 0 _ ha
  have e2 := evalRAMB_sub (f:=0) (i:=i) (m:=[]) (reg 17 (by decide)) (reg 17 (by decide)) (reg 0 (by decide)) bq
  have qa : q.getD 0 0 = a := getD_set_eq_of_lt _ _ _ (by omega)
  rw [getD_set_ne_of_ne s 0 17 a (by decide),ok,qa] at e2
  let w := q.set 17 b
  have bw : RegsBound R B w := regsBound_set bq 17 _ hb'
  have e3 := evalRAMB_le (f:=0) (i:=i) (m:=[]) (reg 0 (by decide)) (reg 10 (by decide)) (reg 18 (by decide)) bw
  have kw (j : ℕ) (h : stable127 j) : w.getD j 0 = s.getD j 0 := by
    unfold stable127 at h
    rw [getD_set_ne_of_ne q 17 j b (by omega),getD_set_ne_of_ne s 0 j a (by omega)]
  rw [kw 10 (by unfold stable127; decide),kw 18 (by unfold stable127; decide),size,right] at e3
  let r := w.set 0 c
  have br : RegsBound R B r := regsBound_set bw 0 _ hc
  have e4 := evalRAMB_sub (f:=0) (i:=i) (m:=[]) (reg 0 (by decide)) (reg 17 (by decide)) (reg 0 (by decide)) br
  have rb : r.getD 17 0 = b := (getD_set_ne_of_ne w 0 17 _ (by decide)).trans
    (getD_set_eq_of_lt q 17 _ (by simp [q,hl]; omega))
  have rc : r.getD 0 0 = c := getD_set_eq_of_lt w 0 _ (by simp [w,q,hl])
  rw [rb,rc] at e4
  let z := r.set 0 (b-c)
  have bz : RegsBound R B z := regsBound_set br 0 _ (by omega)
  have lz : z.length = R+1 := by simp [z,r,w,q,hl]
  have kz (j : ℕ) (h : stable127 j) : z.getD j 0 = s.getD j 0 := by
    rw [getD_set_ne_of_ne r 0 j _ (Ne.symm h.1),getD_set_ne_of_ne w 0 j _ (Ne.symm h.1),kw j h]
  have test : z.getD 0 0 = if u < y ∧ y < N then 1 else 0 := by
    rw [getD_set_eq_of_lt r 0 (b-c) (by simp [r,w,q,hl])]
    by_cases hu : u < N
    · have hx : x = u := left hu
      unfold b a c
      rw [hx]
      split_ifs <;> omega
    · simp [b,hu,show ¬(u < y ∧ y < N) by omega]
  by_cases good : u < y ∧ y < N
  · obtain ⟨_,t,m,e,bt,ans⟩ := go good.1 good.2 z lz bz
      ((kz 16 (by unfold stable127; decide)).trans (left (by omega)))
      ((kz 18 (by unfold stable127; decide)).trans right) kz
    have branch := evalRAMB_ite0_nz (q:=0) (g1:=.skip)
      (by rw [Nat.zero_mod,test,if_pos good]; decide) (fuel50 R B p 1 _ _ _ _ _ _ _ e)
    exact ⟨_,t,m,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 branch))) (by omega),
      bt,by rw [if_pos good]; exact ans⟩
  · rw [if_neg good] at test
    have branch := evalRAMB_ite0_zero (R:=R) (B:=B) (q:=0) (i:=i) (g2:=p) (rs:=z)
      (g1:=.skip) (m:=[]) (f:=0) (k:=0) (rs':=z) (m':=[])
      (by rw [Nat.zero_mod,test]) (by rw [evalRAMB])
    refine ⟨_,z,[],seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 branch))) (by omega),
      ?_,by rw [if_neg good,test]; decide⟩
    intro j
    by_cases hj : j < R+1
    · exact bz ⟨j,hj⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _

#print axioms ordered127_spec
end Erdos78CZ16

end

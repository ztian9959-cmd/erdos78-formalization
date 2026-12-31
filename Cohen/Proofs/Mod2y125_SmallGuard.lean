module

public import Mod2y49_RAM
public import Mod2y124_DecodeInit

@[expose] public section

/-! Dispatch on the scale before running any large-graph initialization. -/
namespace Erdos78CZ16
open BitstringEncoding Polynomial

-- The first test avoids even loading 67 when the input is very short.
def guard125 (p : RAMProg) : RAMProg :=
  .ite0 13 (progConst 0 0) (.seq (progConst 0 67)
    (.seq (progSub 0 13 0) (.ite0 0 .skip p)))

private theorem guard125_spec {R B N F : ℕ} (p : RAMProg) (s : List ℕ) (i : List Bool)
    (hr : 15 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (cap : 8*(6*N+1) ≤ B) (h : s.getD 13 0 = scaleM N)
    (Q : List ℕ → Prop) (zero : ∀ t : List ℕ, t.length = R+1 → RegsBound R B t →
      t.getD 0 0 = 0 → scaleM N < 68 → Q t)
    (large : 68 ≤ scaleM N → ∀ z : List ℕ, z.length = R+1 → RegsBound R B z →
      (∀ j, j ≠ 0 → z.getD j 0 = s.getD j 0) →
      ∃ f t m, evalRAMB R B p F i z [] = some (f,t,m) ∧ Q t) :
    ∃ f t m, evalRAMB R B (guard125 p) (F+6) i s [] = some (f,t,m) ∧ Q t := by
  have test : s.getD (13 % (R+1)) 0 = scaleM N := by rw [Nat.mod_eq_of_lt (by omega),h]
  by_cases small : scaleM N = 0
  · have e := evalRAMB_const (d:=0) (a:=0) (f:=F+4) (i:=i) (m:=[]) (by omega) hb
    exact ⟨_,_,_,evalRAMB_ite0_zero (test.trans small) e,
      zero _ (by simp [hl]) (regsBound_set hb 0 0 (by omega))
        (getD_set_eq_of_lt _ _ _ (by omega)) (by omega)⟩
  have hn : 2 ≤ N := by
    by_contra! hn
    interval_cases N <;> simp [scaleM] at small
  have e1 := evalRAMB_const (d:=0) (a:=67) (f:=0) (i:=i) (m:=[]) (by omega) hb
  let u := s.set 0 67
  have bu : RegsBound R B u := regsBound_set hb 0 67 (by omega)
  have e2 := evalRAMB_sub (d:=0) (a:=13) (b:=0) (f:=0) (i:=i) (m:=[])
    (by omega) (by omega) (by omega) bu
  have hu : u.getD 13 0 = scaleM N := (getD_set_ne_of_ne s 0 13 _ (by decide)).trans h
  have c : u.getD 0 0 = 67 := getD_set_eq_of_lt _ _ _ (by omega)
  rw [hu,c] at e2
  let z := u.set 0 (scaleM N-67)
  have lz : z.length = R+1 := by simp [z,u,hl]
  have mb : scaleM N ≤ B := h ▸ (show s.getD 13 0 ≤ B from hb ⟨13,by omega⟩)
  have bz : RegsBound R B z := regsBound_set bu 0 _ (by omega)
  have flag : z.getD 0 0 = scaleM N-67 := getD_set_eq_of_lt u 0 _ (by simp [u,hl])
  have inner : ∃ f t m, evalRAMB R B (.ite0 0 .skip p) (F+2) i z [] = some (f,t,m) ∧ Q t := by
    by_cases big : 68 ≤ scaleM N
    · obtain ⟨f,t,m,e,q⟩ := large big z lz bz (by
        intro j hj
        simp [z,u,Ne.symm hj])
      exact ⟨f,t,m,evalRAMB_ite0_nz (by rw [Nat.zero_mod,flag]; omega)
        (fuel50 R B p 1 _ _ _ _ _ _ _ e),q⟩
    · exact ⟨F+1,z,[],evalRAMB_ite0_zero (by rw [Nat.zero_mod,flag]; omega)
        (by rw [evalRAMB]),zero z lz bz (by omega) (by omega)⟩
  obtain ⟨f,t,m,e,q⟩ := inner
  have run := seqBudget50 e1 (seq50 e2 e) (F:=F+4) (by omega)
  exact ⟨_,t,m,evalRAMB_ite0_nz (by rw [test]; exact small)
    (fuel50 R B _ 1 _ _ _ _ _ _ _ run),q⟩

def dispatch125 (p : RAMProg) :=
  RAMProg.seq decodeInit124 (guard125 (.seq depthInit122 p))

noncomputable def time125 (P : Polynomial ℕ) := bootTime124 + P + 6

theorem dispatch125_spec (R : ℕ) (p : RAMProg) (P : Polynomial ℕ)
    (xs : List Bool) (u v : ℕ) (hr : 15 ≤ R) (answer : Bool) :
    let i := bitEncode (xs,u,v)
    let B := space108.eval i.length
    let N := xs.length
    (68 ≤ scaleM N → ∀ s : List ℕ, outer117 R (scaleK N) s → RegsBound R B s →
      s.getD 14 0 = size57 (scaleK N) → s.getD 3 0 = 1 →
      s.getD 7 0 = scaleK N → s.getD 8 0 = outerDx (scaleK N) →
      s.getD 13 0 = scaleM N → s.getD 9 0 = 6*N+1 → s.getD 10 0 = N →
      ∃ f t m, evalRAMB R B p (P.eval i.length) i s [] = some (f,t,m) ∧
        (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = answer) →
    ∃ f t m, run49 R (dispatch125 p) (time125 P) space108 (xs,u,v) = some (f,t,m) ∧
      (∀ j, t.getD j 0 ≤ B) ∧
      decide (t.getD 0 0 ≠ 0) = if 68 ≤ scaleM N then answer else false := by
  intro i B N next
  obtain ⟨_,s,e,l,b,k,d,a,c,n,h⟩ := decodeInit124_spec R xs u v hr
  have cap : 8*(6*N+1) ≤ B := by
    have len : i.length = 2*(3*N)+1+(bitEncode (u,v)).length := by
      change (delimit (bitEncode xs) ++ bitEncode (u,v)).length = _
      rw [List.length_append,length_delimit,bitEncode_listBool_length]
    simp only [B,space108,eval_mul,eval_ofNat,eval_X]
    omega
  let Q (t : List ℕ) := (∀ j, t.getD j 0 ≤ B) ∧
    decide (t.getD 0 0 ≠ 0) = if 68 ≤ scaleM N then answer else false
  let F := (6*B+17+primeFuel120 B)+P.eval i.length
  have branch : ∃ f t m, evalRAMB R B (guard125 (.seq depthInit122 p)) (F+6) i s [] =
      some (f,t,m) ∧ Q t := by
    apply guard125_spec _ s i hr l b cap a Q
    · intro t lt bt z small
      refine ⟨?_,by rw [z,if_neg (by omega)]; decide⟩
      intro j
      by_cases hj : j < R+1
      · exact bt ⟨j,hj⟩
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    · intro hm z lz bz keep
      obtain ⟨_,w,g,out,bw,sz,one,kw⟩ := depthInit122_spec z i [] hm hr h lz bz
        ((keep 7 (by decide)).trans k) ((keep 8 (by decide)).trans d)
      obtain ⟨_,t,m,r,bt,bit⟩ := next hm w out bw sz one
        ((kw 7 (by decide) (by decide) (by decide)).trans ((keep 7 (by decide)).trans k))
        ((kw 8 (by decide) (by decide) (by decide)).trans ((keep 8 (by decide)).trans d))
        ((kw 13 (by decide) (by decide) (by decide)).trans ((keep 13 (by decide)).trans a))
        ((kw 9 (by decide) (by decide) (by decide)).trans ((keep 9 (by decide)).trans c))
        ((kw 10 (by decide) (by decide) (by decide)).trans ((keep 10 (by decide)).trans n))
      exact ⟨_,t,m,seq50 g r,bt,by rw [if_pos hm]; exact bit⟩
  obtain ⟨_,t,m,r,q⟩ := branch
  have fuel : (23*B+26)+(F+6) = (time125 P).eval i.length := by
    simp only [F,B,primeFuel120,time125,bootTime124,eval_add,eval_mul,eval_ofNat,eval_one]
    ring
  exact ⟨_,t,m,seqBudget50 e r fuel.le,q⟩

theorem small125 (R : ℕ) (p : RAMProg) (P : Polynomial ℕ)
    (xs : List Bool) (u v : ℕ) (hr : 15 ≤ R) (hm : scaleM xs.length < 68) :
    ∃ f t m, run49 R (dispatch125 p) (time125 P) space108 (xs,u,v) = some (f,t,m) ∧
      (∀ j, t.getD j 0 ≤ space108.eval (bitEncode (xs,u,v)).length) ∧
      out49 R (dispatch125 p) (time125 P) space108 (xs,u,v) = false := by
  obtain ⟨f,t,m,e,b,h⟩ := dispatch125_spec R p P xs u v hr false
    (fun big => False.elim (Nat.not_le_of_lt hm big))
  refine ⟨f,t,m,e,b,?_⟩
  rw [out49,e]
  simpa only [ite_self] using h

#print axioms small125
#print axioms dispatch125_spec
end Erdos78CZ16

end

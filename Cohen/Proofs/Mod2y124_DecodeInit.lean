module

public import Mod2y123_ScaleInit

@[expose] public section

/-! Decode the first field from the actual initial state, retaining the next cursor. -/
namespace Erdos78CZ16
open BitstringEncoding Polynomial

def decodeInit124 : RAMProg :=
  .seq (progConst 3 1) (.seq (progConst 5 2) (.seq (progConst 6 3)
    (.seq (progDecodeDelimitLen 9 10 7 5 3) (.seq (progDiv 10 10 6) scaleInit123))))

theorem decodeInit124_spec (R : ℕ) (xs : List Bool) (u v : ℕ) (hr : 15 ≤ R) :
    let i := bitEncode (xs,u,v)
    let B := space108.eval i.length
    let N := xs.length
    ∃ f t, evalRAMB R B decodeInit124 (23*B+26) i (List.replicate (R+1) 0) [] = some (f,t,[]) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 7 0 = scaleK N ∧
      t.getD 8 0 = outerDx (scaleK N) ∧ t.getD 13 0 = scaleM N ∧
      t.getD 9 0 = 6*N+1 ∧ t.getD 10 0 = N ∧ N ≤ B := by
  intro i B N
  have len : i.length = 2*(3*N)+1+(bitEncode (u,v)).length := by
    change (delimit (bitEncode xs) ++ bitEncode (u,v)).length = _
    rw [List.length_append,length_delimit,bitEncode_listBool_length]
  have cap : 3*N+7 ≤ B := by simp only [B,space108,eval_mul,eval_ofNat,eval_X]; omega
  have pos : 2*(3*N)+1 ≤ B := by simp only [B,space108,eval_mul,eval_ofNat,eval_X]; omega
  let s := List.replicate (R+1) (0:ℕ)
  have hl : s.length = R+1 := List.length_replicate
  have hb : RegsBound R B s := by
    intro j
    rw [List.getD_replicate _ j.isLt]
    exact Nat.zero_le _
  have reg (j : ℕ) (h : j ≤ 15) : j < R+1 := by omega
  have e1 := evalRAMB_const (a:=1) (f:=0) (i:=i) (m:=[]) (reg 3 (by decide)) hb
  let s1 := s.set 3 1
  have b1 : RegsBound R B s1 := regsBound_set hb 3 _ (by omega)
  have e2 := evalRAMB_const (a:=2) (f:=0) (i:=i) (m:=[]) (reg 5 (by decide)) b1
  let s2 := s1.set 5 2
  have b2 : RegsBound R B s2 := regsBound_set b1 5 _ (by omega)
  have e3 := evalRAMB_const (a:=3) (f:=0) (i:=i) (m:=[]) (reg 6 (by decide)) b2
  let s3 := s2.set 6 3
  have b3 : RegsBound R B s3 := regsBound_set b2 6 _ (by omega)
  have l3 : s3.length = R+1 := by simp [s3,s2,s1,hl]
  have one : s3.getD 3 0 = 1 := by
    simp (disch := first | decide | omega) only [s3,s2,s1,getD_set_ne_of_ne,getD_set_eq_of_lt]
  have two : s3.getD 5 0 = 2 := (getD_set_ne_of_ne s2 6 5 _ (by decide)).trans
    (getD_set_eq_of_lt s1 5 _ (by simp [s1,hl]; omega))
  have three : s3.getD 6 0 = 3 := getD_set_eq_of_lt s2 6 _ (by simp [s2,s1,hl]; omega)
  have start : s3.getD 9 0 = 0 := by
    simp (disch := decide) only [s3,s2,s1,getD_set_ne_of_ne]
    exact List.getD_replicate _ (by omega)
  have enc : (bitEncode xs).length = 3*N := bitEncode_listBool_length xs
  obtain ⟨_,q,e4,_,lq,bq,cursor,raw,kq⟩ := progDecodeDelimitLen_spec R B 9 10 7 5 3
    (reg 9 (by decide)) (reg 10 (by decide)) (reg 7 (by decide)) (reg 5 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j => j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 7) (by simp) (by simp) (by simp)
    [] (bitEncode xs) (bitEncode (u,v)) (5*B+4) s3 [] l3 b3
    (by rw [List.length_nil,enc]; omega) start two one (by omega)
  change evalRAMB R B _ _ i _ _ = _ at e4
  rw [List.length_nil,enc] at cursor
  have e5 := evalRAMB_div (f:=0) (i:=i) (m:=[]) (reg 10 (by decide)) (reg 10 (by decide)) (reg 6 (by decide)) bq
  rw [raw,enc,kq 6 (by decide),three,show 3*N/3 = N by omega] at e5
  let z := q.set 10 N
  have bz : RegsBound R B z := regsBound_set bq 10 N (by omega)
  obtain ⟨_,t,e6,lt,bt,k,d,a,c,n⟩ := scaleInit123_spec z i [] hr cap (by simp [z,lq]) bz
    ((getD_set_ne_of_ne q 10 3 N (by decide)).trans ((kq 3 (by decide)).trans one))
    ((getD_set_ne_of_ne q 10 5 N (by decide)).trans ((kq 5 (by decide)).trans two))
    ((getD_set_ne_of_ne q 10 6 N (by decide)).trans ((kq 6 (by decide)).trans three))
    (getD_set_eq_of_lt q 10 _ (by omega))
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 e6)))) (by omega),
    lt,bt,k,d,a,?_,n,by omega⟩
  rw [c,getD_set_ne_of_ne q 10 9 N (by decide),cursor]
  omega

def boot124 := RAMProg.seq decodeInit124 depthInit122

noncomputable def bootTime124 : Polynomial ℕ :=
  let b := space108
  37*b+55+(16*b+8)*(b+1)

theorem boot124_spec (R : ℕ) (xs : List Bool) (u v : ℕ) (hr : 15 ≤ R)
    (hm : 68 ≤ scaleM xs.length) :
    let i := bitEncode (xs,u,v)
    let B := space108.eval i.length
    let N := xs.length
    ∃ f t, evalRAMB R B boot124 (bootTime124.eval i.length) i (List.replicate (R+1) 0) [] =
        some (f,t,[]) ∧ outer117 R (scaleK N) t ∧ RegsBound R B t ∧
      t.getD 14 0 = size57 (scaleK N) ∧ t.getD 3 0 = 1 ∧
      t.getD 7 0 = scaleK N ∧ t.getD 8 0 = outerDx (scaleK N) ∧
      t.getD 13 0 = scaleM N ∧ t.getD 9 0 = 6*N+1 ∧ t.getD 10 0 = N := by
  intro i B N
  obtain ⟨_,s,e,l,b,k,d,a,c,n,h⟩ := decodeInit124_spec R xs u v hr
  obtain ⟨_,t,g,out,bt,sz,one,keep⟩ := depthInit122_spec s i [] hm hr h l b k d
  have fuel : (23*B+26)+(6*B+17+primeFuel120 B) = bootTime124.eval i.length := by
    simp only [B,primeFuel120,bootTime124,eval_add,eval_mul,eval_ofNat,eval_one]
    ring
  refine ⟨_,t,seqBudget50 e g fuel.le,out,bt,sz,one,?_,?_,?_,?_,?_⟩
  · exact (keep 7 (by decide) (by decide) (by decide)).trans k
  · exact (keep 8 (by decide) (by decide) (by decide)).trans d
  · exact (keep 13 (by decide) (by decide) (by decide)).trans a
  · exact (keep 9 (by decide) (by decide) (by decide)).trans c
  · exact (keep 10 (by decide) (by decide) (by decide)).trans n

#print axioms decodeInit124_spec
#print axioms boot124_spec
end Erdos78CZ16

end

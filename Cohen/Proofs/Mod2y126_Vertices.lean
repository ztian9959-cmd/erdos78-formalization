module

public import Mod2y125_SmallGuard

@[expose] public section

/-! Decode the bounded left endpoint and the exact low-bit projection used by explicitAdjCore. -/
namespace Erdos78CZ16
open Computability BitstringEncoding Polynomial

def vertices126 : RAMProg :=
  .seq (progDecodeDelimNatBounded 9 16 17 19 20 10 21 3)
    (.seq (progConst 20 2) (.seq (progClog 19 21 20 10 22 3)
      (progDecodeLowBits 9 19 18 21 22 3)))

private theorem cap126 (n : ℕ) : 2^Nat.clog 2 n ≤ 2*n+1 := by
  by_cases h : 1 < n
  · have pos := Nat.clog_pos (by decide : 1 < 2) h
    calc
      _ = 2 * 2^(Nat.clog 2 n).pred := by
        conv => lhs; rw [← Nat.succ_pred_eq_of_pos pos,pow_succ']
      _ ≤ 2*n := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 h).le
      _ ≤ _ := by omega
  · interval_cases n <;> simp

def keep126 (j : ℕ) := j ≠ 9 ∧ (j < 16 ∨ 22 < j)

theorem vertices126_spec (R : ℕ) (xs : List Bool) (u v : ℕ) (s : List ℕ)
    (hr : 22 ≤ R) (hl : s.length = R+1) :
    let i := bitEncode (xs,u,v)
    let B := space108.eval i.length
    let N := xs.length
    RegsBound R B s → s.getD 9 0 = 6*N+1 → s.getD 10 0 = N → s.getD 3 0 = 1 →
    ∃ f t, evalRAMB R B vertices126 (30*B+23) i s [] = some (f,t,[]) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      t.getD 17 0 = (if u < N then 1 else 0) ∧ (u < N → t.getD 16 0 = u) ∧
      t.getD 18 0 = v % 2^Nat.clog 2 N ∧
      ∀ j, keep126 j → t.getD j 0 = s.getD j 0 := by
  intro i B N hb cur hn one
  let a := delimit (bitEncode xs)
  let b := delimit (encodeNat u)
  let pos := 6*N+1+2*(encodeNat u).length+1
  have la : a.length = 6*N+1 := by
    rw [show a = _ from (rfl : a = delimit (bitEncode xs)),length_delimit,bitEncode_listBool_length]
    unfold N
    omega
  have lb : b.length = 2*(encodeNat u).length+1 := length_delimit _
  have enc : i = a ++ (b ++ encodeNat v) := rfl
  have len : i.length = a.length + (b.length + (encodeNat v).length) := by
    rw [enc,List.length_append,List.length_append]
  have cap : B = 8*i.length := by simp [B,space108]
  have drop : i.drop (6*N+1) = b ++ encodeNat v := by rw [enc,← la,List.drop_left]
  have tail : i.drop pos = encodeNat v := by
    rw [enc,← List.append_assoc,show pos = (a++b).length by rw [List.length_append]; unfold pos; omega,
      List.drop_left]
  have reg (j : ℕ) (h : j ≤ 22) : j < R+1 := by omega
  obtain ⟨_,q,e1,_,lq,bq,cq,ok,left,kq⟩ := progDecodeDelimNatBounded_spec
    R B 9 16 17 19 20 10 21 3 (by omega) (by decide)
    (fun j => j ≠ 9 ∧ j ≠ 16 ∧ j ≠ 17 ∧ j ≠ 19 ∧ j ≠ 20 ∧ j ≠ 21)
    (by decide) (6*N+1) u N (16*B+14) i (encodeNat v) s [] drop hl hb
    (by omega) cur hn one (by omega)
  have e2 := evalRAMB_const (a:=2) (f:=0) (i:=i) (m:=[]) (reg 20 (by decide)) bq
  let w := q.set 20 2
  have lw : w.length = R+1 := by simp [w,lq]
  have bw : RegsBound R B w := regsBound_set bq 20 _ (by omega)
  have kw (j : ℕ) (h : j ≠ 20) : w.getD j 0 = q.getD j 0 :=
    getD_set_ne_of_ne _ _ _ _ (by omega)
  have ow := (kw 3 (by decide)).trans ((kq 3 (by decide)).trans one)
  have nw := (kw 10 (by decide)).trans ((kq 10 (by decide)).trans hn)
  have pc := cap126 N
  have nc : Nat.clog 2 N ≤ N :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  obtain ⟨_,z,e3,_,lz,bz,cz,_,kz⟩ := progClog_spec R B 19 21 20 10 22 3
    (reg 19 (by decide)) (reg 21 (by decide)) (reg 20 (by decide)) (reg 10 (by decide)) (reg 22 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 19 ∧ j ≠ 21 ∧ j ≠ 22) (by simp) (by simp) (by simp)
    2 N (6*B+5) (by decide) i w [] lw bw (by omega) (by omega)
    (getD_set_eq_of_lt _ _ _ (by omega)) nw ow (by omega)
  obtain ⟨_,t,e4,_,lt,bt,val,_,_,kt⟩ := progDecodeLowBits_spec R B 9 19 18 21 22 3
    (reg 9 (by decide)) (reg 19 (by decide)) (reg 18 (by decide)) (reg 21 (by decide)) (reg 22 (by decide)) (reg 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    (fun j => j ≠ 9 ∧ j ≠ 19 ∧ j ≠ 18 ∧ j ≠ 21 ∧ j ≠ 22)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    pos (Nat.clog 2 N) (8*B+3) i z [] lz bz (by omega) (by unfold pos; omega)
    ((kz 9 (by decide)).trans ((kw 9 (by decide)).trans cq)) cz
    ((kz 3 (by decide)).trans ow) (by omega)
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 e4)) (by omega),lt,bt,?_,?_,?_,?_⟩
  · rw [kt 17 (by decide),kz 17 (by decide),kw 17 (by decide),ok]
  · intro h
    rw [kt 16 (by decide),kz 16 (by decide),kw 16 (by decide),left h]
  · rw [val,← encodeNat_lowBits_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← tail,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_drop]
  · intro j hj
    unfold keep126 at hj
    rw [kt j (by omega),kz j (by omega),kw j (by omega),kq j (by omega)]

#print axioms vertices126_spec
end Erdos78CZ16

end

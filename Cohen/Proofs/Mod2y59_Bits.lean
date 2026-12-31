module

public import Mod2y58_Color

@[expose] public section

/-! Serialize a bounded register into a little-endian memory block. -/
namespace Erdos78CZ16

def body59 : RAMProg :=
  .seq (progMod 22 20 21) (.seq (progWriteMem 19 22)
    (.seq (progDiv 20 20 21) (.seq (progAdd 19 19 3) (progSub 18 18 3))))

def bits59 := RAMProg.whileNZ 18 body59

private lemma get59 {s : List ℕ} {a b : ℕ} (v : ℕ) (h : a < s.length) :
    (s.set a v).getD b 0 = if a = b then v else s.getD b 0 := by
  split
  · subst b; exact getD_set_eq_of_lt _ _ _ h
  · exact getD_set_ne_of_ne _ _ _ _ (by assumption)

theorem step59 (R B f a n v : ℕ) (i m : List Bool) (s : List ℕ)
    (hR : 22 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h18 : s.getD 18 0 = n+1)
    (h19 : s.getD 19 0 = a) (h20 : s.getD 20 0 = v) (h21 : s.getD 21 0 = 2)
    (ha : a+1 ≤ B) :
    ∃ t, evalRAMB R B body59 (f+5) i s m = some (f,t,memWrite m a (v.testBit 0)) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 18 0 = n ∧ t.getD 19 0 = a+1 ∧
      t.getD 20 0 = v/2 ∧ ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 22 → t.getD j 0 = s.getD j 0 := by
  have hv : v ≤ B := h20 ▸ (hr ⟨20,by omega⟩ : s.getD 20 0 ≤ B)
  have hn : n+1 ≤ B := h18 ▸ (hr ⟨18,by omega⟩ : s.getD 18 0 ≤ B)
  have h2 : 2 ≤ B := h21 ▸ (hr ⟨21,by omega⟩ : s.getD 21 0 ≤ B)
  have e1 := evalRAMB_mod (d:=22) (a:=20) (b:=21) (i:=i) (m:=m) (f:=f+4)
    (by omega) (by omega) (by omega) hr
  rw [h20,h21] at e1
  have r1 := regsBound_set hr 22 (v%2) (by omega)
  have e2 := evalRAMB_writeMem (d:=19) (a:=22) (i:=i) (m:=m) (f:=f+3) (by omega) (by omega) r1

  simp [-List.getD_eq_getElem?_getD,-Nat.testBit_zero,get59,hl,show 22 < R+1 by omega,h19] at e2
  rw [← Nat.testBit_zero] at e2
  have e3 := evalRAMB_div (d:=20) (a:=20) (b:=21) (i:=i) (m:=memWrite m a (v.testBit 0)) (f:=f+2)
    (by omega) (by omega) (by omega) r1
  simp [-List.getD_eq_getElem?_getD,-Nat.testBit_zero,get59,hl,show 22 < R+1 by omega,h20,h21] at e3
  have r2 := regsBound_set r1 20 (v/2) (by omega)
  have e4 := evalRAMB_add (d:=19) (a:=19) (b:=3) (i:=i) (m:=memWrite m a (v.testBit 0)) (f:=f+1)
    (by omega) (by omega) (by omega) r2
  simp [-List.getD_eq_getElem?_getD,-Nat.testBit_zero,get59,hl,show 22 < R+1 by omega,show 20 < R+1 by omega,h19,h3] at e4
  have r3 := regsBound_set r2 19 (a+1) ha
  have e5 := evalRAMB_sub (d:=18) (a:=18) (b:=3) (i:=i) (m:=memWrite m a (v.testBit 0)) (f:=f)
    (by omega) (by omega) (by omega) r3
  simp [-List.getD_eq_getElem?_getD,-Nat.testBit_zero,get59,hl,show 22 < R+1 by omega,show 20 < R+1 by omega,show 19 < R+1 by omega,h18,h3] at e5
  refine ⟨_,evalRAMB_seq e1 (evalRAMB_seq e2 (evalRAMB_seq e3 (evalRAMB_seq e4 e5))),
    by simp [hl],regsBound_set r3 18 n (by omega),?_,?_,?_,?_⟩
  all_goals simp [-List.getD_eq_getElem?_getD,-Nat.testBit_zero,get59,hl,show 22 < R+1 by omega,show 20 < R+1 by omega,
    show 19 < R+1 by omega,show 18 < R+1 by omega] <;> grind

theorem bits59_spec (R B f a n v : ℕ) (i m : List Bool) (s : List ℕ)
    (hR : 22 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h18 : s.getD 18 0 = n)
    (h19 : s.getD 19 0 = a) (h20 : s.getD 20 0 = v) (h21 : s.getD 21 0 = 2)
    (ha : a+n ≤ B) (hf : 7*n+1 ≤ f) :
    ∃ k t u, evalRAMB R B bits59 f i s m = some (k,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 18 0 = 0 ∧ t.getD 19 0 = a+n ∧
      (∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 22 → t.getD j 0 = s.getD j 0) ∧
      (∀ j < n, u.getD (a+j) false = v.testBit j) ∧
      ∀ l, l < a ∨ a+n ≤ l → u.getD l false = m.getD l false := by
  let I := fun (q g : ℕ) (r : List ℕ) (u : List Bool) =>
    q ≤ n ∧ 7*q+1 ≤ g ∧ r.length = R+1 ∧ RegsBound R B r ∧
    r.getD 18 0 = q ∧ r.getD 19 0 = a+(n-q) ∧
    (∀ j, (r.getD 20 0).testBit j = v.testBit (n-q+j)) ∧
    (∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 22 → r.getD j 0 = s.getD j 0) ∧
    (∀ j < n-q, u.getD (a+j) false = v.testBit j) ∧
    ∀ l, l < a ∨ a+n ≤ l → u.getD l false = m.getD l false
  have init : I n f s m := ⟨le_rfl,hf,hl,hr,h18,by simpa using h19,
    by simp only [h20,Nat.sub_self,zero_add,implies_true],by intros; rfl,
    by simp,by intros; rfl⟩
  suffices aux : ∃ k t u, evalRAMB R B bits59 f i s m = some (k,t,u) ∧ I 0 (k+1) t u by
    obtain ⟨k,t,u,e,_,_,l,b,c,d,_,keep,z,out⟩ := aux
    exact ⟨k,t,u,e,l,b,c,by simpa using d,keep,by simpa using z,out⟩
  refine evalRAMB_whileNZ_bounded R B 18 body59 i I ?_ ?_ n f s m init
  · rintro g r u ⟨_,h,_,_,c,_⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 18 < R+1)],by omega⟩
  · rintro q g r u ⟨hq,hg,l,b,c,d,hv,keep,z,out⟩
    let x := n-(q+1)
    have h3r : r.getD 3 0 = 1 := (keep 3 (by decide) (by decide) (by decide) (by decide)).trans h3
    have h21r : r.getD 21 0 = 2 := (keep 21 (by decide) (by decide) (by decide) (by decide)).trans h21
    obtain ⟨t,e,lt1,bt,ct,dt,vt,kt⟩ :=
      step59 R B (g-7+1) (a+x) q (r.getD 20 0) i u r hR l b h3r c d rfl h21r (by unfold x; omega)
    refine ⟨by rw [Nat.mod_eq_of_lt (by omega : 18 < R+1),c]; omega,by omega,
      g-7,t,_,by rw [show g-1 = g-7+1+5 by omega]; exact e,
      by omega,by omega,lt1,bt,ct,by unfold x at dt; omega,?_,?_,?_,?_⟩
    · intro j
      rw [vt,show 2 = 2^1 by decide,Nat.testBit_div_two_pow,hv]
      congr 1
      omega
    · intro j j1 j2 j3 j4
      exact (kt j j1 j2 j3 j4).trans (keep j j1 j2 j3 j4)
    · intro j hj
      rw [memWrite_getD]
      unfold x
      split
      · rw [hv]; congr 1; omega
      · exact z j (by omega)
    · intro j hj
      rw [memWrite_getD,if_neg (by unfold x; omega),out j hj]

#print axioms bits59_spec
#print axioms step59
end Erdos78CZ16




end

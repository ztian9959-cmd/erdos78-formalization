module

public import Mod2y113_Frame

@[expose] public section

/-! Use the protected pointer in register 16 to expose the row bit to the table loop. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

def readout115 := RAMProg.seq join111 (progReadMem 0 16)
noncomputable def time115 : Polynomial ℕ := time111 + 1

theorem readout115_spec (R N u v X : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (hl : s.length = R+1) :
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k)))
      (r : Fin (size57 k)),
      s.getD 16 0 = J → X ≤ i.length → RegsBound R B s →
      s.getD 3 0 = 1 → s.getD 14 0 = r.val → s.getD 18 0 = wx89 k →
      s.getD 19 0 = X → s.getD 20 0 = x.val → s.getD 21 0 = 2 →
      s.getD 23 0 = X → s.getD 24 0 = Nat.clog 2 (size57 k) →
      (s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧ s.getD 43 0 = wy89 k ∧
       s.getD 54 0 = 3^(7*k) ∧ s.getD 66 0 = 3^k ∧ s.getD 70 0 = wq89 k ∧ s.getD 72 0 = wx89 k) →
      MemBits m (X+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val →
      ∃ g t w, evalRAMB R B readout115 (time115.eval i.length) i s m = some (g,t,w) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        decide (t.getD 0 0 ≠ 0) = explicitRow a (scale106 N hm).1 x (rowArg57 k hk y r) ∧
        (∀ j, protected113 j → t.getD j 0 = s.getD j 0) ∧
        (∀ j < X, w.getD j false = m.getD j false) := by
  intro a k hk i B J x y r addr base b one idx cnt ptr src two xx width regs lo
  obtain ⟨_,t,w,e,l,bt,out,pre⟩ :=
    prefix111 R N u v X s m hm hr hl x y r base b one idx cnt ptr src two xx width regs lo
  have keep := control113 hr one e
  have rd := evalRAMB_readMem (d:=0) (a:=16) (f:=0) (i:=i) (m:=w) (by omega) (by omega) bt
  rw [keep 16 (by unfold protected113; decide),addr,out] at rd
  have bone : 1 ≤ B := by
    have h : s.getD 3 0 ≤ B := b ⟨3,by omega⟩
    omega
  rw [time115,eval_add,eval_one]
  refine ⟨_,_,w,seq50 e rd,by simp [l],regsBound_set bt 0 _ (by split <;> omega),?_,?_,pre⟩
  · rw [getD_set_eq_of_lt _ _ _ (by omega)]
    exact (show ∀ b : Bool, decide ((if b then 1 else 0 : ℕ) ≠ 0) = b from by decide) _
  · intro j hj
    exact (getD_set_ne_of_ne _ _ _ _ (by unfold protected113 at hj; omega)).trans (keep j hj)

#print axioms readout115_spec
end Erdos78CZ16

end

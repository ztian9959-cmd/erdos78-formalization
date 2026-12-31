module

public import Mod2y110_Blocks

@[expose] public section

/-! Restore the row register interface and evaluate a packed extractor row. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

def restore111 := RAMProg.seq (progMul 18 23 3) (.seq (progConst 21 2) (progConst 22 3))
def join111 := RAMProg.seq blocks110 (.seq restore111 query108)
noncomputable def time111 : Polynomial ℕ := 14*X+10+time108

theorem restore111_spec {R B a X : ℕ} (s : List ℕ) (i m : List Bool)
    (hr : 236 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s) (cap : 3 ≤ B)
    (one : s.getD 3 0 = 1) (base : s.getD 23 0 = X)
    (regs : s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧
      s.getD 43 0 = wy89 (a+8) ∧ s.getD 54 0 = 3^(7*(a+8)) ∧
      s.getD 66 0 = 3^(a+8) ∧ s.getD 70 0 = wq89 (a+8) ∧ s.getD 72 0 = wx89 (a+8)) :
    ∃ t, evalRAMB R B restore111 3 i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ input107 t a X := by
  have e := evalRAMB_mul (d:=18) (a:=23) (b:=3) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [base,one,mul_one] at e
  have bx : X ≤ B := by rw [← base]; exact hb ⟨23,by omega⟩
  have b := regsBound_set hb 18 X bx
  have f := evalRAMB_const (d:=21) (a:=2) (f:=0) (i:=i) (m:=m) (by omega) b
  have c := regsBound_set b 21 2 (by omega)
  have g := evalRAMB_const (d:=22) (a:=3) (f:=0) (i:=i) (m:=m) (by omega) c
  refine ⟨_,seq50 e (seq50 f g),by simp [hl],regsBound_set c 22 3 cap,?_⟩
  simp (disch := first | decide | simp only [List.length_set,hl]; omega) only [input107,units107,getD_set_ne_of_ne,getD_set_eq_of_lt,one,true_and]
  exact regs

theorem join111_spec (R N u v X : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (hl : s.length = R+1) :
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k)))
      (r : Fin (size57 k)),
      X ≤ i.length → RegsBound R B s →
      s.getD 3 0 = 1 → s.getD 14 0 = r.val → s.getD 18 0 = wx89 k →
      s.getD 19 0 = X → s.getD 20 0 = x.val → s.getD 21 0 = 2 →
      s.getD 23 0 = X → s.getD 24 0 = Nat.clog 2 (size57 k) →
      (s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧ s.getD 43 0 = wy89 k ∧
       s.getD 54 0 = 3^(7*k) ∧ s.getD 66 0 = 3^k ∧ s.getD 70 0 = wq89 k ∧ s.getD 72 0 = wx89 k) →
      MemBits m (X+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val →
      ∃ g t w, evalRAMB R B join111 (time111.eval i.length) i s m = some (g,t,w) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        w.getD J false = explicitRow a (scale106 N hm).1 x (rowArg57 k hk y r) := by
  intro a k hk i B J x y r base b one idx cnt ptr src two xx width regs lo
  have hx : wx89 k ≤ i.length := ((scale106 N hm).2.2 u v).1
  have hy : wy89 k ≤ i.length := ((scale106 N hm).2.2 u v).2
  have hw : Nat.clog 2 (size57 k) ≤ wy89 k := width57 k hk
  have eq : B = 8*i.length := by simp [B,space108]
  have pos : 0 < wy89 k := by unfold wy89 outerN; positivity
  obtain ⟨_,t,w,e,l,bt,keep,mx,my,_⟩ := blocks110_spec k X hk x y r i m s
    (by omega) hl b one idx cnt ptr src two width regs.2.2.1 (by omega) lo
  obtain ⟨q,f,lq,bq,ready⟩ := restore111_spec (a:=a) (X:=X) t i w hr l bt (by omega)
    ((keep 3 (by decide)).trans one) ((keep 23 (by decide)).trans xx)
    (by simp (disch := decide) only [keep]; exact regs)
  obtain ⟨_,z,n,g,lz,bz,out⟩ := query108_spec R N u v X q w hm hr lq x
    (rowArg57 k hk y r) base bq ready mx my
  rw [time111,eval_add,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
  refine ⟨_,z,n,seqBudget50 e (seq50 f g) ?_,lz,bz,out⟩
  change _ + (3 + time108.eval i.length) ≤ _
  omega

#print axioms join111_spec
end Erdos78CZ16

end

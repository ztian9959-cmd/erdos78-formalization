module

public import Mod2y106_Scale
public import Mod2y107_Banks

@[expose] public section

/-! A single row on a genuine encoded graph query, with polynomial register and time bounds. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

def query108 := RAMProg.seq banks107 packed104
noncomputable def space108 : Polynomial ℕ := 8 * X
noncomputable def time108 : Polynomial ℕ := (32 * space108 + 38) + time104

theorem query108_spec (R N u v X : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (hl : s.length = R+1) :
    let a := scaleK N - 8
    let k := a+8
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)),
      X ≤ i.length → RegsBound R B s → input107 s a X →
      MemBits m X (wx89 k) x.val → MemBits m (X+wx89 k) (wy89 k) y.val →
      ∃ g t w, evalRAMB R B query108 (time108.eval i.length) i s m = some (g,t,w) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        w.getD J false = explicitRow a (scale106 N hm).1 x y := by
  intro a k i B J x y base b seed mx my
  obtain ⟨hk,_,width⟩ := scale106 N hm
  obtain ⟨hx,hy⟩ := width u v
  have cap : X+7*i.length ≤ B := by
    simp only [B,space108,eval_mul,eval_ofNat,eval_X]
    omega
  obtain ⟨_,q,e,l,bq,ready⟩ := banks107_spec a X s i m hr hl b hk hx hy cap seed
  obtain ⟨_,t,w,run,lt,bt,out⟩ :=
    packed104_spec R B a X q i m x y hr l bq hk hx hy cap ready mx my
  rw [time108,eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat]
  exact ⟨_,t,w,seq50 e run,lt,bt,out⟩

#print axioms query108_spec
end Erdos78CZ16

end

module

public import Mod2y102_Setup

@[expose] public section

/-! Setup and row execution from a compact seed and two consecutive input blocks. -/
namespace Erdos78CZ16
open Polynomial

def packed104 : RAMProg := .seq setup102 run100
noncomputable def time104 : Polynomial ℕ := 49 + clock100

theorem packed104_spec (R B a X : ℕ) (s : List ℕ) (inp m : List Bool)
    (x : Fin (2^wx89 (a+8))) (y : Fin (2^wy89 (a+8)))
    (r : 236 ≤ R) (l : s.length = R+1) (b : RegsBound R B s)
    (hk : 46 ≤ a+8) (hx : wx89 (a+8) ≤ inp.length) (hy : wy89 (a+8) ≤ inp.length)
    (cap : X+7*inp.length ≤ B) (seed : seed102 s a X)
    (mx : MemBits m X (wx89 (a+8)) x.val)
    (my : MemBits m (X+wx89 (a+8)) (wy89 (a+8)) y.val) :
    let k := a+8
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∃ g t u, evalRAMB R B packed104 (time104.eval inp.length) inp s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ u.getD J false = explicitRow a hk x y := by
  intro k J
  obtain ⟨v,e,lv,bv,p,h⟩ := setup102_spec R B a X inp.length s inp m r l b hk hx hy cap seed
  have size := (geometry101 k inp.length X hk hx hy).trans cap
  obtain ⟨_,t,u,ev,lt,bt,out⟩ := run100_spec R B a r x y X _ _ _ J _ _ hk
    le_rfl le_rfl le_rfl rfl rfl rfl size inp v m lv bv p hx hy h mx my
  rw [time104,eval_add,eval_ofNat]
  exact ⟨_,t,u,seq50 e ev,lt,bt,out⟩

#print axioms packed104_spec
end Erdos78CZ16

end

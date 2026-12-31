module

public import Mod2y93_Init

@[expose] public section

/-! Initialize, traverse, and extract the final W buffer. -/
namespace Erdos78CZ16

def core94 : RAMProg := .seq init93 (.seq (iter77 full90) (call86 64))
noncomputable def cost94 (k N : ℕ) :=
  halfCost89 k false + (((cost90 k+5)*N+1) + fuel87 (7*k) (wx89 k) (ws89 k))

theorem core94_spec (k : ℕ) (hk : 46 ≤ k) {N : ℕ} (adv : Fin N → Bool)
    {R B X Y Z J K A a : ℕ} (r : List ℕ) (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k))
    (lay : Layout89 R B k X Y Z J K A r) (ready : Stable88 R B r r)
    (wc : Fits88 R B r 192 (7*k) (wx89 k) (ws89 k) Y X J A)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val)
    (ha : a+N ≤ Z) (hb : a+N ≤ B)
    (ptr : r.getD 60 0 = a) (cnt : r.getD 61 0 = N)
    (bits : ∀ j : Fin N, m.getD (a+j.val) false = adv j) :
    let last := cglIter2 (explicitW k hk) (explicitQ k hk) (explicitV k hk)
      (explicitG k hk) x y adv (first93 k hk x y)
    ∃ g t u, evalRAMB R B core94 (cost94 k N) i r m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      MemBits u J (ws89 k) (explicitW k hk last.1 x).val ∧
      ∀ j < Z, u.getD j false = m.getD j false := by
  intro last
  obtain ⟨_,s,v,e1,⟨l,b,o,d,z,save⟩,mq,p⟩ := init93_spec k hk i m x y lay ready wc mx my
  have fr : Frame88 m v Z 0 Z := fun j hj _ => p j hj
  obtain ⟨_,t,u,e2,out,pre,layout,st,_⟩ :=
    traverseReady92 k hk adv s i v x y (first93 k hk x y)
      (lay.rebase91 (fun j hj => save j (by omega))) ⟨l,b,o,d,z,fun _ _ => rfl⟩
      (fr.bits mx lay.x (.inl lay.x)) (fr.bits my lay.y (.inl lay.y)) mq ha hb
      ((save 60 (by decide)).trans ptr) ((save 61 (by decide)).trans cnt)
      (fun j => (p _ (by omega)).trans (bits j))
  have ms := ((view85 k hk u Z last).mp out).1
  have fr2 : Frame88 m u Z 0 Z := fun j hj _ => (pre j hj).trans (p j hj)
  obtain ⟨_,w,h,e3,stable,res,keep⟩ := run88 i (W84 k hk last.1 x) layout.wCall st ms
    (fr2.bits mx lay.x (.inl lay.x))
  refine ⟨_,w,h,seq50 e1 (seq50 e2 e3),stable.1,stable.2.1,res,?_⟩
  intro j hj
  have hz := lay.z
  have hjk := lay.j
  have hka := lay.a
  exact (keep j (by omega) (.inl (by omega))).trans (fr2 j hj (.inl hj))

#print axioms core94_spec
end Erdos78CZ16

end

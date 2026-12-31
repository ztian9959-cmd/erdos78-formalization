module

public import Mod2y92_Traverse

@[expose] public section

/-! Feed the low bits of y directly to the first W call. -/
namespace Erdos78CZ16

def init93 : RAMProg := .seq (call86 192) (call86 160)

noncomputable def first93 (k : ℕ) (hk : 46 ≤ k)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)) : Q89 k :=
  explicitG k hk (explicitW k hk (binTruncProj (wy89 k) (seedWidth (wideField k)) y) x) y

theorem init93_spec (k : ℕ) (hk : 46 ≤ k)
    {R B X Y Z J K A : ℕ} {r : List ℕ} (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k))
    (lay : Layout89 R B k X Y Z J K A r) (ready : Stable88 R B r r)
    (wc : Fits88 R B r 192 (7*k) (wx89 k) (ws89 k) Y X J A)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val) :
    ∃ f t u, evalRAMB R B init93 (halfCost89 k false) i r m = some (f,t,u) ∧
      Stable88 R B r t ∧
      MemBits u Z (wq89 k) (explicitPDEquiv k hk (first93 k hk x y)).val ∧
      ∀ a < Z, u.getD a false = m.getD a false := by
  have ms := prefix85 k hk m Y y my
  let p := binTruncProj (wy89 k) (seedWidth (wideField k)) y
  obtain ⟨_,_,_,e1,r1,s1,h1⟩ := run88 i (W84 k hk p x) wc ready ms mx
  obtain ⟨xx,yy,zz,jj,aa,_,_,_,gc⟩ := lay
  have my1 := h1.bits my (by omega) (.inl (by omega))
  obtain ⟨_,t,u,e2,r2,s2,h2⟩ := run88 i (G84 k hk (explicitW k hk p x) y) gc r1 s1 my1
  refine ⟨_,t,u,seq50 e1 e2,r2,s2,?_⟩
  intro a ha
  rw [h2 _ (by omega) (.inl ha),h1 _ (by omega) (by omega)]

#print axioms init93_spec
end Erdos78CZ16

end

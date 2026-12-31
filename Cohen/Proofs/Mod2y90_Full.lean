module

public import Mod2y89_Half

@[expose] public section

/-! A full CGL round preserves the memory prefix below the packed state. -/
namespace Erdos78CZ16

def full90 := flip78 (half89 false) (half89 true)
noncomputable def cost90 (k : ℕ) := halfCost89 k false + halfCost89 k true + 2

theorem full90_spec (k : ℕ) (hk : 46 ≤ k) (b : Bool)
    {R B X Y Z J K A : ℕ} {ref r : List ℕ} (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)) (q : Q89 k)
    (lay : Layout89 R B k X Y Z J K A ref) (ready : Stable88 R B ref r)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val)
    (mq : MemBits m Z (wq89 k) (explicitPDEquiv k hk q).val)
    (hb : r.getD 62 0 = if b then 1 else 0) :
    ∃ f t u, evalRAMB R B full90 (cost90 k) i r m = some (f,t,u) ∧
      Stable88 R B ref t ∧
      MemBits u Z (wq89 k) (explicitPDEquiv k hk
        (cglFullStep2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y b q)).val ∧
      ∀ a < Z, u.getD a false = m.getD a false := by
  let I := fun (z : Q89 k) (s : List ℕ) (v : List Bool) =>
    Stable88 R B ref s ∧ MemBits v Z (wq89 k) (explicitPDEquiv k hk z).val ∧
    ∀ a < Z, v.getD a false = m.getD a false
  have step (c : Bool) (z : Q89 k) (s : List ℕ) (v : List Bool) (h : I z s v) :
      ∃ f t u, evalRAMB R B (half89 c) (halfCost89 k c) i s v = some (f,t,u) ∧
        I (cglHalfStep2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y c z) t u := by
    have hx := lay.x
    have hy := lay.y
    have frame : Frame88 m v Z 0 Z := fun a ha _ => h.2.2 a ha
    obtain ⟨f,t,u,e,st,bits,p⟩ := half89_spec k hk c i v x y z lay h.1
      (frame.bits mx hx (.inl hx)) (frame.bits my hy (.inl hy)) h.2.1
    exact ⟨f,t,u,e,st,bits,fun a ha => (p a ha).trans (h.2.2 a ha)⟩
  have hr := lay.wCall.2.1
  exact flip78_spec (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk)
    x y R B _ _ i (half89 false) (half89 true) I (step false) (step true)
    (by omega) q r m b ⟨ready,mq,fun _ _ => rfl⟩ hb

#print axioms full90_spec
end Erdos78CZ16

end

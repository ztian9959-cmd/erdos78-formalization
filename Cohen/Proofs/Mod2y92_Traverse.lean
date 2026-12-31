module

public import Mod2y91_Control

@[expose] public section

/-! Traverse all advice bits with a fresh register reference at each round. -/
namespace Erdos78CZ16

theorem traverseReady92 (k : ℕ) (hk : 46 ≤ k) {N : ℕ} (adv : Fin N → Bool)
    {R B X Y Z J K A a : ℕ} (r : List ℕ) (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)) (q : Q89 k)
    (lay : Layout89 R B k X Y Z J K A r) (ready : Stable88 R B r r)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val)
    (mq : MemBits m Z (wq89 k) (explicitPDEquiv k hk q).val)
    (ha : a+N ≤ Z) (hb : a+N ≤ B)
    (ptr : r.getD 60 0 = a) (cnt : r.getD 61 0 = N)
    (bits : ∀ j : Fin N, m.getD (a+j.val) false = adv j) :
    ∃ g t u, evalRAMB R B (iter77 full90) ((cost90 k+5)*N+1) i r m = some (g,t,u) ∧
      MemBits u Z (wq89 k) (explicitPDEquiv k hk
        (cglIter2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y adv q)).val ∧
      (∀ j < Z, u.getD j false = m.getD j false) ∧ Layout89 R B k X Y Z J K A t ∧ Stable88 R B t t ∧ t.getD 61 0 = 0 := by
  let I := fun (z : Q89 k) (s : List ℕ) (v : List Bool) =>
    Layout89 R B k X Y Z J K A s ∧ s.getD 21 0 = 2 ∧ s.getD 28 0 = 0 ∧
    MemBits v Z (wq89 k) (explicitPDEquiv k hk z).val ∧
    ∀ j < Z, v.getD j false = m.getD j false
  obtain ⟨hl,hr,h3,h21,h28,_⟩ := ready
  have hR := lay.wCall.2.1
  suffices ans : ∃ g t u, evalRAMB R B (iter77 full90) ((cost90 k+5)*N+1) i r m = some (g,t,u) ∧
      I (cglIter2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y adv q) t u ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 3 0 = 1 ∧ t.getD 60 0 = a+N ∧ t.getD 61 0 = 0 by
    obtain ⟨g,t,u,e,h,len,bound,one,_,done⟩ := ans
    exact ⟨g,t,u,e,h.2.2.2.1,h.2.2.2.2,h.1,⟨len,bound,one,h.2.1,h.2.2.1,fun _ _ => rfl⟩,done⟩
  refine iter77_spec (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk)
    x y adv q R B a (cost90 k) _ full90 i I ?_ ?_ r m (by omega) hb le_rfl hl hr h3 ptr cnt
    ⟨lay,h21,h28,mq,fun _ _ => rfl⟩ bits
  · intro z s v t h eq
    exact ⟨h.1.rebase91 (fun j hj => eq j (.inr hj)),(eq 21 (by decide)).trans h.2.1,
      (eq 28 (by decide)).trans h.2.2.1,h.2.2.2⟩
  · intro l z s v h len bd one p c bit
    have frame : Frame88 m v Z 0 Z := fun j hj _ => h.2.2.2.2 j hj
    obtain ⟨g,t,u,e,st,out,pre⟩ := full90_spec k hk (adv l) i v x y z h.1
      (ref := s) ⟨len,bd,one,h.2.1,h.2.2.1,fun _ _ => rfl⟩
      (frame.bits mx lay.x (.inl lay.x)) (frame.bits my lay.y (.inl lay.y)) h.2.2.2.1 bit
    obtain ⟨tl,tb,t3,t21,t28,save⟩ := st
    exact ⟨g,t,u,e,⟨h.1.rebase91 (fun j hj => save j (by omega)),t21,t28,out,
      fun j hj => (pre j hj).trans (h.2.2.2.2 j hj)⟩,tl,tb,t3,
      (save 60 (by decide)).trans p,(save 61 (by decide)).trans c,fun j _ => pre _ (by omega)⟩

theorem traverse92 (k : ℕ) (hk : 46 ≤ k) {N : ℕ} (adv : Fin N → Bool)
    {R B X Y Z J K A a : ℕ} (r : List ℕ) (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)) (q : Q89 k)
    (lay : Layout89 R B k X Y Z J K A r) (ready : Stable88 R B r r)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val)
    (mq : MemBits m Z (wq89 k) (explicitPDEquiv k hk q).val)
    (ha : a+N ≤ Z) (hb : a+N ≤ B)
    (ptr : r.getD 60 0 = a) (cnt : r.getD 61 0 = N)
    (bits : ∀ j : Fin N, m.getD (a+j.val) false = adv j) :
    ∃ g t u, evalRAMB R B (iter77 full90) ((cost90 k+5)*N+1) i r m = some (g,t,u) ∧
      MemBits u Z (wq89 k) (explicitPDEquiv k hk
        (cglIter2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y adv q)).val ∧
      (∀ j < Z, u.getD j false = m.getD j false) ∧ RegsBound R B t ∧ t.getD 61 0 = 0 := by
  obtain ⟨g,t,u,e,out,pre,_,st,done⟩ :=
    traverseReady92 k hk adv r i m x y q lay ready mx my mq ha hb ptr cnt bits
  exact ⟨g,t,u,e,out,pre,st.2.1,done⟩

#print axioms traverseReady92
#print axioms traverse92
end Erdos78CZ16

end

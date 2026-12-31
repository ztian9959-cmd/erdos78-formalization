module

public import Mod2y88_Frame

@[expose] public section

/-! One CGL half-round with a shared packed buffer and two seed buffers. -/
namespace Erdos78CZ16

abbrev wx89 (k : ℕ) := wideField k * 2^outerDx k
abbrev wy89 (k : ℕ) := (outerN k)^40
abbrev wq89 (k : ℕ) := (outerN k)^32
noncomputable abbrev ws89 (k : ℕ) := seedWidth (outerN k)
abbrev Q89 (k : ℕ) := Fin (2^seedWidth (wideField k)) × Fin (2^(wq89 k-seedWidth (wideField k)))

def half89 (b : Bool) : RAMProg :=
  .seq (call86 64) (if b then .seq (call86 96) (.seq (call86 128) (call86 160)) else call86 160)

noncomputable def halfCost89 (k : ℕ) (b : Bool) :=
  let g := fuel87 k (wy89 k) (wq89 k)
  fuel87 (7*k) (wx89 k) (ws89 k) +
    (if b then fuel87 k (wq89 k) (ws89 k) + (fuel87 k (wx89 k) (ws89 k) + g) else g)

structure Layout89 (R B k X Y Z J K A : ℕ) (ref : List ℕ) : Prop where
  x : X+wx89 k ≤ Z
  y : Y+wy89 k ≤ Z
  z : Z+wq89 k ≤ J
  j : J+ws89 k ≤ K
  a : K+ws89 k ≤ A
  wCall : Fits88 R B ref 64 (7*k) (wx89 k) (ws89 k)
    (Z+(wq89 k-seedWidth (wideField k))) X J A
  qCall : Fits88 R B ref 96 k (wq89 k) (ws89 k) J Z K A
  vCall : Fits88 R B ref 128 k (wx89 k) (ws89 k) K X J A
  gCall : Fits88 R B ref 160 k (wy89 k) (wq89 k) J Y Z A

theorem half89_spec (k : ℕ) (hk : 46 ≤ k) (b : Bool)
    {R B X Y Z J K A : ℕ} {ref r : List ℕ} (i m : List Bool)
    (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)) (q : Q89 k)
    (lay : Layout89 R B k X Y Z J K A ref) (ready : Stable88 R B ref r)
    (mx : MemBits m X (wx89 k) x.val) (my : MemBits m Y (wy89 k) y.val)
    (mq : MemBits m Z (wq89 k) (explicitPDEquiv k hk q).val) :
    ∃ f t u, evalRAMB R B (half89 b) (halfCost89 k b) i r m = some (f,t,u) ∧
      Stable88 R B ref t ∧
      MemBits u Z (wq89 k) (explicitPDEquiv k hk
        (cglHalfStep2 (explicitW k hk) (explicitQ k hk) (explicitV k hk) (explicitG k hk) x y b q)).val ∧
      ∀ a < Z, u.getD a false = m.getD a false := by
  obtain ⟨xx,yy,zz,jj,aa,wc,qc,vc,gc⟩ := lay
  have ms := ((view85 k hk m Z q).mp mq).1
  obtain ⟨f1,t1,u1,e1,r1,s1,h1⟩ := run88 i (W84 k hk q.1 x) wc ready ms mx
  have my1 := h1.bits my (by omega) (Or.inl (by omega))
  cases b with
  | false =>
    obtain ⟨f2,t2,u2,e2,r2,s2,h2⟩ :=
      run88 i (G84 k hk (explicitW k hk q.1 x) y) gc r1 s1 my1
    refine ⟨_,t2,u2,seq50 e1 e2,r2,s2,?_⟩
    intro a ha
    rw [h2 _ (by omega) (Or.inl ha),h1 _ (by omega) (by omega)]
  | true =>
    have mq1 := h1.bits mq (by omega) (Or.inl zz)
    obtain ⟨f2,t2,u2,e2,r2,s2,h2⟩ :=
      run88 i (Q84 k hk (explicitW k hk q.1 x) q) qc r1 s1 mq1
    have mx1 := h1.bits mx (by omega) (Or.inl (by omega))
    have mx2 := h2.bits mx1 (by omega) (Or.inl (by omega))
    have my2 := h2.bits my1 (by omega) (Or.inl (by omega))
    obtain ⟨f3,t3,u3,e3,r3,s3,h3⟩ :=
      run88 i (V84 k hk (explicitQ k hk (explicitW k hk q.1 x) q) x) vc r2 s2 mx2
    have my3 := h3.bits my2 (by omega) (Or.inl (by omega))
    obtain ⟨f4,t4,u4,e4,r4,s4,h4⟩ :=
      run88 i (G84 k hk (explicitV k hk (explicitQ k hk (explicitW k hk q.1 x) q) x) y)
        gc r3 s3 my3
    refine ⟨_,t4,u4,seq50 e1 (seq50 e2 (seq50 e3 e4)),r4,s4,?_⟩
    intro a ha
    rw [h4 _ (by omega) (Or.inl ha),h3 _ (by omega) (by omega),
      h2 _ (by omega) (by omega),h1 _ (by omega) (by omega)]

#print axioms half89_spec
end Erdos78CZ16


end

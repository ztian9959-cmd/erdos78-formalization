module

public import Mod2y87_Call

@[expose] public section

/-! Persistent register and memory facts across row calls. -/
namespace Erdos78CZ16

def Saved88 (ref t : List ℕ) := ∀ j, j < 18 ∨ j = 21 ∨ j = 28 ∨ 47 ≤ j →
  t.getD j 0 = ref.getD j 0

def Stable88 (R B : ℕ) (ref t : List ℕ) :=
  t.length = R+1 ∧ RegsBound R B t ∧ t.getD 3 0 = 1 ∧ t.getD 21 0 = 2 ∧
  t.getD 28 0 = 0 ∧ Saved88 ref t

def Fits88 (R B : ℕ) (ref : List ℕ) (b k w o S X Z A : ℕ) :=
  63 ≤ b ∧ b+44 ≤ R ∧ S+seedWidth (2*3^k) ≤ A ∧ X+w ≤ A ∧ Z+o ≤ A ∧
  (Z+o ≤ S ∨ S+seedWidth (2*3^k) ≤ Z) ∧ (Z+o ≤ X ∨ X+w ≤ Z) ∧
  A+scratch87 k ≤ B ∧ max 66 (designSize (2*3^k)) ≤ B ∧ config87 ref b k w o S X Z A

def Frame88 (m u : List Bool) (Z o A : ℕ) :=
  ∀ j, j < A → (j < Z ∨ Z+o ≤ j) → u.getD j false = m.getD j false

theorem Frame88.bits {m u : List Bool} {Z o A a n v : ℕ}
    (h : Frame88 m u Z o A) (hm : MemBits m a n v)
    (ha : a+n ≤ A) (hd : a+n ≤ Z ∨ Z+o ≤ a) : MemBits u a n v := by
  intro j hj
  rw [h _ (by omega) (by omega),hm _ hj]

theorem run88 {k w o : ℕ} {s : Fin (2^seedWidth (2*3^k))} {x : Fin (2^w)} {z : Fin (2^o)}
    {R B b S X Z A : ℕ} {ref r : List ℕ} {m : List Bool}
    (i : List Bool) (run : Runs84 k w o s x z) (cfg : Fits88 R B ref b k w o S X Z A)
    (ready : Stable88 R B ref r) (ms : MemBits m S (seedWidth (2*3^k)) s.val)
    (mx : MemBits m X w x.val) :
    ∃ f t u, evalRAMB R B (call86 b) (fuel87 k w o) i r m = some (f,t,u) ∧
      Stable88 R B ref t ∧ MemBits u Z o z.val ∧ Frame88 m u Z o A := by
  obtain ⟨hb,hR,hs,hx,hz,os,ox,ha,cap,params⟩ := cfg
  obtain ⟨len,br,one,two,zero,save⟩ := ready
  have load : config87 r b k w o S X Z A := by
    have high (j : ℕ) := save (b+j) (by omega)
    simpa only [config87,high] using params
  obtain ⟨f,t,u,e,l,bt,kt,mz,fr⟩ := call87 run R B b S X Z A i m r hb hR hs hx hz
    os ox ha cap len br one two zero load ms mx
  exact ⟨f,t,u,e,⟨l,bt,(kt 3 (by omega)).trans one,(kt 21 (by omega)).trans two,
    (kt 28 (by omega)).trans zero,fun j hj => (kt j hj).trans (save j hj)⟩,mz,
    fun j hj ho => fr j ho (Or.inl hj)⟩

#print axioms run88
end Erdos78CZ16


end

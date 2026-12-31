module

public import Mod2y86_Load

@[expose] public section

/-! A contiguous scratch region shared by successive extractor calls. -/
namespace Erdos78CZ16

noncomputable def scratch87 (k : ℕ) :=
  let h := 3^k
  let d := 3^designIndex (2*h)
  4*h+66*d+max (8*d) (6*h)

noncomputable def fuel87 (k w o : ℕ) :=
  14 + (o * trevStepFuel (3^k) (3^designIndex (2*3^k)) (w/(2*3^k)) + 1)

def config87 (r : List ℕ) (b k w o S X Z A : ℕ) : Prop :=
  let h := 3^k
  let d := 3^designIndex (2*h)
  let u := A+4*h+66*d
  r.getD (b+18) 0 = S ∧ r.getD (b+19) 0 = A ∧ r.getD (b+20) 0 = A+4*h ∧
  r.getD (b+22) 0 = u ∧ r.getD (b+23) 0 = u+2*d ∧ r.getD (b+24) 0 = u+4*d ∧
  r.getD (b+25) 0 = u+6*d ∧ r.getD (b+26) 0 = d ∧ r.getD (b+27) 0 = designSize (2*h) ∧
  r.getD (b+40) 0 = X ∧ r.getD (b+41) 0 = Z ∧ r.getD (b+42) 0 = h ∧
  r.getD (b+43) 0 = w/(2*h) ∧ r.getD (b+44) 0 = o

theorem call87 {k w o : ℕ} {s : Fin (2^seedWidth (2*3^k))} {x : Fin (2^w)} {z : Fin (2^o)}
    (run : Runs84 k w o s x z) (R B b S X Z A : ℕ) (i m : List Bool) (r : List ℕ)
    (hb : 63 ≤ b) (hR : b+44 ≤ R)
    (hs : S+seedWidth (2*3^k) ≤ A) (hx : X+w ≤ A) (hz : Z+o ≤ A)
    (os : Z+o ≤ S ∨ S+seedWidth (2*3^k) ≤ Z) (ox : Z+o ≤ X ∨ X+w ≤ Z)
    (ha : A+scratch87 k ≤ B) (cap : max 66 (designSize (2*3^k)) ≤ B)
    (len : r.length = R+1) (br : RegsBound R B r)
    (one : r.getD 3 0 = 1) (two : r.getD 21 0 = 2) (zero : r.getD 28 0 = 0)
    (cfg : config87 r b k w o S X Z A)
    (ms : MemBits m S (seedWidth (2*3^k)) s.val) (mx : MemBits m X w x.val) :
    ∃ f t u, evalRAMB R B (call86 b) (fuel87 k w o) i r m = some (f,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j, j < 18 ∨ j = 21 ∨ j = 28 ∨ 47 ≤ j → t.getD j 0 = r.getD j 0) ∧
      MemBits u Z o z.val ∧
      ∀ j, (j < Z ∨ Z+o ≤ j) → (j < A ∨ A+scratch87 k ≤ j) →
        u.getD j false = m.getD j false := by
  obtain ⟨v,e,l,bv,read,keep⟩ := load86_spec R B b i m r hb hR len br zero args86
    (by intro d hd; simp [args86] at hd; omega)
  let h := 3^k
  let d := 3^designIndex (2*h)
  let U := A+4*h+66*d
  let L := max (8*d) (6*h)
  have endB : U+L ≤ B := by
    change A+(4*h+66*d+L) ≤ B at ha
    unfold U; omega
  have size : A+scratch87 k = U+L := by
    change A+(4*h+66*d+L) = _
    unfold U; omega
  have eqU : U = A+4*3^k+66*3^designIndex (2*3^k) := rfl
  have eqL : L = max (8*3^designIndex (2*3^k)) (6*3^k) := rfl
  obtain ⟨c18,c19,c20,c22,c23,c24,c25,c26,c27,c40,c41,c42,c43,c44⟩ := cfg
  obtain ⟨g,t,u,ev,_,lt1,bt,kt,mz,frame⟩ :=
    run R B (o*trevStepFuel (3^k) d (w/(2*3^k))+1) (by omega)
      S X Z A (A+4*3^k) U L le_rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      os (by omega) (by omega) (by omega) ox (by omega) (by omega) (by omega)
      i v m l bv (by omega)
      ⟨(keep 3 (by decide)).trans one,(keep 21 (by decide)).trans two,
       (keep 28 (by decide)).trans zero,
       (read 18 (by decide)).trans c18,
       (read 19 (by decide)).trans c19,
       (read 20 (by decide)).trans c20,
       (read 22 (by decide)).trans c22,
       (read 23 (by decide)).trans c23,
       (read 24 (by decide)).trans c24,
       (read 25 (by decide)).trans c25,
       (read 26 (by decide)).trans c26,
       (read 27 (by decide)).trans c27,
       (read 40 (by decide)).trans c40,
       (read 41 (by decide)).trans c41,
       (read 42 (by decide)).trans c42,
       (read 43 (by decide)).trans c43,
       (read 44 (by decide)).trans c44⟩ ms mx le_rfl
  refine ⟨_,t,u,seq50 e ev,lt1,bt,?_,mz,?_⟩
  · intro j hj
    rw [kt j (by omega),keep j (by simp [args86]; omega)]
  · intro j jo ja
    exact frame j jo (by omega) (by omega) (by omega)

theorem scratch87_eq (k : ℕ) :
    scratch87 k = 4*3^k + 66*3^(Nat.clog 3 ((Nat.clog 2 (2*(2*3^k))+1)/2)) +
      max (8*3^(Nat.clog 3 ((Nat.clog 2 (2*(2*3^k))+1)/2))) (6*3^k) := by
  simp only [scratch87,designIndex_eq_clog]

#print axioms scratch87_eq
#print axioms call87
end Erdos78CZ16



end

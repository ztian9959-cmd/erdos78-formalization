module

public import Overlap
public import FormalConjectures.ErdosProblems.«78»

@[expose] public section

/-! From a two-source balance estimate to robust graphs at the original width. -/
open Finset Filter SimpleGraph ComplexityTheory Erdos78
namespace Overlap78
abbrev Oracle := ℕ × ℕ × ℕ → Bool
def Flat (f : Oracle) (D : ℕ) : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
    (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
    w ^ D ≤ A.card → w ^ D ≤ B.card →
    ∀ c : Bool, A.card * B.card ≤
      4 * ((A ×ˢ B).filter (fun z => f (2 ^ w, z.1, z.2) = c)).card

def guard (p : Oracle) : Oracle :=
  fun x => if x.2.1 < x.2.2 then p x else false

def limit (r : ℕ) := (r+2)/3+r
def localBudget (n r : ℕ) (p g : Oracle) : Prop :=
  ∀ S : Finset ℕ, (∀ x ∈ S, x < n) → S.card = limit r →
    72*(edits (fun z => p (n,z)) (fun z => g (n,z)) S).card ≤ r*r

theorem graphStable {n r : ℕ} (hr : 25 ≤ r) (p g : Oracle)
    (hb : ∀ S : Finset ℕ, (∀ x ∈ S, x < n) → balance (fun z => p (n,z)) S r)
    (he : localBudget n r p g) :
    NoHomogeneousSet (stronglyExplicitGraph (guard g) n) (limit r) := by
  let G := stronglyExplicitGraph (guard g) n
  have force (S : Finset (Fin n)) (hs : S.card = limit r) (c : Bool) :
      ∃ x ∈ S, ∃ y ∈ S, x < y ∧ g (n,x.val,y.val) = c := by
    let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    have hS : (S.map e).card = limit r := by rwa [card_map]
    have hlt : ∀ x ∈ S.map e, x < n := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact u.isLt
    obtain ⟨x,hx,y,hy,hxy,hc⟩ := stable (r:=r) (m:=(r+2)/3) (g:=fun z => g (n,z))
      (by omega) hS (hb _ hlt) (third hr (he _ hlt hS)) c
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact ⟨u,hu,v,hv,hxy,hc⟩
  have adj (x y : Fin n) (hxy : x < y) : G.Adj x y ↔ g (n,x.val,y.val) = true := by
    simp [G,stronglyExplicitGraph,guard,fromRel_adj,hxy,not_lt_of_ge hxy.le,hxy.ne]
  constructor
  · intro S hs
    obtain ⟨x,hx,y,hy,lt,h⟩ := force S hs.card_eq false
    exact Bool.noConfusion (((adj x y lt).mp (hs.isClique hx hy lt.ne)).symm.trans h)
  · intro S hs
    obtain ⟨x,hx,y,hy,lt,h⟩ := force S hs.card_eq true
    exact ((compl_adj G x y).mp (hs.isClique hx hy lt.ne)).2 ((adj x y lt).mpr h)

theorem nonzero {D : ℕ} {f : Oracle} (hf : Flat f D) : D ≠ 0 := by
  rintro rfl
  obtain ⟨w,hw⟩ := hf.exists
  have h := hw {0} {0} (by simp) (by simp) (by simp) (by simp) (!f (2^w,0,0))
  cases e : f (2^w,0,0) <;> simp [e,Finset.filter_singleton] at h

def robust (p : Oracle) (D : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, let r := (Nat.size n)^D
                     ∀ g : Oracle, localBudget n r p g →
                       NoHomogeneousSet (stronglyExplicitGraph (guard g) n) (limit r)

theorem liftFlat {D : ℕ} {f : Oracle} (hf : Flat f D) :
    robust (fun x => f (2^Nat.size x.1,x.2)) D := by
  have hD := nonzero hf
  obtain ⟨W,hW⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (2^(W+25))] with n hn
  have hsize := Nat.lt_size.mpr hn
  dsimp only
  intro g he
  refine graphStable ?_ _ _ ?_ he
  · exact le_trans (by omega : 25 ≤ Nat.size n) (Nat.le_self_pow (by omega) _)
  · intro S hS A hA B hB ca cb c
    have lt (x : ℕ) (hx : x ∈ S) := (hS x hx).trans (Nat.lt_size_self n)
    have l := hW n.size (by omega) A B (fun a ha => lt a (hA ha))
      (fun b hb => lt b (hB hb)) ca.ge cb.ge c
    rwa [ca,cb] at l

theorem clean {p : Oracle} {D : ℕ} (h : robust p D) :
    ∀ᶠ n : ℕ in atTop, NoHomogeneousSet (stronglyExplicitGraph (guard p) n) (limit (n.size^D)) := by
  filter_upwards [h] with n hn
  apply hn p
  intro S _ _
  simp [edits]
#print axioms graphStable
#print axioms liftFlat
#print axioms clean
end Overlap78

end

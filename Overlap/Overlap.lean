module

public import Mathlib

@[expose] public section

/-! Overlapping ordered sets in a balanced binary matrix. -/
namespace Overlap78
open Finset
abbrev Cell := ℕ × ℕ
def hits (f : Cell → Bool) (S : Finset ℕ) (c : Bool) :=
  (S ×ˢ S).filter (fun z => z.1 < z.2 ∧ f z = c)

theorem triangle (T : Finset Cell) (C : Finset ℕ)
    (h : ∀ z ∈ T, z.1 ∈ C ∧ z.2 ∈ C ∧ z.2 ≤ z.1) :
    2*T.card ≤ C.card*C.card + C.card := by
  let e : Cell ↪ Cell := ⟨Prod.swap,Prod.swap_injective⟩
  have u : T ∪ T.map e ⊆ C ×ˢ C := by
    intro z hz
    rcases mem_union.mp hz with ht|ht
    · exact mem_product.mpr ⟨(h _ ht).1,(h _ ht).2.1⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
    exact mem_product.mpr ⟨(h _ hy).2.1,(h _ hy).1⟩
  have diag (z : Cell) (hz : z ∈ T ∩ T.map e) : z.1 = z.2 := by
    obtain ⟨ht,hm⟩ := mem_inter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hm
    exact le_antisymm (h y hy).2.2 (h _ ht).2.2
  have v : (T ∩ T.map e).card ≤ C.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun z hz => (h z (mem_inter.mp hz).1).1
    · intro x hx y hy he
      exact Prod.ext he ((diag x hx).symm.trans (he.trans (diag y hy)))
  have l := card_le_card u
  rw [card_product] at l
  have t := card_union_add_card_inter T (T.map e)
  rw [card_map] at t
  omega

theorem windows {r m : ℕ} (hm : m ≤ r) (S : Finset ℕ) (hs : S.card = m+r) :
    ∃ A B C : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ A.card = r ∧ B.card = r ∧ C.card = r-m ∧
      ∀ z ∈ A ×ˢ B, z.2 ≤ z.1 → z.1 ∈ C ∧ z.2 ∈ C := by
  let f := S.orderEmbOfFin hs
  let a : Fin r ↪ ℕ := (Fin.castLEEmb (Nat.le_add_left r m)).trans f.toEmbedding
  let b : Fin r ↪ ℕ := (Fin.natAddEmb m).trans f.toEmbedding
  let j : Fin (r-m) ↪ Fin (m+r) :=
    ⟨fun i => ⟨m+i.val,by omega⟩,fun x y h => Fin.ext (by
      have t := congrArg (fun z : Fin (m+r) => z.val) h
      simp at t; omega)⟩
  let C := univ.map (j.trans f.toEmbedding)
  have mid (i : Fin (m+r)) (h1 : m ≤ i.val) (h2 : i.val < r) : f i ∈ C := by
    refine mem_map.mpr ⟨⟨i.val-m,by omega⟩,mem_univ _,?_⟩
    apply congrArg f
    exact Fin.ext (Nat.add_sub_of_le h1)
  refine ⟨univ.map a,univ.map b,C,?_,?_,by simp,by simp,by simp [C],?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · rintro ⟨x,y⟩ hz h
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    change x ∈ univ.map a at hx
    change y ∈ univ.map b at hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨l,_,rfl⟩ := mem_map.mp hy
    have hi : m+l.val ≤ i.val := f.le_iff_le.mp (show f (Fin.natAdd m l) ≤
      f (Fin.castLE (Nat.le_add_left r m) i) from h)
    exact ⟨mid (Fin.castLE (Nat.le_add_left r m) i) (by simpa using (show m ≤ i.val by omega)) i.isLt,
      mid (Fin.natAdd m l) (Nat.le_add_right _ _) (hi.trans_lt i.isLt)⟩

def balance (f : Cell → Bool) (S : Finset ℕ) (r : ℕ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = r → B.card = r → ∀ c : Bool,
    r*r ≤ 4*((A ×ˢ B).filter (fun z => f z = c)).card

theorem mass {r m : ℕ} (hm : m ≤ r) (S : Finset ℕ) (hs : S.card = m+r)
    {f : Cell → Bool} (hf : balance f S r) (c : Bool) :
    r*r ≤ 4*(hits f S c).card + 2*((r-m)*(r-m)+(r-m)) := by
  obtain ⟨A,B,C,ha,hb,ca,cb,cc,hmid⟩ := windows hm S hs
  let P := (A ×ˢ B).filter (fun z => f z = c)
  let T := P.filter (fun z => ¬ z.1 < z.2)
  have tr : 2*T.card ≤ C.card*C.card + C.card := by
    apply triangle
    intro z hz
    obtain ⟨hp,hn⟩ := mem_filter.mp hz
    have h := hmid z (mem_filter.mp hp).1 (le_of_not_gt hn)
    exact ⟨h.1,h.2,le_of_not_gt hn⟩
  rw [cc] at tr
  have sub : P.filter (fun z => z.1 < z.2) ⊆ hits f S c := by
    intro z hz
    obtain ⟨hp,hl⟩ := mem_filter.mp hz
    obtain ⟨hab,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,hb hy⟩,hl,he⟩
  have ci := card_le_card sub
  have z := card_filter_add_card_filter_not (s:=P) (fun z => z.1 < z.2)
  have a : r*r ≤ 4*P.card := hf A ha B hb ca cb c
  unfold T at tr
  omega

def edits (f g : Cell → Bool) (S : Finset ℕ) :=
  (S ×ˢ S).filter (fun z => z.1 < z.2 ∧ f z ≠ g z)

theorem stable {r m : ℕ} (hm : m ≤ r) {S : Finset ℕ} (hs : S.card = m+r)
    {f g : Cell → Bool} (hf : balance f S r)
    (he : 4*(edits f g S).card + 2*((r-m)*(r-m)+(r-m)) < r*r) (c : Bool) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ g (x,y) = c := by
  by_contra hn
  have sub : hits f S c ⊆ edits f g S := by
    intro z hz
    obtain ⟨hp,hl,hc⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨hp,hl,fun eq => hn ⟨z.1,hx,z.2,hy,hl,eq.symm.trans hc⟩⟩
  have m1 := mass hm S hs hf c
  have m2 := card_le_card sub
  omega

theorem third {r e : ℕ} (hr : 25 ≤ r) (he : 72*e ≤ r*r) :
    4*e + 2*((r-((r+2)/3))*(r-((r+2)/3))+(r-((r+2)/3))) < r*r := by
  have h : 3*(r-((r+2)/3)) ≤ 2*r := by omega
  nlinarith [Nat.mul_le_mul h h]
#print axioms mass
#print axioms stable
end Overlap78

end

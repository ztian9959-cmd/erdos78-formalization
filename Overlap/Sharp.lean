module

public import Overlap

@[expose] public section

/-! Local sharpness up to the diagonal term. -/
open Finset
namespace Overlap78

def staircase (z : Cell) := decide (z.1 < z.2)

theorem obstruction {r m : ℕ} (S : Finset ℕ) (hs : S.card = m+r)
    (cut : r*r + 2*(r-m) ≤ 2*(r-m)*(r-m)) :
    balance staircase S r ∧ hits staircase S false = ∅ := by
  refine ⟨?_,?_⟩
  · intro A ha B hb ca cb c
    have sub : A ∪ B ⊆ S := union_subset ha hb
    have hu := card_le_card sub
    have hi := card_union_add_card_inter A B
    obtain ⟨C,hc,cc⟩ := exists_subset_card_eq (show r-m ≤ (A ∩ B).card by omega)
    have left := hc.trans inter_subset_left
    have right := hc.trans inter_subset_right
    let T := (C ×ˢ C).filter fun z => z.1 < z.2
    have size : r*r ≤ 4*T.card := by
      have lo := triangle ((C ×ˢ C).filter fun z => ¬ z.1 < z.2) C (by
        intro z hz
        obtain ⟨h1,h2⟩ := mem_filter.mp hz
        exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,le_of_not_gt h2⟩)
      have csum := card_filter_add_card_filter_not (s:=C ×ˢ C) (fun z => z.1 < z.2)
      rw [card_product,cc] at csum
      rw [cc] at lo
      rw [mul_assoc 2] at cut
      generalize hp : (C ×ˢ C).filter (fun z => z.1 < z.2) = P at csum
      have eq : T = P := hp
      rw [eq]
      have hr := show 2*((r-m)*(r-m)-P.card) ≤ (r-m)*(r-m)+(r-m) from by
        conv_lhs => rw [← csum,Nat.add_sub_cancel_left]
        convert lo using 4
      omega
    apply size.trans
    apply Nat.mul_le_mul_left
    cases c
    · apply card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
      intro z hz
      obtain ⟨hm,lt⟩ := mem_filter.mp hz
      obtain ⟨x,y⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨left y,right x⟩,
        decide_eq_false (not_lt_of_ge lt.le)⟩
    · apply card_le_card
      intro z hz
      obtain ⟨hm,lt⟩ := mem_filter.mp hz
      obtain ⟨x,y⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨left x,right y⟩,decide_eq_true lt⟩
  · ext z
    simp [hits,staircase]
#print axioms obstruction
end Overlap78

end

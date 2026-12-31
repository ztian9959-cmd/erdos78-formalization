module

public import FloorBound
public import JoinLi

@[expose] public section

/-! Actual witnesses from the verified Li assembly. -/
open ComplexityTheory Filter Erdos78
namespace Overlap78
theorem source : ∃ D : ℕ, ∃ f : Oracle, IsPolyTime f ∧ Flat f D :=
  OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.main
    fullSeed OMA.LeafB.Majority.Poly.Recur.Boost.leafB

theorem achieved : ∃ D : ℕ, 2 ≤ D ∧ ∃ p : Oracle,
    IsPolyTime p ∧ IsPolyTime (guard p) ∧ robust p D ∧
    ∀ᶠ n : ℕ in atTop, NoHomogeneousSet (stronglyExplicitGraph (guard p) n)
      (limit (n.size^D)) := by
  obtain ⟨D,f,hf,flat⟩ := source
  have cost := OMA.innerLi f hf
  exact ⟨D,necessary flat,_,cost,OMA.outerLi _ cost,
    liftFlat flat,clean (liftFlat flat)⟩
#print axioms source
#print axioms achieved
end Overlap78

end

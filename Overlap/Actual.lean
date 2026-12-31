module

public import FloorBound
public import Li.Complete

@[expose] public section

/-! Actual witnesses from the verified Li assembly. -/
open ComplexityTheory Filter Erdos78
namespace Overlap78
theorem source : ∃ D : ℕ, ∃ f : Oracle, IsPolyTime f ∧ Flat f D :=
  OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.main
    (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.main
      (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1.main
        (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main
          (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main Leaf01.OMA.solution Leaf02.OMA.solution Leaf03.OMA.solution)
          (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.main Leaf04.OMA.solution Leaf05.OMA.solution) Leaf06.OMA.solution) Leaf07.OMA.solution)
      (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1.main Leaf08.OMA.solution Leaf09.OMA.solution Leaf10.OMA.solution))
    (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1.main Leaf11.OMA.solution Leaf12.OMA.solution Leaf13.OMA.solution
      (OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1.main Leaf14.OMA.solution Leaf15.OMA.solution))

theorem achieved : ∃ D : ℕ, 2 ≤ D ∧ ∃ p : Oracle,
    IsPolyTime p ∧ IsPolyTime (guard p) ∧ robust p D ∧
    ∀ᶠ n : ℕ in atTop, NoHomogeneousSet (stronglyExplicitGraph (guard p) n)
      (limit (n.size^D)) := by
  obtain ⟨D,f,hf,flat⟩ := source
  have cost := Leaf16.OMA.solution f hf
  exact ⟨D,necessary flat,_,cost,Leaf17.OMA.solution _ cost,
    liftFlat flat,clean (liftFlat flat)⟩
#print axioms source
#print axioms achieved
end Overlap78

end

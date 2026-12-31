module

public import Mod2y137_Cohen
public import Mod2y139_FuelBound

@[expose] public section

/-! Concrete witnesses for the Cohen variant and the bounded RAM clock. -/
namespace Erdos78CZ16
open Filter ComplexityTheory BitstringEncoding Polynomial Erdos78

theorem loaded140 : params136 242 guvParams135 (64*X+250) :=
  clock136 (by decide) (guvParams135_spec 242)

noncomputable def concreteAdj140 := adj140 242 guvParams135 (64*X+250)

theorem concrete140 :
    IsPolyTime concreteAdj140 ∧
    ∀ᶠ n : ℕ in atTop, NoHomogeneousSet (explicitGraph concreteAdj140 n)
      ⌈(2 : ℝ) ^ (Real.log (Real.log n)) ^ (140 : ℝ)⌉₊ :=
  exponent140 (by decide) loaded140

theorem concreteFuel140 (a : List Bool × ℕ × ℕ) :
    let L := (bitEncode a).length
    clock139.eval L ≤ 252688 * (L+1)^6 ∧
    ∃ f s m, evalRAMB 242 (8*L) (front128 (program129 (.seq guvParams135 finish136)))
      (clock139.eval L) (bitEncode a) (List.replicate 243 0) [] = some (f,s,m) ∧
      (∀ j, s.getD j 0 ≤ 8*L) ∧ decide (s.getD 0 0 ≠ 0) = concreteAdj140 a := by
  intro L
  obtain ⟨f,s,m,e,b⟩ := fuel139 (by decide) loaded140 a
  refine ⟨clock139_bound L,f,s,m,e,b,?_⟩
  unfold concreteAdj140 adj140 out49 run49
  rw [← clock139_eq]
  simp only [space108,eval_mul,eval_ofNat,eval_X,e]

#print axioms Erdos78.erdos_78.variants.cohen
#print axioms concrete140
#print axioms concreteFuel140
end Erdos78CZ16

end

module

public import Mod2y135_GUVParams
public import Mod2y136_FinishPrep

@[expose] public section

/-! The two definitions and the Cohen statement below are taken from FormalConjectures/ErdosProblems/78.lean. -/
open Erdos78CZ16
open Filter Real ComplexityTheory

namespace Erdos78
def explicitGraph (adj : List Bool × ℕ × ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ adj (List.replicate n true, u, v)

def NoHomogeneousSet {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  G.CliqueFree m ∧ Gᶜ.CliqueFree m

theorem erdos_78.variants.cohen :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        NoHomogeneousSet (explicitGraph adj n) ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊ := by
  exact cohen136 (by decide : 242 ≤ 242)
    (clock136 (init := guvParams135) (by decide) (guvParams135_spec 242))

#print axioms erdos_78.variants.cohen
end Erdos78

end

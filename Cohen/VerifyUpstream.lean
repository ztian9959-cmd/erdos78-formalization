module

public import FormalConjectures.ErdosProblems.«78»
public import Mod2y135_GUVParams
public import Mod2y136_FinishPrep

@[expose] public section


/-!
# Upstream Statement Alignment for `Erdos78.erdos_78.variants.cohen`

Checks the Cohen proof against the declaration in
`FormalConjectures/ErdosProblems/78.lean` at the revision pinned by Lake.
-/

open Erdos78CZ16 Filter Real ComplexityTheory

namespace Audit78

theorem cohenProof : type_of% @Erdos78.erdos_78.variants.cohen := by
  exact cohen136 (by decide : 242 ≤ 242)
    (clock136 (init := guvParams135) (by decide) (guvParams135_spec 242))

#print axioms cohenProof

end Audit78

end

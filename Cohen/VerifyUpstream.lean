module

public import FormalConjectures.ErdosProblems.«78»
public import Mod2y135_GUVParams
public import Mod2y136_FinishPrep

@[expose] public section


/-!
# Upstream Statement Alignment for `Erdos78.erdos_78.variants.cohen`

Verifies definitional equality (`type_of%`) between the audited 207-module Cohen
formalization and the exact upstream declaration in `FormalConjectures/ErdosProblems/78.lean`
(commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).
-/

open Erdos78CZ16 Filter Real ComplexityTheory

namespace Audit78

theorem cohenProof : type_of% @Erdos78.erdos_78.variants.cohen := by
  exact cohen136 (by decide : 242 ≤ 242)
    (clock136 (init := guvParams135) (by decide) (guvParams135_spec 242))

#print axioms cohenProof

end Audit78

end

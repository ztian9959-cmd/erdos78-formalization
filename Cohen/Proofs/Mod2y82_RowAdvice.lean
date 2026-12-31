module

public import AG_RAMAdvice2
public import Mod2y80_CGLSupport

@[expose] public section

/-! Identify the advice produced by progPointAdvice with the row input. -/
namespace Erdos78CZ16

noncomputable def advice82 (a : ℕ)
    (x : Fin (2 ^ (wideField (a+8) * 2 ^ outerDx (a+8))))
    (y : Fin (2 ^ ((outerN (a+8)) ^ 40))) :=
  let k := a+8
  let n := outerN k
  let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (a+1) :=
    fun z => explicitBinFieldSeedEquiv (a+1) (binTruncProj (n^40) (6*3^(a+1)) z)
  let D := (wideField k * 2 ^ outerDx k) / (2*3^(a+1)) - 1
  let eX := (finPow2Cast (advice_hD_eq a)).trans (finPow2BinFieldVecEquiv (a+1) (D+1))
  let point : PublicTriple (a+1) → Fin (2 ^ (wideField k * 2 ^ outerDx k)) → BinField a :=
    fun u z => shortPoint (a+1) a D (advice_hle a) u (eX z)
  explicitAdviceCode a (pointAdvice pub point (explicitEnc a n) x y)

theorem row82 (a : ℕ) (ha : 46 ≤ a+8)
    (x : Fin (2 ^ (wideField (a+8) * 2 ^ outerDx (a+8))))
    (y : Fin (2 ^ ((outerN (a+8)) ^ 40))) :
    let k := a+8
    let W := explicitW k ha
    let G := explicitG k ha
    let p := binTruncProj ((outerN k)^40) (seedWidth (wideField k))
    let init := G (W (p y) x) y
    let last := cglIter2 W (explicitQ k ha) (explicitV k ha) G x y (advice82 a x y) init
    explicitRow a ha x y = (W last.1 x).val.testBit 0 := by
  intro k W G p init last
  rw [Nat.testBit_zero]
  rfl

#print axioms progPointAdvice_spec
#print axioms row82
end Erdos78CZ16

end

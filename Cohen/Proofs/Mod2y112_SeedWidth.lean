module

public import Mod2y110_Blocks
public import Mod2y64_PV

@[expose] public section

/-! Low seed bits of `rowSeed40` and the actual outer-extractor seed memory layout. -/
namespace Erdos78CZ16

/-- For a power-of-two modulus, `rowSeed40` keeps the row index's low bits:
`(rowSeed40 (2^b) i).val = i % 2^b`, so for `j < b` its `testBit` agrees with `i`. -/
theorem rowSeed40_testBit (b i j : ℕ) (hj : j < b) :
    (rowSeed40 (2^b) i).val.testBit j = i.testBit j := by
  change (i % 2^b).testBit j = i.testBit j
  rw [Nat.testBit_mod_two_pow]
  simp [hj]

/-- A `b`-bit memory block is the seed memory layout of `rowSeed40 (2^b) i`
exactly when it holds the low `b` bits of the row index `i`. -/
theorem block61_rowSeed40 (b i : ℕ) (m : List Bool) (a : ℕ) :
    Block61 m a b (rowSeed40 (2^b) i).val ↔ Block61 m a b i := by
  constructor
  · intro h j hj
    rw [← rowSeed40_testBit b i j hj]
    exact h j hj
  · intro h j hj
    rw [rowSeed40_testBit b i j hj]
    exact h j hj

/-- The actual outer-extractor seed: the low `guvSeedBits` bits of the row index. -/
theorem guvSeed_rowSeed40 (k : ℕ) (r : Fin (size57 k)) (j : ℕ)
    (hj : j < guvSeedBits (fullNMin k) (wy89 k) (fullE k)) :
    (rowSeed40 (2 ^ guvSeedBits (fullNMin k) (wy89 k) (fullE k)) r.val).val.testBit j =
      r.val.testBit j :=
  rowSeed40_testBit _ _ _ hj

/-- The actual GUV seed memory block is the low part of the row index. -/
theorem guvSeedBlock112 (k : ℕ) (r : Fin (size57 k))
    (m : List Bool) (a : ℕ) :
    Block61 m a (guvSeedBits (fullNMin k) (wy89 k) (fullE k))
        (rowSeed40 (2 ^ guvSeedBits (fullNMin k) (wy89 k) (fullE k)) r.val).val ↔
      Block61 m a (guvSeedBits (fullNMin k) (wy89 k) (fullE k)) r.val :=
  block61_rowSeed40 _ _ _ _

/-- The existing `seed62` decomposition, applied to the actual width
`guvSeedBits (fullNMin k) (wy89 k) (fullE k)` and seed `rowSeed40` of a row. -/
theorem guvSeed62 (k : ℕ) (m : List Bool) (a : ℕ) (r : Fin (size57 k))
    (h : Block61 m a (guvSeedBits (fullNMin k) (wy89 k) (fullE k)) r.val) :
    let e := fullE k
    let kF := guvKF (fullNMin k) (wy89 k) e
    let k0 := guvK0 (wy89 k) e
    let s := binSeedEquiv kF k0 (rowSeed40 (2 ^ guvSeedBits (fullNMin k) (wy89 k) e) r.val)
    MemBinField m (a + 6 * 3 ^ k0) kF s.1 ∧ Triple62 m a k0 s.2 := by
  intro e kF k0 s
  change Block61 m a (2 * 3 ^ kF + 6 * 3 ^ k0) r.val at h
  exact seed62 m a kF k0 r.val h

#print axioms rowSeed40_testBit
#print axioms block61_rowSeed40
#print axioms guvSeed_rowSeed40
#print axioms guvSeedBlock112
#print axioms guvSeed62
end Erdos78CZ16

end

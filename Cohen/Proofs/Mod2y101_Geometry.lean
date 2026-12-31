module

public import Mod2y100_Run

@[expose] public section

/-! Linear workspace beyond an arbitrary base address for one packed row. -/
namespace Erdos78CZ16

theorem geometry101 (k L X : ℕ) (hk : 46 ≤ k)
    (hx : wx89 k ≤ L) (hy : wy89 k ≤ L) :
    let Y := X + wx89 k
    let D := Y + wy89 k
    let Z := D + outerN k / 256
    let J := Z + wq89 k
    let K := J + ws89 k
    let A := K + ws89 k
    A + 84*(2*wideField k)^3 ≤ X + 7*L := by
  have hn := inner_large k hk
  have np : 0 < outerN k := by omega
  have q : wq89 k ≤ L := (Nat.pow_le_pow_right np (by decide : 32 ≤ 40)).trans hy
  have s : ws89 k ≤ L := calc
    _ ≤ 16*(outerN k)^4 := (inner_seed_sizes k).2.2
    _ ≤ outerN k*(outerN k)^4 := Nat.mul_le_mul_right _ (by omega)
    _ = (outerN k)^5 := by ring
    _ ≤ L := (Nat.pow_le_pow_right np (by decide : 5 ≤ 40)).trans hy
  have n := (Nat.le_self_pow (by decide : 40 ≠ 0) (outerN k)).trans hy
  have small : 84*(2*wideField k)^3 ≤ L := calc
    _ = 672*(wideField k)^3 := by ring
    _ ≤ 64^3*(wideField k)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (outerN k)^21 := by rw [← mul_pow,wide_identity,← pow_mul]
    _ ≤ L := (Nat.pow_le_pow_right np (by decide : 21 ≤ 40)).trans hy
  dsimp only
  omega

#print axioms geometry101
end Erdos78CZ16

end

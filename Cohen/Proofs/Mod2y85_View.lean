module

public import Mod2y84_Extract
public import Mod2y61_Layout

@[expose] public section

/-! Read the high seed of a packed G output directly, while Q consumes the whole block. -/
namespace Erdos78CZ16

theorem view85 (k : ℕ) (hk : 46 ≤ k) (m : List Bool) (a : ℕ)
    (q : Fin (2^seedWidth (wideField k)) × Fin (2^((outerN k)^32-seedWidth (wideField k)))) :
    MemBits m a ((outerN k)^32) (explicitPDEquiv k hk q).val ↔
    MemBits m (a+((outerN k)^32-seedWidth (wideField k))) (seedWidth (wideField k)) q.1.val ∧
    MemBits m a ((outerN k)^32-seedWidth (wideField k)) q.2.val := by
  let H := seedWidth (wideField k)
  let L := (outerN k)^32-H
  let x := (finPow2ProdEquiv H L).symm q
  have he : H+L = (outerN k)^32 := Nat.add_sub_of_le (inner_spaces k hk).1
  have eq := split61 (m:=m) (a:=a) (H:=H) (L:=L) x
  rw [show finPow2ProdEquiv H L x = q from Equiv.apply_symm_apply _ _] at eq
  change Block61 m a ((outerN k)^32) x.val ↔ _
  conv_lhs => arg 3; rw [← he]
  exact eq

theorem prefix85 (k : ℕ) (hk : 46 ≤ k) (m : List Bool) (a : ℕ)
    (y : Fin (2^((outerN k)^40))) (hy : MemBits m a ((outerN k)^40) y.val) :
    MemBits m a (seedWidth (wideField k))
      (binTruncProj ((outerN k)^40) (seedWidth (wideField k)) y).val := by
  intro j hj
  have le := (inner_spaces k hk).1.trans (Nat.pow_le_pow_right
    (by unfold outerN; positivity) (by decide : 32 ≤ 40))
  change _ = (y.val % 2^seedWidth (wideField k)).testBit j
  rw [hy j (hj.trans_le le),Nat.testBit_mod_two_pow]
  simp [hj]

#print axioms view85
#print axioms prefix85
end Erdos78CZ16


end

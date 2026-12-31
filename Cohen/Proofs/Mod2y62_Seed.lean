module

public import Mod2y61_Layout

@[expose] public section

/-! Field offsets of the GUV seed and the final tower output. -/
namespace Erdos78CZ16

def Triple62 (m : List Bool) (a k : ℕ) (s : BinFieldSeed k) : Prop :=
  let D := 2*3^k
  MemBinField m (a+(D+D)) k s.1 ∧ MemBinField m (a+D) k s.2.1 ∧ MemBinField m a k s.2.2

theorem triple62 (m : List Bool) (a k : ℕ) (x : Fin (2^(6*3^k))) :
    Triple62 m a k (explicitBinFieldSeedEquiv k x) ↔ Block61 m a (6*3^k) x.val := by
  let D := 2*3^k
  have he : 6*3^k = D+(D+D) := by unfold D; omega
  let y := finPow2Cast he x
  let t := finPow2ProdEquiv D (D+D) y
  let u := finPow2ProdEquiv D D t.2
  change (MemBinField m (a+(D+D)) k (natToBinFieldEquiv k t.1) ∧
    MemBinField m (a+D) k (natToBinFieldEquiv k u.1) ∧
    MemBinField m a k (natToBinFieldEquiv k u.2)) ↔ _
  rw [field61,field61,field61]
  conv_rhs => arg 3; rw [he]
  exact ((split61 (m:=m) (a:=a) (H:=D) (L:=D+D) y).trans
    (and_congr_right fun _ => split61 (H:=D) (L:=D) t.2)).symm

theorem seed62 (m : List Bool) (a k b r : ℕ)
    (h : Block61 m a (2*3^k+6*3^b) r) :
    let s := binSeedEquiv k b (rowSeed40 (2^(2*3^k+6*3^b)) r)
    MemBinField m (a+6*3^b) k s.1 ∧ Triple62 m a b s.2 := by
  let x := rowSeed40 (2^(2*3^k+6*3^b)) r
  have hx : Block61 m a (2*3^k+6*3^b) x.val := by
    intro j hj
    change _ = (r%2^(2*3^k+6*3^b)).testBit j
    rw [Nat.testBit_mod_two_pow,h j hj]
    simp [hj]
  obtain ⟨hi,lo⟩ := (split61 (H:=2*3^k) (L:=6*3^b) x).mp hx
  exact ⟨(field61 k _ m _).mpr hi,(triple62 m a b _).mpr lo⟩

theorem output62 (m : List Bool) (a b T W : ℕ) (s : BinFieldSeed (b+T+1))
    (h : Triple62 m a (b+T+1) s) (hw : W ≤ 18*3^(b+T)) :
    Block61 m a W (binTruncProj (18*3^(b+T)) W (binOutputEquiv b T s)).val := by
  let x := (explicitBinFieldSeedEquiv (b+T+1)).symm s
  have hx := (triple62 m a (b+T+1) x).mp (by simpa [x] using h)
  intro j hj
  change _ = (x.val % 2^W).testBit j
  rw [Nat.testBit_mod_two_pow,hx j (by rw [pow_succ]; omega)]
  simp [hj]

#print axioms triple62
#print axioms seed62
#print axioms output62
end Erdos78CZ16

end

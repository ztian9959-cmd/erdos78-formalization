module

public import Mod2y56_Pack

@[expose] public section

/-! Concrete row interface for the explicit coloring. -/
namespace Erdos78CZ16

def count57 (k : ℕ) := fullP k - loss45 (fullP k) (fullD k)
noncomputable def size57 (k : ℕ) := count57 k * explicitPrime (fullP k)

theorem width57 (k : ℕ) (hk : 210 ≤ k) :
    Nat.clog 2 (size57 k) ≤ (outerN k)^40 := by
  let P := fullP k
  let n := outerN k
  let l := loss45 P (fullD k)
  have hr : Nat.clog 2 (n+1)+(P+3)*(32*2^l+1) ≤ n/65536 :=
    (full_params_ok k hk).2.2.2.2.2.2
  have h1 : P+3 ≤ (P+3)*(32*2^l+1) := Nat.le_mul_of_pos_right _ (by positivity)
  have hn : n ≤ n^40 := (pow_one n).symm.le.trans
    (Nat.pow_le_pow_right (by unfold n outerN; positivity) (by decide))
  have hp := (explicitPrime_spec P).2.2
  have hw : count57 k ≤ 2^P := (Nat.sub_le P l).trans Nat.lt_two_pow_self.le
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine (Nat.mul_le_mul hw hp).trans ?_
  rw [← pow_succ',← pow_add]
  change 2 ^ _ ≤ 2 ^ (n^40)
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def rowArg57 (k : ℕ) (hk : 210 ≤ k)
    (y : Fin (2^guvInputBits (fullNMin k) ((outerN k)^40) (fullE k)))
    (r : Fin (size57 k)) : Fin (2^((outerN k)^40)) :=
  let W := (outerN k)^40
  let L := W - Nat.clog 2 (size57 k)
  let S := 2^guvSeedBits (fullNMin k) W (fullE k)
  haveI : NeZero S := ⟨by positivity⟩
  let E := guvTargetExt (fullNMin k) W (fullE k) (full_params_ok k hk).2.1
  packNonPow2 (size57 k) W (width57 k hk) (r,binTruncProj W L (E (rowSeed40 S r.val) y))

theorem color57 (i : ℕ) (hi : 210 ≤ i+8)
    (x : Fin (2^(wideField (i+8)*2^outerDx (i+8))))
    (y : Fin (2^guvInputBits (fullNMin (i+8)) ((outerN (i+8))^40) (fullE (i+8)))) :
    let k := i+8
    let p := explicitPrime (fullP k)
    letI : Fact p.Prime := ⟨(explicitPrime_spec (fullP k)).1⟩
    explicitColorOf i hi x y = depth3ResilientBool (rsPartIndexed p (fullD k) (count57 k))
      (fun r => explicitRow i (by omega) x (rowArg57 k hi y r)) := by
  rfl

#print axioms width57
#print axioms color57
end Erdos78CZ16

end

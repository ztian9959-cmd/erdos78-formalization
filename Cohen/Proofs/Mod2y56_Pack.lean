module

public import Mod2y55_Pipeline

@[expose] public section

/-! Read packed row arguments from adjacent little-endian bit blocks. -/
namespace Erdos78CZ16

theorem packed56 {M W : ℕ} (hW : Nat.clog 2 M ≤ W) (r : Fin M)
    (y : Fin (2^W)) (j : ℕ) :
    (packNonPow2 M W hW (r,binTruncProj W (W-Nat.clog 2 M) y)).val.testBit j =
    if j < W-Nat.clog 2 M then y.val.testBit j else r.val.testBit (j-(W-Nat.clog 2 M)) := by
  let L := W-Nat.clog 2 M
  change (r.val*2^L + y.val % 2^L).testBit j = _
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)),
    Nat.testBit_mod_two_pow]
  by_cases h : j < L <;> simp [h,L] at *

def read56 (dst base idx : ℕ) : RAMProg :=
  .seq (progAdd dst base idx) (progReadMem dst dst)

theorem read56_spec {M W : ℕ} (hW : Nat.clog 2 M ≤ W) (r : Fin M)
    (y : Fin (2^W)) (R B dst base idx a : ℕ) (i m : List Bool) (s : List ℕ)
    (hd : dst < R+1) (hb : base < R+1) (hj : idx < R+1)
    (hs : s.length = R+1) (hreg : RegsBound R B s) (ha : s.getD base 0 = a)
    (haddr : a+W ≤ B) (hjw : s.getD idx 0 < W)
    (lo : ∀ j < W-Nat.clog 2 M, m.getD (a+j) false = y.val.testBit j)
    (hi : ∀ j < Nat.clog 2 M, m.getD (a+(W-Nat.clog 2 M)+j) false = r.val.testBit j) :
    let j := s.getD idx 0
    let v := (packNonPow2 M W hW (r,binTruncProj W (W-Nat.clog 2 M) y)).val.testBit j
    ∃ t, evalRAMB R B (read56 dst base idx) 2 i s m = some (0,t,m) ∧
      RegsBound R B t ∧ t.length = R+1 ∧ decide (t.getD dst 0 ≠ 0) = v ∧
      ∀ l, l ≠ dst → t.getD l 0 = s.getD l 0 := by
  intro j v
  have hread : m.getD (a+j) false = v := by
    unfold v
    rw [packed56]
    split
    · apply lo; assumption
    · change j < W at hjw
      rw [← hi _ (by omega),show a+(W-Nat.clog 2 M)+(j-(W-Nat.clog 2 M)) = a+j by omega]
  have hds : dst < s.length := by omega
  have ad := evalRAMB_add (f := 1) (i := i) (m := m) hd hb hj hreg
  rw [ha] at ad
  have h1 := regsBound_set hreg dst (a+j) (by unfold j; omega)
  have rd := evalRAMB_readMem (f := 0) (i := i) (m := m) hd hd h1
  rw [getD_set_eq_of_lt _ _ _ hds,hread] at rd
  refine ⟨_,evalRAMB_seq ad rd,regsBound_set h1 _ _ ?_,by simp [hs],?_,?_⟩
  · split <;> omega
  · rw [getD_set_eq_of_lt _ _ _ (by simp [hds])]
    cases v <;> simp
  · intro l hl
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm hl),getD_set_ne_of_ne _ _ _ _ (Ne.symm hl)]

#print axioms packed56
#print axioms read56_spec
end Erdos78CZ16

end

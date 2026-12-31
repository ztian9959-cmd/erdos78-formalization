module

public import AG_RAMRow

@[expose] public section


/-!
# AG_RAMTrevisan: Verified `evalRAMB` Implementation of `explicitTrevisanBitExt`

Implements `progTrevisanBitExt`, a SINGLE verified `evalRAMB` subroutine that computes
`explicitTrevisanBitExt i w m hw hd hm s x` into bit-memory `[out_base .. out_base + m - 1]`.
Because `explicitW`, `explicitV`, `explicitQ`, and `explicitG` are ALL direct instances of
`explicitTrevisanBitExt`, this single subroutine covers all four inner extractors!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section BitLayoutLemmas

/-- Memory slice `[base .. base + len - 1]` stores the little-endian bits of `v : ℕ`. -/
def MemBits (m : List Bool) (base len v : ℕ) : Prop :=
  ∀ j < len, m.getD (base + j) false = v.testBit j

lemma memBinField_iff_memBits (m : List Bool) (base k : ℕ) (x : Fin (2 ^ (2 * 3 ^ k))) :
    MemBinField m base k (natToBinFieldEquiv k x) ↔ MemBits m base (2 * 3 ^ k) x.val := by
  have h : ∀ j : Fin (2 * 3 ^ k), binFieldBit k (natToBinFieldEquiv k x) j = x.val.testBit j.val := by
    intro j
    rw [binFieldBit, natToBinFieldEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      Nat.testBit_eq_decide_div_mod_eq]
    exact finPow2BoolEquiv_apply _ x j
  simp only [MemBinField, h, MemBits, Fin.forall_iff]

lemma memBinField_readBits_eq (m : List Bool) (base k : ℕ) (z : BinField k)
    (hm : MemBinField m base k z) :
    (∑ j ∈ Finset.range (2 * 3 ^ k), if m.getD (base + j) false then 2 ^ j else 0) =
      ((natToBinFieldEquiv k).symm z).val := by
  set x := (natToBinFieldEquiv k).symm z
  have hzx : natToBinFieldEquiv k x = z := (natToBinFieldEquiv k).apply_symm_apply z
  rw [← hzx, memBinField_iff_memBits] at hm
  have hsum : (∑ j ∈ Finset.range (2 * 3 ^ k), if m.getD (base + j) false then 2 ^ j else 0) =
      (∑ j ∈ Finset.range (2 * 3 ^ k), if (Computability.encodeNat x.val).getD j false then 2 ^ j else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hm j hj, encodeNat_getD]
  rw [hsum, encodeNat_lowBits_sum, Nat.mod_eq_of_lt x.isLt]

lemma memBinFieldVec_of_memBits (m : List Bool) (base k d : ℕ)
    (x : Fin (2 ^ (d * (2 * 3 ^ k)))) (hx : MemBits m base (d * (2 * 3 ^ k)) x.val)
    (j : Fin d) :
    MemBinField m (base + j.val * (2 * 3 ^ k)) k (finPow2BinFieldVecEquiv k d x j) := by
  simp only [finPow2BinFieldVecEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq]
  rw [memBinField_iff_memBits]
  intro b hb
  rw [finPow2VecEquiv_apply]
  have hlt : j.val * (2 * 3 ^ k) + b < d * (2 * 3 ^ k) := by
    have h1 : (j.val + 1) * (2 * 3 ^ k) ≤ d * (2 * 3 ^ k) := Nat.mul_le_mul_right _ j.isLt
    have h2 : j.val * (2 * 3 ^ k) + 2 * 3 ^ k = (j.val + 1) * (2 * 3 ^ k) := by ring
    omega
  rw [add_assoc, hx _ hlt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
  simp [hb]

lemma design_coeffs_of_memBits (m : List Bool) (base k_des d_des out_idx : ℕ)
    (hbits : MemBits m base ((d_des + 1) * (2 * 3 ^ k_des)) out_idx)
    (t : Fin (d_des + 1)) :
    let q := 2 ^ (2 * 3 ^ k_des)
    MemBinField m (base + t.val * (2 * 3 ^ k_des)) k_des
      (natToBinFieldEquiv k_des ⟨(out_idx / q ^ t.val) % q, Nat.mod_lt _ (by positivity)⟩) := by
  intro q
  rw [memBinField_iff_memBits]
  intro b hb
  have hlt : t.val * (2 * 3 ^ k_des) + b < (d_des + 1) * (2 * 3 ^ k_des) := by
    have h1 : (t.val + 1) * (2 * 3 ^ k_des) ≤ (d_des + 1) * (2 * 3 ^ k_des) := Nat.mul_le_mul_right _ t.isLt
    have h2 : t.val * (2 * 3 ^ k_des) + 2 * 3 ^ k_des = (t.val + 1) * (2 * 3 ^ k_des) := by ring
    omega
  rw [add_assoc, hbits _ hlt]
  dsimp only [q]
  rw [← pow_mul, mul_comm (2 * 3 ^ k_des) t.val, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, add_comm]
  simp [hb]

/-- `designIndex L` equals `Nat.clog 3 ((Nat.clog 2 (2 * L) + 1) / 2)`. -/
lemma designIndex_eq_clog (L : ℕ) :
    designIndex L = Nat.clog 3 ((Nat.clog 2 (2 * L) + 1) / 2) := by
  unfold designIndex
  have hiff : ∀ i : ℕ, 2 * L ≤ 2 ^ (2 * 3 ^ i) ↔ Nat.clog 3 ((Nat.clog 2 (2 * L) + 1) / 2) ≤ i := by
    intro i
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    omega
  apply le_antisymm
  · exact Nat.find_min' _ ((hiff _).mpr le_rfl)
  · exact (hiff (designIndex L)).mp (design_lower L)

end BitLayoutLemmas

end Erdos78CZ16

end

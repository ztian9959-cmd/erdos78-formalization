module

public import Mod2y60_Prepare
public import AG_RAMBinField

@[expose] public section

/-! Little-endian views of explicit field encodings. -/
namespace Erdos78CZ16

def Block61 (m : List Bool) (a W v : ℕ) : Prop :=
  ∀ j < W, m.getD (a+j) false = v.testBit j

theorem field61 (k : ℕ) (x : Fin (2^(2*3^k))) (m : List Bool) (a : ℕ) :
    MemBinField m a k (natToBinFieldEquiv k x) ↔ Block61 m a (2*3^k) x.val := by
  have h (j : Fin (2*3^k)) :
      binFieldBit k (natToBinFieldEquiv k x) j = x.val.testBit j.val := by
    rw [binFieldBit,natToBinFieldEquiv,Equiv.trans_apply,Equiv.symm_apply_apply,
      Nat.testBit_eq_decide_div_mod_eq]
    exact finPow2BoolEquiv_apply _ x j
  simp only [MemBinField,h,Block61,Fin.forall_iff]

theorem split61 {m : List Bool} {a H L : ℕ} (x : Fin (2^(H+L))) :
    Block61 m a (H+L) x.val ↔
      Block61 m (a+L) H (finPow2ProdEquiv H L x).1.val ∧
      Block61 m a L (finPow2ProdEquiv H L x).2.val := by
  change Block61 m a (H+L) x.val ↔ Block61 m (a+L) H (x.val/2^L) ∧
    Block61 m a L (x.val%2^L)
  constructor
  · intro h
    constructor
    · intro j hj
      rw [Nat.testBit_div_two_pow,show a+L+j = a+(j+L) by omega,h _ (by omega)]
    · intro j hj
      rw [Nat.testBit_mod_two_pow,h _ (by omega)]
      simp [hj]
  · rintro ⟨hi,lo⟩ j hj
    by_cases hl : j < L
    · simpa [Nat.testBit_mod_two_pow,hl] using lo j hl
    · have e := hi (j-L) (by omega)
      rw [Nat.testBit_div_two_pow,show a+L+(j-L) = a+j by omega,
        Nat.sub_add_cancel (by omega)] at e
      exact e

theorem input61 (k r : ℕ) (x : Fin (2^(2*3^(k+r)))) (m : List Bool) (a : ℕ)
    (h : Block61 m a (2*3^(k+r)) x.val) (j : Fin (3^r)) :
    MemBinField m (a+j.val*(2*3^k)) k (binInputEquiv k r x j) := by
  let D := 2*3^k
  have he : 2*3^(k+r) = 3^r*D := by unfold D; rw [pow_add]; ring
  let y := finPow2Cast he x
  change MemBinField m _ k (natToBinFieldEquiv k (finPow2VecEquiv (3^r) D y j))
  rw [field61,finPow2VecEquiv_apply]
  intro l hl
  change l < D at hl
  have hj := Nat.mul_le_mul_right D j.isLt
  rw [Nat.succ_mul] at hj
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  change m.getD (a+j.val*D+l) false = (decide (l<D) && x.val.testBit (l+j.val*D))
  rw [show a+j.val*D+l = a+(l+j.val*D) by omega,h _ (by omega)]
  simp [hl]

#print axioms field61
#print axioms split61
#print axioms input61
end Erdos78CZ16

end

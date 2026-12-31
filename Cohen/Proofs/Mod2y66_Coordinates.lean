module

public import Mod2y65_Square
public import AG_RAMBinField3

@[expose] public section

/-! Coefficient arrays for the actual binary-field PV coordinates. -/
namespace Erdos78CZ16
open Polynomial

noncomputable def slots66 (r : ℕ) : Fin (3^r) ≃ Fin (3^r) :=
  Equiv.ofBijective slot65 (perm65 _ (Odd.pow (by decide : Odd 3)))

noncomputable def array66 (k r : ℕ) (c : Fin (3^r) → BinField k) :
    ℕ → Fin (3^r) → BinField k
  | 0 => c
  | n+1 => fun j => scatter65 (binFieldGen k) (array66 k r c n) ((slots66 r).symm j)

theorem write66 (k r : ℕ) (c : Fin (3^r) → BinField k) (n : ℕ) (j : Fin (3^r)) :
    array66 k r c (n+1) (slot65 j) = scatter65 (binFieldGen k) (array66 k r c n) j := by
  change array66 k r c (n+1) (slots66 r j) = _
  simp only [array66,Equiv.symm_apply_apply]

theorem array66_eq (k r : ℕ) (c : Fin (3^r) → BinField k) (n : ℕ) :
    squares64 (binFieldBinomial k r) (∑ j, C (c j)*X^j.val) n =
      ∑ j, C (array66 k r c n j)*X^j.val := by
  induction n with
  | zero =>
    rw [squares64,array66]
    apply (modByMonic_eq_self_iff (binFieldBinomial_monic k r)).mpr
    rw [degree_eq_natDegree (binFieldBinomial_monic k r).ne_zero,binFieldBinomial_natDegree]
    generalize (Finset.univ : Finset (Fin (3^r))) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,degree_zero]; exact WithBot.bot_lt_coe _
    | @insert j s h ih =>
      rw [Finset.sum_insert h]
      exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast j.isLt)) ih)
  | succ n ih =>
    let : CharP (BinField k) 2 := CharP.of_ringHom_of_ne_zero
      (Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k})) 2 (by decide)
    rw [squares64,ih,binFieldBinomial,square65 _ _ (by positivity)]
    refine Fintype.sum_equiv (slots66 r) _ _ ?_
    intro j
    change _ = C (array66 k r c (n+1) (slot65 j))*X^(slot65 j).val
    rw [write66]

theorem coordinate66 (k r d m : ℕ) (c : Fin (3^r) → BinField k) (x : BinField k) (j : Fin m) :
    (pvEval (binFieldBinomial k r) (2^d) m (∑ l, C (c l)*X^l.val) x).2 j =
      ∑ l, array66 k r c (d*j.val) l * x^l.val := by
  simp only [pvEval,pv64 _ _ (binFieldBinomial_monic k r),array66_eq,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]



theorem horner66 (k r d m : ℕ) (c : Fin (3^r) → BinField k) (x : BinField k) (j : Fin m)
    (u : List Bool) (a : ℕ)
    (h : MemBinField u a k (∑ l, array66 k r c (d*j.val) l * x^l.val)) :
    MemBinField u a k ((pvEval (binFieldBinomial k r) (2^d) m (∑ l, C (c l)*X^l.val) x).2 j) := by
  rwa [coordinate66]

#print axioms progHornerEval_spec
#print axioms horner66
#print axioms write66
#print axioms array66_eq
#print axioms coordinate66
end Erdos78CZ16



end

module

public import Mod2y64_PV

@[expose] public section

/-! In characteristic two, a square modulo X^D-g is a permutation with a conditional factor. -/
namespace Erdos78CZ16
open Polynomial

def slot65 {D : ℕ} (j : Fin D) : Fin D :=
  ⟨if 2*j.val < D then 2*j.val else 2*j.val-D,by split <;> omega⟩

theorem perm65 (D : ℕ) (ho : Odd D) : Function.Bijective (@slot65 D) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  obtain ⟨n,hn⟩ := ho
  have e := congrArg Fin.val h
  simp only [slot65] at e
  apply Fin.ext
  split_ifs at e <;> omega

variable {F : Type} [Field F] [CharP F 2]

noncomputable def scatter65 {D : ℕ} (g : F) (c : Fin D → F) (j : Fin D) :=
  if 2*j.val < D then c j ^ 2 else c j ^ 2 * g

theorem square65 {D : ℕ} (g : F) (c : Fin D → F) (hD : 0 < D) :
    ((∑ j : Fin D, C (c j) * X ^ j.val)^2) %ₘ (X^D-C g) =
    ∑ j : Fin D, C (scatter65 g c j) * X ^ (slot65 j).val := by
  let E := X^D-C g
  let A := AdjoinRoot.mk E
  have hE : E.Monic := monic_X_pow_sub_C g hD.ne'
  have ha : A X ^ D = A (C g) := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_sub]
    exact AdjoinRoot.mk_self
  let q := ∑ j : Fin D, C (scatter65 g c j) * X ^ (slot65 j).val
  have hq : q.degree < E.degree := by
    rw [degree_eq_natDegree hE.ne_zero]
    unfold E
    rw [natDegree_X_pow_sub_C]
    unfold q
    generalize (Finset.univ : Finset (Fin D)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sum_insert h]
      exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast (slot65 j).isLt)) ih)
  have hs : (∑ j : Fin D, C (c j) * X ^ j.val)^2 =
      ∑ j : Fin D, (C (c j) * X ^ j.val)^2 := by
    generalize (Finset.univ : Finset (Fin D)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,add_pow_char,ih]
  rw [hs]
  refine (modByMonic_eq_of_dvd_sub (p₂:=q) hE ?_).trans ((modByMonic_eq_self_iff hE).mpr hq)
  rw [← AdjoinRoot.mk_eq_mk]
  change A _ = A q
  unfold q
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [slot65,scatter65,map_mul,map_pow,mul_pow,← pow_mul]
  split
  · rw [Nat.mul_comm j.val 2,map_pow C,map_pow A]
  · rename_i h
    rw [map_mul,map_mul,map_pow C,map_pow A,Nat.mul_comm j.val 2,
      show 2*j.val = D+(2*j.val-D) by omega,pow_add,ha]
    rw [Nat.add_sub_cancel_left,mul_assoc]

#print axioms perm65
#print axioms square65
end Erdos78CZ16



end

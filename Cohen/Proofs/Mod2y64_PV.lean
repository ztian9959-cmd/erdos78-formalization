module

public import Mod2y63_SeedRAM

@[expose] public section

/-! Fixed-width modular squaring for the Parvaresh–Vardy coordinates. -/
namespace Erdos78CZ16
open Polynomial

variable {F : Type} [Field F]

lemma rem64 (E f : F[X]) :
    AdjoinRoot.mk E (f %ₘ E) = AdjoinRoot.mk E f := by
  have h := congrArg (AdjoinRoot.mk E) (modByMonic_add_div f E)
  simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using h

noncomputable def squares64 (E f : F[X]) : ℕ → F[X]
  | 0 => f %ₘ E
  | n+1 => ((squares64 E f n)^2) %ₘ E

theorem squares64_eq (E f : F[X]) (hE : E.Monic) (n : ℕ) :
    squares64 E f n = (f^(2^n)) %ₘ E := by
  induction n with
  | zero => simp [squares64]
  | succ n ih =>
    rw [squares64,ih,pow_succ 2 n,pow_mul]
    apply modByMonic_eq_of_dvd_sub hE
    rw [← AdjoinRoot.mk_eq_mk,map_pow,map_pow,rem64]

theorem pv64 (E f : F[X]) (hE : E.Monic) (d j : ℕ) :
    pvPoly E (2^d) f j = squares64 E f (d*j) := by
  rw [squares64_eq E f hE,pvPoly,pow_mul]

theorem width64 (k r : ℕ) (f : (BinField k)[X]) :
    (f %ₘ binFieldBinomial k r).natDegree < 3^r := by
  have h := degree_modByMonic_lt f (binFieldBinomial_monic k r)
  by_cases hz : f %ₘ binFieldBinomial k r = 0
  · rw [hz,natDegree_zero]; positivity
  rw [degree_eq_natDegree hz,degree_eq_natDegree (binFieldBinomial_monic k r).ne_zero,
    binFieldBinomial_natDegree] at h
  exact_mod_cast h

theorem eval64 (k r d m : ℕ) (f : (BinField k)[X]) (x : BinField k) (j : Fin m) :
    (pvEval (binFieldBinomial k r) (2^d) m f x).2 j =
    ∑ l ∈ Finset.range (3^r),
      (squares64 (binFieldBinomial k r) f (d*j.val)).coeff l * x^l := by
  simp only [pvEval,pv64 _ _ (binFieldBinomial_monic k r)]
  apply eval_eq_sum_range'
  rw [squares64_eq _ _ (binFieldBinomial_monic k r)]
  exact width64 k r _

#print axioms squares64_eq
#print axioms pv64
#print axioms width64
#print axioms eval64
end Erdos78CZ16


end

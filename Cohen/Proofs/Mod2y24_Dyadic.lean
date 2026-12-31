module

public import Mod2y23_PointAffine
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos78CZ16

theorem dyadic_tail (B w s : ℕ) (hm : (B:ℝ)*(1/2^w) ≤ (s:ℝ)/8) :
    tailCost B w s ≤ 1/(2:ℝ)^s := by
  unfold tailCost
  calc
    _ ≤ ((s:ℝ)/8)^s / s.factorial := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    _ = ((s:ℝ)^s / s.factorial) / 8^s := by rw [div_pow, div_right_comm]
    _ ≤ (4:ℝ)^s / 8^s := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (Real.pow_div_factorial_le_exp s (by positivity : (0:ℝ) ≤ s) s).trans ?_
      rw [← mul_one (s:ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
    _ = _ := by rw [← div_pow, show (4:ℝ)/8 = 1/2 by norm_num, one_div, inv_pow, one_div]

theorem clean_exp_bits (x : ℝ) (m : ℕ) (h : (m:ℝ) ≤ x) :
    Real.exp (-x) ≤ 1/(2:ℝ)^m := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (Real.exp_le_exp.mpr h)
  rw [← mul_one (m:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem shrunk_exp_bits (x : ℝ) (m : ℕ) (h : x ≤ (m:ℝ)) :
    1/(2:ℝ)^(2*m) ≤ Real.exp (-x) := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [← mul_one (m:ℝ), Real.exp_nat_mul, pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _


theorem dyadic_budget (R B q w s L : ℕ) (ε : ℝ)
    (hR : R ≤ 2^L) (hw : 1 ≤ w)
    (hs : 2*L+3 ≤ s)
    (hc : ((L+2:ℕ):ℝ) ≤ ((B-q:ℕ):ℝ)*(1/2^w))
    (hm : (B:ℝ)*(1/2^(w-1)) ≤ (s:ℝ)/8)
    (hq : (q:ℝ)*(1/2^(w-1)) ≤ 1/2)
    (he : ε*((B:ℝ)+1)^s ≤ 1/2^s)
    (hs' : 8 ≤ s) :
    TribesBudget R B q w s ε := by
  have hp : (1:ℝ)/2^w ≤ 1/2^(w-1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have htail := dyadic_tail B (w-1) s hm
  have ht := dyadic_tail B w s ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hm)
  constructor
  · have hl := clean_exp_bits _ _ hc
    rw [neg_mul]
    have small : (1:ℝ)/2^s ≤ 1/2^(L+2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have r : (R:ℝ) ≤ 2^L := by exact_mod_cast hR
    have bound : (R:ℝ)*(3*(1/2^(L+2))) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right r (by positivity)) ?_
      rw [pow_add]
      field_simp
      norm_num
    apply lt_of_le_of_lt _ bound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · have hh : 2*(B:ℝ)*(1/2^w) ≤ ((s/4:ℕ):ℝ) := by
      have eq : (2:ℝ)^w = 2^(w-1)*2 := by
        conv => lhs; rw [← Nat.sub_add_cancel hw, pow_succ]
      rw [eq]
      have hnat : s ≤ 4*(s/4)+3 := by omega
      have hreal : (s:ℝ) ≤ 4*((s/4:ℕ):ℝ)+3 := by exact_mod_cast hnat
      have h8 : (8:ℝ) ≤ s := by exact_mod_cast hs'
      rw [show 2*(B:ℝ)*(1/(2^(w-1)*2)) = (B:ℝ)*(1/2^(w-1)) by ring]
      linarith
    have hl := shrunk_exp_bits _ _ hh
    rw [neg_mul,neg_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul hl (show (1:ℝ)/2 ≤ 1-q*(1/2^(w-1)) by linarith)
      (by norm_num) (Real.exp_pos _).le)
    have small : (1:ℝ)/2^s ≤ 1/2^(2*(s/4)+3) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [pow_add] at small
    rw [show (1:ℝ)/(2^(2*(s/4))*2^3) = (1/2^(2*(s/4)))/8 by ring] at small
    have hpos : (0:ℝ) < 1/2^(2*(s/4)) := by positivity
    linarith

end Erdos78CZ16

end

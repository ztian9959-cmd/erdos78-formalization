module

public import Mod2y32_Condenser

@[expose] public section

namespace Erdos78CZ16

theorem inner_volume (n : ℕ) (hn : 2^33 ≤ n) : n^32 ≤ 2^(n/32) := by
  have h : n ≤ 2^(n/1024) := by
    have h₀ : n/1024-11 < 2^(n/1024-11) := Nat.lt_two_pow_self
    rw [show n/1024 = 11+(n/1024-11) from by omega, pow_add]
    omega
  exact (Nat.pow_le_pow_left h 32).trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))

theorem bitError_quarter (m b g : ℕ) (C z p : ℝ)
    (hm : m ≤ 2^b) (hc : C ≤ (2:ℝ)^z) (hg : z+b+p+3 ≤ (g:ℝ)) :
    C * bitError m g ≤ (2:ℝ)^(-p)/4 := by
  have h : (m:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hm
  unfold bitError
  calc
    _ ≤ (2:ℝ)^z * (2*2^b*2^(-(g:ℝ))) := by
      apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
      gcongr
    _ = (2:ℝ)^(z+b-g+1) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
        sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]
      ring
    _ ≤ (2:ℝ)^(-p-2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]; norm_num

theorem shared_init (P : Type) [Fintype P] [Nonempty P] (n r : ℕ)
    (hn : 2^33 ≤ n) (hr : r ≤ n^32) (C p : ℝ)
    (hc : C ≤ (2:ℝ)^((r*n:ℕ):ℝ)) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    let E := (2:ℝ)^(-p)
    C * bitError r (n/10+r*n+2) +
      Fintype.card P * (E/4/Fintype.card P) +
      Fintype.card (Fin n → P) * (E/4/Fintype.card (Fin n → P)) +
      bitError (n^32) (n/10) ≤ E := by
  intro E
  have h : ((n/32:ℕ):ℝ)+((n/32:ℕ):ℝ)+3 ≤ ((n/10:ℕ):ℝ) := by
    exact_mod_cast (show n/32+n/32+3 ≤ n/10 by omega)
  apply refresh_budget
  · apply bitError_quarter _ _ _ _ _ _ (hr.trans (inner_volume n hn)) hc
    push_cast at *
    linarith
  · rw [mul_div_cancel₀ _ (by positivity : (Fintype.card P:ℝ) ≠ 0)]
  · rw [mul_div_cancel₀ _ (by positivity : (Fintype.card (Fin n → P):ℝ) ≠ 0)]
  · simpa [E] using bitError_quarter _ _ _ 1 0 p (inner_volume n hn)
      (by simp) (show (0:ℝ)+↑(n/32:ℕ)+p+3 ≤ ↑(n/10:ℕ) by linarith)

end Erdos78CZ16

end

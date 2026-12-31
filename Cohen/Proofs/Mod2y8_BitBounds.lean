module

public import Mod2y7_Balanced

@[expose] public section


namespace Erdos78CZ16

/-- Bit-level sufficient condition for the Trevisan tail. -/
theorem wErr_bits (m d : ℕ) (K g : ℝ)
    (hk : ((m * 2^d : ℕ) : ℝ) + 5 + 5*g ≤ K) :
    wErr m d ((2:ℝ)^(-g)) K ≤ 2 * m * (2:ℝ)^(-g) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have h : (2:ℝ)^(-K) * (2:ℝ)^(m*2^d) * (32 / ((2:ℝ)^(-g))^4) ≤ 2^(-g) := by
    rw [← Real.rpow_natCast (2:ℝ) (m*2^d), ← Real.rpow_add hp,
      ← Real.rpow_mul_natCast hp.le, show (32:ℝ) = 2^(5:ℝ) by norm_num,
      ← Real.rpow_sub hp, ← Real.rpow_add hp, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)]
    norm_num at hk ⊢
    linarith
  unfold wErr
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

theorem code_bits (D L : ℕ) (g : ℝ)
    (hd : (D:ℝ) ≤ 2^((L:ℝ)-5-4*g)) :
    (D:ℝ) / (2:ℝ)^L ≤ ((2:ℝ)^(-g))^4 / 32 := by
  have hp : (0:ℝ) < 2 := by norm_num
  rw [div_le_iff₀ (by positivity), ← Real.rpow_mul_natCast hp.le,
    show (32:ℝ) = 2^(5:ℝ) by norm_num, ← Real.rpow_sub hp,
    ← Real.rpow_natCast (2:ℝ) L, ← Real.rpow_add hp]
  rw [show -g * ((4:ℕ):ℝ) - 5 + L = (L:ℝ)-5-4*g by push_cast; ring]
  exact hd

theorem weighted_bits (m d : ℕ) (K g p C : ℝ) (hc : 0 ≤ C)
    (hk : ((m * 2^d : ℕ) : ℝ) + 5 + 5*g ≤ K)
    (hw : C * (2*m) ≤ (2:ℝ)^(g-p)) :
    C * wErr m d ((2:ℝ)^(-g)) K ≤ (2:ℝ)^(-p) := by
  calc
    _ ≤ C * (2*m*(2:ℝ)^(-g)) := mul_le_mul_of_nonneg_left (wErr_bits m d K g hk) hc
    _ ≤ (2:ℝ)^(g-p) * (2:ℝ)^(-g) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), show g-p + -g = -p by ring]

theorem trevisan_bits (k D m kd d : ℕ)
    (hb : 2 * (2 * 3 ^ k) ≤ 2 ^ (2 * 3 ^ kd))
    (hm : m ≤ (2 ^ (2 * 3 ^ kd)) ^ (d + 1))
    (K g : ℝ) (hk : ((m * 2^d : ℕ) : ℝ) + 5 + 5*g ≤ K)
    (hd : (D:ℝ) ≤ 2^(((2 * 3 ^ k : ℕ):ℝ)-5-4*g)) :
    IsStrongSeededExt
      (trevisanExt k D m _ (trevisanDesignBinField kd d m _ hb hm)) K
      (2 * m * (2:ℝ)^(-g)) := by
  intro μ hμ
  exact (trevisanBinField_strong k D m kd d hb hm K ((2:ℝ)^(-g)) (by positivity)
    (code_bits D _ g hd) μ hμ).trans (wErr_bits m d K g hk)

theorem iter_bits (j : ℕ) (p η Δ : ℝ)
    (hη : η ≤ (2:ℝ)^(-p)) (hΔ : Δ ≤ 7 * (2:ℝ)^(-p)) :
    (3:ℝ)^j * (η+Δ) ≤ (2:ℝ)^(-(p-3-2*j)) := by
  have hp : (0:ℝ) < 2 := by norm_num
  calc
    _ ≤ ((2:ℝ)^2)^j * (8 * (2:ℝ)^(-p)) := by
      apply le_trans (mul_le_mul_of_nonneg_left (show η+Δ ≤ 8*(2:ℝ)^(-p) by linarith)
        (by positivity : (0:ℝ) ≤ 3^j))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← Real.rpow_natCast (2:ℝ) (2*j), show (8:ℝ) = 2^(3:ℝ) by norm_num,
        ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1
      push_cast
      ring

end Erdos78CZ16

end

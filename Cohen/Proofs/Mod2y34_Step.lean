module

public import Mod2y33_Init
public import Mod2y5_QBudget

@[expose] public section

namespace Erdos78CZ16

theorem step_width (n a r : ℕ) (hn : 2^33 ≤ n) (ha : a ≤ 16*n^28)
    (hr : r ≤ 16*n^4) :
    r ≤ n^32 ∧ 1+(a+r)*n+n^10+n/32+a < n^32 := by
  have h : 0 < n := by omega
  have h1 : r ≤ 16*n^28 := hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide)))
  have h2 : (a+r)*n ≤ 32*n^29 := by
    rw [show 29=28+1 by decide, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 2^33*n^29 ≤ n^32 := by
    calc
      _ ≤ n*n^29 := Nat.mul_le_mul_right _ hn
      _ = n^30 := by ring
      _ ≤ _ := Nat.pow_le_pow_right h (by decide)
  have h4 : n^28 ≤ n^29 := Nat.pow_le_pow_right h (by decide)
  have h5 : n^10 ≤ n^29 := Nat.pow_le_pow_right h (by decide)
  have h6 : n ≤ n^29 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right h (by decide))
  omega

theorem step_errors (n r : ℕ) (hn : 2^33 ≤ n) (hr : r ≤ n^32)
    (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    (3+((2^r:ℕ):ℝ)^n)*bitError r (n/10+r*n+2) +
      bitError r (n/10) + bitError r (n/10) + 4*bitError (n^32) (n/10) ≤
      2*(2:ℝ)^(-p) := by
  have h : ((n/32:ℕ):ℝ)+((n/32:ℕ):ℝ)+3 ≤ ((n/10:ℕ):ℝ) := by
    exact_mod_cast (show n/32+n/32+3 ≤ n/10 by omega)
  have hC : 3+((2^r:ℕ):ℝ)^n ≤ (2:ℝ)^(((r*n:ℕ):ℝ)+2) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast, pow_mul]
    have h1 : (1:ℝ) ≤ ((2:ℝ)^r)^n := one_le_pow₀ (one_le_pow₀ (by norm_num))
    norm_num
    linarith
  have hW := bitError_quarter _ _ _ _ _ p (hr.trans (inner_volume n hn)) hC
    (show _ ≤ ((n/10+r*n+2:ℕ):ℝ) by push_cast; linarith)
  have aux (m : ℕ) (hm : m ≤ n^32) : bitError m (n/10) ≤ (2:ℝ)^(-p)/4 := by
    simpa using bitError_quarter _ _ _ 1 0 p (hm.trans (inner_volume n hn))
      (by simp) (show (0:ℝ)+↑(n/32:ℕ)+p+3 ≤ ↑(n/10:ℕ) by linarith)
  linarith [aux r hr, aux _ le_rfl, show (0:ℝ)<2^(-p) by positivity]


theorem shared_step (P D R : Type) [Fintype P] [Fintype D] [Fintype R]
    (n a r j : ℕ) (hn : 2^33 ≤ n) (ha : a ≤ 16*n^28) (hr : r ≤ 16*n^4)
    (hP : Fintype.card P = 2^a) (hD : Fintype.card D = 2^(n^32-a))
    (hR : Fintype.card R = 2^r) (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      2/((Fintype.card (P × D):ℝ)*w) ≤ (2:ℝ)^(-((n^10:ℕ):ℝ)) ∧
      freshDelta P D R R n j u v w (bitError r (n/10+r*n+2))
        (bitError r (n/10)) (bitError r (n/10)) (bitError (n^32) (n/10)) ≤
        5*(2:ℝ)^(-p) := by
  obtain ⟨hr',hw⟩ := step_width n a r hn ha hr
  let w := qMin (2^a) (2^(n^32-a)) ((n^10:ℕ):ℝ)
  have hw0 : 0 < w := by unfold w qMin; positivity
  have hq : ((2^a:ℕ):ℝ)^(n+1)*((2^r:ℕ):ℝ)^n*w < (2:ℝ)^(-p) := by
    apply (qCost_bits a r (n^32-a) n _ _).mpr
    have h : 1+(a+r)*n+n^10+n/32 < n^32-a := by omega
    have h' : (1:ℝ)+(a+(r:ℝ))*n+↑(n^10:ℕ)+↑(n/32:ℕ) < ↑(n^32-a:ℕ) := by exact_mod_cast h
    linarith
  have hs := step_errors n r hn hr' p hp
  have aux (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ A*u+B*v ≤ 2*(2:ℝ)^(-p) := by
    let E := (2:ℝ)^(-p)
    have bound (x : ℝ) (hx : 0 ≤ x) : x*(E/(1+x)) ≤ E := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [show 0 < E by unfold E; positivity]
    exact ⟨E/(1+A),E/(1+B),by unfold E; positivity,by unfold E; positivity,
      by rw [two_mul]; exact add_le_add (bound A hA) (bound B hB)⟩
  simp only [freshDelta,cglRoundDelta,Fintype.card_prod,hP,hD,hR]
  generalize hA : (10:ℝ)*↑(2^a * 2^r * Fintype.card (Fin n → P) * Fintype.card (Fin n → R) *
    cglRoundHistFactor (2^a) (2^(n^32-a)) (2^r) (2^r) n ^ j *
    cglRoundHistFactor (2^a) (2^(n^32-a)) (2^r) (2^r) n) = A
  generalize hB : (10:ℝ)*(((2^r:ℕ):ℝ)^n*((2^r:ℕ):ℝ)^(2*n) +
    ((2^a*2^(n^32-a):ℕ):ℝ)^n*(((2^a:ℕ):ℝ)^n+((2^r:ℕ):ℝ)^n)) = B
  obtain ⟨u,v,hu,hv,huv⟩ := aux A B (by rw [← hA]; positivity) (by rw [← hB]; positivity)
  refine ⟨u,v,w,hu,hv,hw0,(qDrop_iff (by positivity) (by positivity) hw0).mpr le_rfl,?_⟩
  linarith only [huv,hq,hs,show (0:ℝ)<2^(-p) by positivity]

end Erdos78CZ16

end

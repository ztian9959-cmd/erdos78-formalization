module

public import Mod2y6_SharedSeed

@[expose] public section


namespace Erdos78CZ16

/-- The two smoothing costs can be balanced without sacrificing feasibility. -/
theorem smooth_feasible (A B E X Y : ℝ) (ha : 0 < A) (hb : 0 < B) (he : 0 < E) :
    (∃ T L : ℝ, 0 < T ∧ 0 < L ∧ A*T + B*L ≤ E ∧ X ≤ T*L ∧ Y ≤ T*L) ↔
    4*A*B*max X Y ≤ E^2 := by
  constructor
  · rintro ⟨T,L,ht,hl,h,hx,hy⟩
    calc
      _ ≤ 4*A*B*(T*L) := mul_le_mul_of_nonneg_left (max_le hx hy) (by positivity)
      _ ≤ (A*T + B*L)^2 := by nlinarith [sq_nonneg (A*T - B*L)]
      _ ≤ E^2 := pow_le_pow_left₀ (by positivity) h _
  · intro h
    have hh : max X Y ≤ E/(2*A) * (E/(2*B)) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    exact ⟨_,_,by positivity,by positivity,by field_simp; linarith,
      (le_max_left _ _).trans hh,(le_max_right _ _).trans hh⟩

theorem drop_ratio {K K' T L : ℝ} (ht : 0 < T) (hl : 0 < L) :
    (2:ℝ)^(-K) / (T*L) ≤ 2^(-K') ↔ (2:ℝ)^(K'-K) ≤ T*L := by
  rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity),
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  ring_nf

noncomputable def leakCoeff (s q u r t : ℕ) : ℝ :=
  10 * ((u:ℝ)^t * (r:ℝ)^(2*t) + ((s*q:ℕ):ℝ)^t * ((s:ℝ)^t + (u:ℝ)^t))

theorem cgl_smooth_iff (s q u r t H : ℕ)
    (E X X' Y Y' dq w x z y : ℝ)
    (ha : 0 < 10 * ((H * cglRoundHistFactor s q u r t : ℕ) : ℝ))
    (hb : 0 < leakCoeff s q u r t) (he : 0 < E) :
    (∃ T L : ℝ, 0 < T ∧ 0 < L ∧
      cglRoundDelta s q u r t H T L dq w x z y ≤
        E + cglRoundDelta s q u r t H 0 0 dq w x z y ∧
      (2:ℝ)^(-X)/(T*L) ≤ 2^(-X') ∧ (2:ℝ)^(-Y)/(T*L) ≤ 2^(-Y')) ↔
    4 * (10 * ((H * cglRoundHistFactor s q u r t : ℕ) : ℝ)) * leakCoeff s q u r t *
      max ((2:ℝ)^(X'-X)) ((2:ℝ)^(Y'-Y)) ≤ E^2 := by
  rw [← smooth_feasible _ _ _ _ _ ha hb he]
  apply exists_congr; intro T
  apply exists_congr; intro L
  apply and_congr_right; intro ht
  apply and_congr_right; intro hl
  rw [drop_ratio ht hl, drop_ratio ht hl]
  apply and_congr_left; intro _
  unfold cglRoundDelta leakCoeff
  dsimp only
  constructor <;> intro h <;> linarith

/-- The two W calls have the same output width and entropy threshold. -/
noncomputable def wErr (r d : ℕ) (g K : ℝ) : ℝ :=
  (r:ℝ) * (g + (2:ℝ)^(-K) * (2:ℝ)^(r * 2^d) * (32 / g^4))

noncomputable def wTail (r d : ℕ) (g : ℝ) : ℝ :=
  (r:ℝ) * (2:ℝ)^(r * 2^d) * (32 / g^4)

theorem w_pair_iff (r d₁ d₂ : ℕ) (g₁ g₂ K C E : ℝ) :
    C * wErr r d₁ g₁ K + wErr r d₂ g₂ K ≤ E ↔
    C * wTail r d₁ g₁ + wTail r d₂ g₂ ≤
      (E - (r:ℝ) * (C*g₁ + g₂)) * (2:ℝ)^K := by
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < 2^K)]
  unfold wErr wTail
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith

/-- Spend at most E on smoothing and W on the two W calls. -/
theorem cgl_pair_bound (s q u r t H d₁ d₂ : ℕ)
    (E W X X' Y Y' dq g₁ g₂ x y : ℝ)
    (ha : 0 < 10 * ((H * cglRoundHistFactor s q u (2^r) t : ℕ) : ℝ))
    (hb : 0 < leakCoeff s q u (2^r) t) (he : 0 < E)
    (hs : 4 * (10 * ((H * cglRoundHistFactor s q u (2^r) t : ℕ) : ℝ)) * leakCoeff s q u (2^r) t *
      max ((2:ℝ)^(X'-X)) ((2:ℝ)^(Y'-Y)) ≤ E^2)
    (hw : (3+(u:ℝ)^t) * wTail r d₁ g₁ + wTail r d₂ g₂ ≤
      (W - (r:ℝ) * ((3+(u:ℝ)^t)*g₁ + g₂)) * (2:ℝ)^X') :
    ∃ T L : ℝ, 0 < T ∧ 0 < L ∧
      (2:ℝ)^(-X)/(T*L) ≤ 2^(-X') ∧ (2:ℝ)^(-Y)/(T*L) ≤ 2^(-Y') ∧
      cglRoundDelta s q u (2^r) t H T L dq (wErr r d₁ g₁ X') x (wErr r d₂ g₂ X') y ≤
        E + W + (s:ℝ)^(t+1)*(u:ℝ)^t*dq + x + 4*y := by
  obtain ⟨T,L,ht,hl,h,hx,hy⟩ :=
    (cgl_smooth_iff s q u (2^r) t H E X X' Y Y' dq (wErr r d₁ g₁ X') x
      (wErr r d₂ g₂ X') y ha hb he).mpr hs
  have hw' := (w_pair_iff r d₁ d₂ g₁ g₂ X' (3+(u:ℝ)^t) W).mpr hw
  refine ⟨T,L,ht,hl,hx,hy,?_⟩
  apply h.trans
  simp only [cglRoundDelta, mul_zero, zero_add]
  linarith

/-- The largest admissible residual entropy at a fixed smoothing budget. -/
noncomputable def retained (A B E K : ℝ) : ℝ :=
  K + Real.logb 2 (E^2 / (4*A*B))

theorem retained_iff (A B E X Y X' Y' : ℝ) (ha : 0 < A) (hb : 0 < B) (he : 0 < E) :
    4*A*B*max ((2:ℝ)^(X'-X)) ((2:ℝ)^(Y'-Y)) ≤ E^2 ↔
      X' ≤ retained A B E X ∧ Y' ≤ retained A B E Y := by
  have h : 0 < E^2 / (4*A*B) := by positivity
  rw [← le_div_iff₀' (by positivity), max_le_iff]
  unfold retained
  have eq : (2:ℝ) ^ Real.logb 2 (E^2 / (4*A*B)) = E^2 / (4*A*B) :=
    Real.rpow_logb (by norm_num) (by norm_num) h
  conv => lhs; rw [← eq]
  simp only [Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)]
  constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith

/-- Eliminate the shared residual X entropy for the two W certificates.
C is the CGL multiplier 3 + S2^t. -/
theorem w_shared_feasible (r d₁ d₂ : ℕ) (A B E X Y Y' g₁ g₂ C W : ℝ)
    (ha : 0 < A) (hb : 0 < B) (he : 0 < E) (hc : 0 ≤ C) :
    (∃ K : ℝ, 4*A*B*max ((2:ℝ)^(K-X)) ((2:ℝ)^(Y'-Y)) ≤ E^2 ∧
      C * wErr r d₁ g₁ K + wErr r d₂ g₂ K ≤ W) ↔
    Y' ≤ retained A B E Y ∧
    C * wTail r d₁ g₁ + wTail r d₂ g₂ ≤
      (W - (r:ℝ) * (C*g₁ + g₂)) * (2:ℝ)^(retained A B E X) := by
  constructor
  · rintro ⟨K,hs,hw⟩
    obtain ⟨hk,hy⟩ := (retained_iff A B E X Y K Y' ha hb he).mp hs
    refine ⟨hy, (w_pair_iff _ _ _ _ _ _ _ _).mp (le_trans ?_ hw)⟩
    unfold wErr
    have hm : (2:ℝ)^(-retained A B E X) ≤ (2:ℝ)^(-K) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hk)
    gcongr
  · rintro ⟨hy,hw⟩
    exact ⟨retained A B E X, (retained_iff _ _ _ _ _ _ _ ha hb he).mpr ⟨le_rfl,hy⟩,
      (w_pair_iff _ _ _ _ _ _ _ _).mpr hw⟩

end Erdos78CZ16

end

module

public import Mod2y35_Joint

@[expose] public section

namespace Erdos78CZ16

noncomputable def tau37 (n r : ℕ) := (2:ℝ)^(-((r*n:ℕ):ℝ))

theorem tau_init (P : Type) [Fintype P] [Nonempty P] (n r : ℕ)
    (hn : 2^33 ≤ n) (hr : r ≤ n^32) (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    let E := (2:ℝ)^(-p)
    0 < tau37 n r ∧
    1/tau37 n r * bitError r (n/10+r*n+2) +
      Fintype.card P * (E/4/Fintype.card P) +
      Fintype.card (Fin n → P) * (E/4/Fintype.card (Fin n → P)) +
      bitError (n^32) (n/10) ≤ E := by
  intro E
  refine ⟨by unfold tau37; positivity,shared_init P n r hn hr _ p ?_ hp⟩
  simp [tau37, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

theorem tau_history {U F : Type} [Fintype U] [Fintype F]
    (n r j : ℕ) (hn : 2^33 ≤ n) (hr : 4*n^2 ≤ r) (hj : j ≤ n)
    (code : U × F ↪ (Fin j → Bool)) :
    (Fintype.card (AdviceHist U F n):ℝ)*tau37 n r ≤ (1/(2:ℝ)^(n/32768))/8 := by
  have hc := Fintype.card_le_of_injective code code.injective
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  have hH : Fintype.card (AdviceHist U F n) ≤ 2^((j+j)*(n+1)) := by
    rw [advice_history_card,pow_mul,pow_add 2 j j]
    apply Nat.pow_le_pow_left
    by_cases hu : Fintype.card U = 0
    · simp [hu]
    have hf := (Nat.le_mul_of_pos_left (Fintype.card F) (Nat.pos_of_ne_zero hu)).trans hc
    exact Nat.mul_le_mul hc hf
  have h1 : (j+j)*(n+1) ≤ 2*n^2+2*n := by
    calc
      _ ≤ (n+n)*(n+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h2 : n ≤ n^2 := by nlinarith
  have h4 : 4*n^2*2 ≤ r*n := Nat.mul_le_mul hr (by omega)
  have h : ↑((j+j)*(n+1):ℕ)+↑(n/32768:ℕ)+(3:ℝ) ≤ ↑(r*n:ℕ) := by
    exact_mod_cast (show (j+j)*(n+1)+n/32768+3 ≤ r*n by omega)
  unfold tau37
  calc
    _ ≤ (2:ℝ)^((j+j)*(n+1))*2^(-((r*n:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (by positivity)
    _ ≤ (2:ℝ)^(-((n/32768:ℕ):ℝ)-3) := by
      rw [← Real.rpow_natCast (2:ℝ) ((j+j)*(n+1)), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_neg (by norm_num : (0:ℝ)≤2),
          Real.rpow_natCast,one_div]
      norm_num


theorem tau_entropy (n r : ℕ) (hn : 2^33 ≤ n) (hr : r ≤ n^32)
    (K : ℝ) (hk : ↑(n^40:ℕ) ≤ K) :
    (2:ℝ)^(-K)/tau37 n r ≤ (2:ℝ)^(-((n^39:ℕ):ℝ)) ∧
    (2:ℝ)^(-((n^39:ℕ):ℝ))/(smooth35 n*smooth35 n) ≤ (2:ℝ)^(-((n^38:ℕ):ℝ)) := by
  have h0 : 0 < n := by omega
  have h1 : r*n ≤ n^39 := (Nat.mul_le_mul_right _ hr).trans
    ((show n^32*n = n^33 by ring).le.trans (Nat.pow_le_pow_right h0 (by decide)))
  have h2 : 2*n^39 ≤ n^40 := (Nat.mul_le_mul_right _ (show 2 ≤ n by omega)).trans
    (show n*n^39 = n^40 by ring).le
  have h3 : 3*n^38 ≤ n^39 := (Nat.mul_le_mul_right _ (show 3 ≤ n by omega)).trans
    (show n*n^38 = n^39 by ring).le
  have h4 : n^36 ≤ n^38 := Nat.pow_le_pow_right h0 (by decide)
  constructor
  · have h : ↑(n^39:ℕ)+↑(r*n:ℕ) ≤ (↑(n^40:ℕ):ℝ) := by
      exact_mod_cast (show n^39+r*n ≤ n^40 by omega)
    unfold tau37
    rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · apply smooth_entropy
    exact_mod_cast (show n^38+2*n^36 ≤ n^39 by omega)

theorem tau_refresh (P : Type) [Fintype P] (n a : ℕ) (hn : 2^33 ≤ n)
    (ha : a ≤ n^32) (hc : Fintype.card P = 2^a)
    (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    let E := (2:ℝ)^(-p)
    (2:ℝ)^(-((n^39:ℕ):ℝ))/((E/4/Fintype.card P)*(E/4/Fintype.card (Fin n → P))) ≤
      (2:ℝ)^(-((n^38:ℕ):ℝ)) := by
  have h0 : 0 < n := by omega
  have h1 : a*n ≤ n^38 := (Nat.mul_le_mul_right _ ha).trans
    ((show n^32*n = n^33 by ring).le.trans (Nat.pow_le_pow_right h0 (by decide)))
  have h2 : 8*n^38 ≤ n^39 := (Nat.mul_le_mul_right _ (show 8 ≤ n by omega)).trans
    (show n*n^38 = n^39 by ring).le
  have h3 : n^32 ≤ n^38 := Nat.pow_le_pow_right h0 (by decide)
  have h4 : n ≤ n^38 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right h0 (by decide))
  have h : ↑(n^38:ℕ)+2*↑(n/32:ℕ)+4+(a:ℝ)+↑(a*n:ℕ) ≤ (↑(n^39:ℕ):ℝ) := by
    exact_mod_cast (show n^38+2*(n/32)+4+a+a*n ≤ n^39 by omega)
  have aux (b : ℕ) : (2:ℝ)^(-p)/4/↑(2^b:ℕ) = (2:ℝ)^(-p-2-b) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    norm_num
  dsimp only
  rw [Fintype.card_fun,Fintype.card_fin,hc,← pow_mul,aux,aux,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)


theorem tau_collision (n d f : ℕ) (hn : 2^33 ≤ n) (hd : d ≤ n^40)
    (hf : n/6561 ≤ f) :
    (↑(n*d:ℕ):ℝ)/↑(2^f:ℕ) ≤ (1/(2:ℝ)^(n/32768))/8 := by
  have h0 : n ≤ 2^(n/524288) := by
    have h : n/524288-20 < 2^(n/524288-20) := Nat.lt_two_pow_self
    rw [show n/524288 = 20+(n/524288-20) by omega,pow_add]
    omega
  have h1 : n*d ≤ 2^(n/524288*41) := by
    rw [pow_mul]
    exact (Nat.mul_le_mul_left n hd).trans ((show n*n^40 = n^41 by ring).le.trans
      (Nat.pow_le_pow_left h0 _))
  have h2 : n*d*(2^(n/32768)*8) ≤ 2^f := by
    calc
      _ ≤ 2^(n/524288*41)*(2^(n/32768)*2^3) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
  exact_mod_cast h2

theorem tau_final (P D R U F : Type) [Fintype P] [Fintype D] [Fintype R]
    [Fintype U] [Fintype F] (n a r d f : ℕ) (hn : 2^33 ≤ n)
    (ha : a ≤ 16*n^28) (hr : r ≤ 16*n^4) (hl : 4*n^2 ≤ r)
    (hP : Fintype.card P = 2^a) (hD : Fintype.card D = 2^(n^32-a))
    (hR : Fintype.card R = 2^r) (hF : Fintype.card F = 2^f)
    (hd : d ≤ n^40) (hf : n/6561 ≤ f)
    (code : U × F ↪ (Fin (n/256) → Bool))
    (e : ℝ) (he : e ≤ (1/(2:ℝ)^(n/32768))/4) :
    let p := ((n/32:ℕ):ℝ)
    let j := n/256
    let u := smooth35 n
    (2:ℝ)^(-(p-3-2*j)) + finishCost P D R R n j u u (bitError r (n/10+r*n+2)) +
      (((n*d:ℕ):ℝ)/Fintype.card F + e + Fintype.card (AdviceHist U F n)*tau37 n r) ≤
        1/(2:ℝ)^(n/32768) := by
  intro p j u
  apply joint_final_cost
  · unfold p j
    exact_mod_cast (show n/32768+5+2*(n/256) ≤ n/32 by omega)
  · exact joint_finish P D R n a r j (by unfold j; omega) hn ha hr hP hD hR p le_rfl
  · rw [hF]
    linarith only [he,tau_history n r (n/256) hn hl (by omega) code,tau_collision n d f hn hd hf]


theorem tau_point (n d f : ℕ) (hn : 2^33 ≤ n) (hf : n/6561 ≤ f)
    (hd : d ≤ 2^f) (K : ℝ) (hk : 2*(f:ℝ) ≤ K) :
    (1/2:ℝ)*Real.sqrt ((2:ℝ)^f*((2:ℝ)^(-K)+(d:ℝ)/2^(3*f))) ≤
      (1/(2:ℝ)^(n/32768))/4 := by
  have hs : 1/(2:ℝ)^f ≤ ((1/(2:ℝ)^(n/32768))/4)^2 := by
    rw [div_div,div_pow,one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_pow,← pow_mul,show (4:ℝ)^2=2^4 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_add]
  apply point_sqrt_budget (by positivity)
  · apply le_trans _ hs
    rw [one_div,← Real.rpow_natCast (2:ℝ) f,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · apply le_trans _ hs
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show 3*f=f+f+f by omega,pow_add,pow_add]
    have h : (d:ℝ) ≤ (2:ℝ)^f := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)


theorem native_point_cost (i d : ℕ) (hi : 46 ≤ i+8)
    (hd : d ≤ wideField (i+8)*2^(outerDx (i+8))) :
    let n := outerN (i+8)
    (1/2:ℝ)*Real.sqrt ((2:ℝ)^(2*3^i)*((2:ℝ)^(-((n^40:ℕ):ℝ))+
      (d:ℝ)/2^(2*3^(i+1)))) ≤ (1/(2:ℝ)^(n/32768))/4 := by
  intro n
  have hn : 2^33 ≤ n := inner_large _ hi
  have he : n = 6561*(2*3^i) := by unfold n outerN; rw [pow_add]; ring
  have hx : 2*outerDx (i+8) ≤ 2*3^i := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide) (show (i+8-7)/3 ≤ i by omega)
  have hdeg := hd.trans ((le_max_left _ _).trans (degree_envelope _ hi))
  rw [show 2*3^(i+1)=3*(2*3^i) by ring]
  apply tau_point n d _ hn (by omega) (hdeg.trans (Nat.pow_le_pow_right (by decide) hx))
  have h : n ≤ n^40 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact_mod_cast (show 2*(2*3^i) ≤ n^40 by omega)

end Erdos78CZ16

end

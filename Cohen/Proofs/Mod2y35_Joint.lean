module

public import Mod2y34_Step

@[expose] public section

namespace Erdos78CZ16

theorem history_room (n a r j : ℕ) (hn : 2^33 ≤ n) (ha : a ≤ n^32)
    (hr : r ≤ n^32) (hj : j ≤ n) :
    let m := (a+(n^32-a)+r+r)*(10*(n+1))
    let h := a+r+a*n+r*n+m*j
    h+m+3*r*n+(a+(n^32-a))*n+a*n+n+5 ≤ n^36 := by
  intro m h
  have h0 : 0 < n := by omega
  have hm : m ≤ 60*n^33 := by
    calc
      _ ≤ (3*n^32)*(20*n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hmj : m*j ≤ 60*n^34 := (Nat.mul_le_mul hm hj).trans (by apply le_of_eq; ring)
  have h1 : a*n ≤ n^33 := (Nat.mul_le_mul_right n ha).trans (by apply le_of_eq; ring)
  have h2 : r*n ≤ n^33 := (Nat.mul_le_mul_right n hr).trans (by apply le_of_eq; ring)
  have h3 : (a+(n^32-a))*n = n^33 := by rw [Nat.add_sub_of_le ha]; ring
  have h4 : n^32 ≤ n^33 := Nat.pow_le_pow_right h0 (by decide)
  have h5 : n^33 ≤ n^34 := Nat.pow_le_pow_right h0 (by decide)
  have h6 : n ≤ n^32 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right h0 (by decide))
  have h7 : 2^33*n^34 ≤ n^36 := (Nat.mul_le_mul_right _ hn).trans
    ((show n*n^34 = n^35 by ring).le.trans (Nat.pow_le_pow_right h0 (by decide)))
  rw [show 3*r*n = 3*(r*n) by ring]
  unfold h
  omega

noncomputable def smooth35 (n : ℕ) := (2:ℝ)^(-((n^36:ℕ):ℝ))

theorem smooth_cost (n b : ℕ) (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ))
    (hb : b+n+5 ≤ n^36) :
    30*(2:ℝ)^b*smooth35 n ≤ (2:ℝ)^(-p) := by
  unfold smooth35
  have h : (b:ℝ)+↑(n/32:ℕ)+5 ≤ ↑(n^36:ℕ) := by
    exact_mod_cast (show b+n/32+5 ≤ n^36 by omega)
  calc
    _ ≤ (2:ℝ)^(5:ℝ)*2^b*2^(-((n^36:ℕ):ℝ)) := by
      gcongr
      norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast (2:ℝ) b, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem smooth_entropy (n : ℕ) (k : ℝ) (hk : ↑(n^38:ℕ)+2*↑(n^36:ℕ) ≤ k) :
    (2:ℝ)^(-k)/(smooth35 n*smooth35 n) ≤ (2:ℝ)^(-((n^38:ℕ):ℝ)) := by
  unfold smooth35
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem joint_step (P D R : Type) [Fintype P] [Fintype D] [Fintype R]
    (n a r j : ℕ) (hj : j ≤ n) (hn : 2^33 ≤ n) (ha : a ≤ 16*n^28) (hr : r ≤ 16*n^4)
    (hP : Fintype.card P = 2^a) (hD : Fintype.card D = 2^(n^32-a))
    (hR : Fintype.card R = 2^r) (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    let u := smooth35 n
    ∃ w : ℝ, 0 < u ∧ 0 < w ∧
      2/((Fintype.card (P × D):ℝ)*w) ≤ (2:ℝ)^(-((n^10:ℕ):ℝ)) ∧
      freshDelta P D R R n j u u w (bitError r (n/10+r*n+2))
        (bitError r (n/10)) (bitError r (n/10)) (bitError (n^32) (n/10)) ≤
        5*(2:ℝ)^(-p) := by
  intro u
  obtain ⟨hr',hw⟩ := step_width n a r hn ha hr
  let w := qMin (2^a) (2^(n^32-a)) ((n^10:ℕ):ℝ)
  have hw0 : 0 < w := by unfold w qMin; positivity
  have hq : ((2^a:ℕ):ℝ)^(n+1)*((2^r:ℕ):ℝ)^n*w < (2:ℝ)^(-p) := by
    apply (qCost_bits a r (n^32-a) n _ _).mpr
    have h : 1+(a+r)*n+n^10+n/32 < n^32-a := by omega
    have h' : (1:ℝ)+(a+(r:ℝ))*n+↑(n^10:ℕ)+↑(n/32:ℕ) < ↑(n^32-a:ℕ) := by exact_mod_cast h
    linarith
  have hs := step_errors n r hn hr' p hp
  have hu : 0 < u := by unfold u smooth35; positivity
  refine ⟨w,hu,hw0,?_,?_⟩
  · rw [Fintype.card_prod,hP,hD]
    exact (qDrop_iff (by positivity) (by positivity) hw0).mpr le_rfl
  have ha' : a ≤ n^32 := by omega
  have room := history_room n a r j hn ha' hr' hj
  dsimp only at room
  have bound (b : ℕ) (hb : b+n+5 ≤ n^36) : 10*(2:ℝ)^b*u ≤ (2:ℝ)^(-p)/3 := by
    linarith only [show 30*(2:ℝ)^b*u ≤ (2:ℝ)^(-p) from smooth_cost n b p hp hb]
  simp only [freshDelta,cglRoundDelta,cglRoundHistFactor,FreshHist,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,hP,hD,hR,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul,← pow_add] at hq hs ⊢
  have b1 := bound (a+r+a*n+r*n+(a+(n^32-a)+r+r)*(10*(n+1))*j+
    (a+(n^32-a)+r+r)*(10*(n+1))) (by omega)
  have b2 := bound (r*n+r*(2*n)) (by rw [show r*n+r*(2*n)=3*r*n by ring]; omega)
  have b3 := bound ((a+(n^32-a))*n+a*n) (by omega)
  have b4 := bound ((a+(n^32-a))*n+r*n) (by omega)
  rw [pow_add (2:ℝ) ((a+(n^32-a))*n) (a*n)] at b3
  rw [pow_add (2:ℝ) ((a+(n^32-a))*n) (r*n)] at b4
  linarith only [b1,b2,b3,b4,hq,hs,show (0:ℝ)<2^(-p) by positivity]

theorem joint_finish (P D R : Type) [Fintype P] [Fintype D] [Fintype R]
    (n a r j : ℕ) (hj : j ≤ n) (hn : 2^33 ≤ n) (ha : a ≤ 16*n^28) (hr : r ≤ 16*n^4)
    (hP : Fintype.card P = 2^a) (hD : Fintype.card D = 2^(n^32-a))
    (hR : Fintype.card R = 2^r) (p : ℝ) (hp : p ≤ ((n/32:ℕ):ℝ)) :
    let u := smooth35 n
    finishCost P D R R n j u u (bitError r (n/10+r*n+2)) ≤ (2:ℝ)^(-p) := by
  intro u
  obtain ⟨hr',hw⟩ := step_width n a r hn ha hr
  have room := history_room n a r j hn (by omega) hr' hj
  dsimp only at room
  have bound (b : ℕ) (hb : b+n+5 ≤ n^36) : (2:ℝ)^b*u ≤ (2:ℝ)^(-p)/4 := by
    linarith only [show 30*(2:ℝ)^b*u ≤ (2:ℝ)^(-p) from smooth_cost n b p hp hb,
      show 0 < (2:ℝ)^(-p) by positivity]
  have h : ((n/32:ℕ):ℝ)+((n/32:ℕ):ℝ)+3 ≤ ((n/10+r*n+2:ℕ):ℝ) := by
    exact_mod_cast (show n/32+n/32+3 ≤ n/10+r*n+2 by omega)
  have he : bitError r (n/10+r*n+2) ≤ (2:ℝ)^(-p)/4 := by
    simpa using bitError_quarter _ _ _ 1 0 p (hr'.trans (inner_volume n hn))
      (by simp) (show (0:ℝ)+↑(n/32:ℕ)+p+3 ≤ ↑(n/10+r*n+2:ℕ) by linarith)
  simp only [finishCost,cglRoundHistFactor,FreshHist,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,hP,hD,hR,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul,← pow_add]
  have b1 := bound (a+r+a*n+r*n+(a+(n^32-a)+r+r)*(10*(n+1))*j) (by omega)
  have b2 := bound (r*n) (by omega)
  linarith only [b1,b2,he,show (0:ℝ)<2^(-p) by positivity]

theorem joint_final_cost (n j : ℕ) (p finish advice : ℝ)
    (hp : ((n/32768:ℕ):ℝ)+5+2*j ≤ p)
    (hf : finish ≤ (2:ℝ)^(-p))
    (ha : advice ≤ (1/(2:ℝ)^(n/32768))/2) :
    (2:ℝ)^(-(p-3-2*j))+finish+advice ≤ 1/(2:ℝ)^(n/32768) := by
  have aux (x : ℝ) (hx : ((n/32768:ℕ):ℝ)+2 ≤ x) :
      (2:ℝ)^(-x) ≤ (1/(2:ℝ)^(n/32768))/4 := by
    calc
      _ ≤ (2:ℝ)^(-((n/32768:ℕ):ℝ)-2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
        rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_neg (by norm_num : (0:ℝ)≤2),
          Real.rpow_natCast,one_div]
        norm_num
  linarith only [aux (p-3-2*j) (by linarith),aux p (by linarith [(Nat.cast_nonneg (α := ℝ) j)]),hf,ha]

end Erdos78CZ16

end

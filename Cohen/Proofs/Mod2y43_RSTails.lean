module

public import Mod2y42_Binary

@[expose] public section

/-! Transfer the dyadic tribes estimates to RS partitions. -/
namespace Erdos78CZ16

theorem rs_tails43 (p d w s bad L : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hw : 1 ≤ w) (hd : d ≤ w) (hs : 2*L+3 ≤ s) (hs8 : 8 ≤ s)
    (hR : p^d ≤ 2^L)
    (hc : (L+2)*2^w + 2^d*bad ≤ p)
    (hm : 16*p ≤ s*2^w)
    (hq : 4*(2^d*bad) ≤ 2^w)
    (herr : ε*((p:ℝ)+1)^s ≤ 1/2^s) :
    ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ s / ((s.factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 s, (Nat.choose p j : ℝ)) < 1 ∧
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ s /
          ((s.factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 s, (Nat.choose p j : ℝ) <
      Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
        (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d))) := by
  let q := 2^d*bad
  have hb : bad ≤ q := Nat.le_mul_of_pos_left _ (by positivity)
  have hp : (2:ℝ)^w = 2^(w-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hw,pow_succ]
  have hc' : ((L+2:ℕ):ℝ) ≤ ((p-q:ℕ):ℝ)*(1/2^w) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact_mod_cast (show (L+2)*2^w ≤ p-q by unfold q; omega)
  have hm' : (p:ℝ)*(1/2^(w-1)) ≤ (s:ℝ)/8 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 16*(p:ℝ) ≤ s*(2:ℝ)^w := by exact_mod_cast hm
    rw [hp] at h
    linarith
  have hq' : (q:ℝ)*(1/2^(w-1)) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 4*(q:ℝ) ≤ (2:ℝ)^w := by exact_mod_cast hq
    rw [hp] at h
    linarith
  obtain ⟨lo,hi⟩ := dyadic_budget _ _ _ _ _ _ _ hR hw hs hc' hm' hq' herr hs8
  have err := mul_le_mul_of_nonneg_left (sum_choose_le_pow p s) he
  constructor
  · refine lt_of_le_of_lt ?_ lo
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add _ err
    apply add_le_add_left
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact neg_le_neg (by exact_mod_cast Nat.sub_le_sub_left hb p)
  · have htail : tailCost (p+(2^d-1)*bad) w s ≤ tailCost p (w-1) s := by
      unfold tailCost
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [hp,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2^d-1)*bad ≤ q := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h2 : ((p+(2^d-1)*bad:ℕ):ℝ) ≤ (p:ℝ)*2 := by
        exact_mod_cast (show p+(2^d-1)*bad ≤ p*2 by unfold q at *; omega)
      nlinarith [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2^(w-1) by positivity)]
    refine lt_of_le_of_lt (add_le_add htail err) (hi.trans_le ?_)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply sub_le_sub_left
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (2:ℝ)^(w-1) ≤ 2^d*2^(w-d) := by
      rw [← pow_add,Nat.add_sub_of_le hd]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    unfold q
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) bad)]


theorem rs_error43 (n p P s : ℕ) (hp : p < 2^P)
    (h : Nat.clog 2 (n+1)+P*s+s ≤ n/65536) :
    (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536)))*((p:ℝ)+1)^s ≤ 1/2^s := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have h1 : (n+1)*(p+1)^s*2^s ≤ 2^(n/65536) := by
    calc
      _ ≤ 2^(Nat.clog 2 (n+1))*(2^P)^s*2^s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (Nat.pow_le_pow_left hp _))
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) h
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h1

theorem rs_count43 (n p w P a b e : ℕ) (hp : p ≤ 2^P) (hw : w ≤ 2^a)
    (he : e ≤ n/65536) (h : a+P+2 ≤ b+e) :
    ((w*p:ℕ):ℝ)*(2*(1/(2:ℝ)^(n/65536))+2*(1/(2:ℝ)^e)) < ((2^b:ℕ):ℝ)+1 := by
  have h1 : w*p*4 ≤ 2^b*2^e := by
    refine (Nat.mul_le_mul_right 4 (Nat.mul_le_mul hw hp)).trans ?_
    rw [← pow_add,← pow_add,show 4=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  have h2 : ((w*p:ℕ):ℝ)*4 ≤ ((2^b:ℕ):ℝ)*(2:ℝ)^e := by exact_mod_cast h1
  have h3 : 1/(2:ℝ)^(n/65536) ≤ 1/(2:ℝ)^e :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have h4 := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^e)).mpr h2
  rw [div_eq_mul_one_div] at h4
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (w*p))]

theorem rs_choose43 (p P b d : ℕ) (hp : 2^P ≤ p) (h : b*(d+1) < P*d) :
    (2^b:ℕ).choose (d+1) < p^d := by
  apply lt_of_le_of_lt (Nat.choose_le_pow _ _)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp d)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) h

end Erdos78CZ16

end

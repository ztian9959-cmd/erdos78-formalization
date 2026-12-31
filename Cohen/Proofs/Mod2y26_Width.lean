module

public import Mod2y25_Tagged

@[expose] public section


namespace Erdos78CZ16

def tribeWidth (L : ℕ) := 2*L - 2*Nat.clog 2 L - 2

private theorem lin_two_pow (n : ℕ) (h : 5 ≤ n) : 2*n+4 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem tribe_width_range (L : ℕ) (h : 16 ≤ L) :
    L+1 ≤ tribeWidth L ∧ tribeWidth L ≤ 2*L ∧ tribeWidth L ≤ 2^L := by
  have hc : Nat.clog 2 L ≤ (L-3)/2 :=
    Nat.clog_le_of_le_pow (le_trans (by omega) (lin_two_pow _ (by omega)))
  have hp := lin_two_pow L (by omega)
  unfold tribeWidth
  omega

theorem tribe_width_mass (L : ℕ) (h : 16 ≤ L) :
    (L+3)*tribeWidth L ≤ 2^(2*L-tribeWidth L) ∧
    16*2^(2*L-tribeWidth L) ≤ (256*L)*tribeWidth L := by
  obtain ⟨hw,hw',_⟩ := tribe_width_range L h
  have he : 2*L-tribeWidth L = 2*Nat.clog 2 L + 2 := by unfold tribeWidth at *; omega
  have lo := Nat.le_pow_clog (by decide : 1 < 2) L
  have hi : 2^Nat.clog 2 L ≤ 2*L := by
    have ht := Nat.pow_pred_clog_lt_self 2 (show 1 < L by omega)
    calc
      _ ≤ 2^((Nat.clog 2 L).pred+1) := Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
      _ ≤ _ := by rw [pow_succ]; omega
  rw [he,pow_add,mul_comm 2 (Nat.clog 2 L),pow_mul]
  constructor
  · nlinarith [Nat.mul_le_mul_left (L+3) hw', Nat.pow_le_pow_left lo 2]
  · nlinarith [Nat.mul_le_mul_left (256*L) hw, Nat.pow_le_pow_left hi 2]

theorem tribe_counts (L w s q : ℕ) (hw : L+1 ≤ w) (hu : w ≤ 2*L)
    (hq : q ≤ 2^(L-1)) (hl : 1 ≤ L)
    (lo : (L+3)*w ≤ 2^(2*L-w)) (hi : 16*2^(2*L-w) ≤ s*w) :
    let B := 2^L*(2^L/w)
    (L+2)*2^w ≤ B-q ∧ 8*B ≤ s*2^(w-1) ∧ 2*q ≤ 2^(w-1) := by
  intro B
  have hw0 : 0 < w := by omega
  have hid : 2^(2*L-w)*2^w = 2^L*2^L := by
    rw [← pow_add, Nat.sub_add_cancel hu, two_mul, pow_add]
  have hq' : 2*q ≤ 2^L := by
    have he : 2^(L-1)*2 = 2^L := by rw [← pow_succ, Nat.sub_add_cancel hl]
    omega
  have hb : B*w ≤ 2^L*2^L := by
    unfold B
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hf : 2^L*2^L ≤ B*w + 2^L*w := by
    unfold B
    rw [mul_assoc, ← mul_add]
    apply Nat.mul_le_mul_left
    have := Nat.div_add_mod (2^L) w
    have := Nat.mod_lt (2^L) hw0
    rw [mul_comm _ w]
    omega
  have ht : 2^L + q ≤ 2^w := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    rw [pow_succ] at hp
    omega
  refine ⟨?_,?_,hq'.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · have ha := Nat.mul_le_mul_right (2^w) lo
    rw [hid] at ha
    have hh : (L+2)*2^w + q ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hw0
      nlinarith [Nat.mul_le_mul_right w ht]
    omega
  · have ha := Nat.mul_le_mul_right (2^w) hi
    have hp : 2^(w-1)*2 = 2^w := by rw [← pow_succ,Nat.sub_add_cancel hw0]
    apply Nat.le_of_mul_le_mul_right _ hw0
    rw [mul_assoc 16, hid] at ha
    rw [← hp] at ha
    nlinarith


theorem scale_tribes_budget (L s : ℕ) (hl : 16 ≤ L) (hs : 2*L+3 ≤ s)
    (hm : 16*2^(2*L-tribeWidth L) ≤ s*tribeWidth L)
    (ε : ℝ) (he' : ε ≤ 1/(2:ℝ)^((2*L+1)*s)) :
    TribesBudget (2^L) (2^L*(2^L/tribeWidth L)) (2^((L-1)/2)) (tribeWidth L) s ε := by
  obtain ⟨hw,hu,_⟩ := tribe_width_range L hl
  let B := 2^L*(2^L/tribeWidth L)
  obtain ⟨hc,hb,hq⟩ := tribe_counts L (tribeWidth L) s (2^((L-1)/2)) hw hu
    (Nat.pow_le_pow_right (by decide) (by omega)) (by omega) (tribe_width_mass L hl).1 hm
  apply dyadic_budget _ _ _ _ _ L _ le_rfl (by omega) hs
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hc
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm _ (8:ℝ)]
    exact_mod_cast hb
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm _ (2:ℝ)]
    exact_mod_cast hq
  · have hlt : 2^L / tribeWidth L < 2^L := Nat.div_lt_self (by positivity) (by omega)
    have hB : B+1 ≤ 2^(2*L) := by
      rw [two_mul,pow_add]
      exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have hreal : (B:ℝ)+1 ≤ 2^(2*L) := by exact_mod_cast hB
    calc
      _ ≤ 1/(2:ℝ)^((2*L+1)*s) * ((2:ℝ)^(2*L))^s :=
        mul_le_mul he' (pow_le_pow_left₀ (by positivity) hreal s) (by positivity) (by positivity)
      _ = _ := by rw [pow_mul, pow_succ, mul_pow]; field_simp
  · omega


/-- Smallest odd order satisfying both size lower bounds for L ≥ 16. -/
def tribeCut (L : ℕ) : ℕ :=
  2 * max (L+1) ((8*2^(2*L-tribeWidth L) + tribeWidth L - 1) / tribeWidth L)

theorem tribe_cut_bounds (L : ℕ) (hl : 16 ≤ L) :
    Even (tribeCut L) ∧ 2*L+3 ≤ tribeCut L+1 ∧ tribeCut L ≤ 256*L ∧
      16*2^(2*L-tribeWidth L) ≤ (tribeCut L+1)*tribeWidth L := by
  let w := tribeWidth L
  let x := 8*2^(2*L-w)
  let r := (x+w-1)/w
  have hw : 0 < w := lt_of_lt_of_le (by omega : 0 < L+1) (tribe_width_range L hl).1
  have hx : x ≤ 128*L*w := by
    have hh : 16*2^(2*L-w) ≤ 256*L*w := (tribe_width_mass L hl).2
    unfold x
    nlinarith
  have hr : r ≤ 128*L := by
    have h : r < 128*L+1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.succ_mul]; omega)
    omega
  have hceil : x ≤ r*w := by
    have h : x+w-1 < (r+1)*w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self r)
    rw [Nat.succ_mul] at h
    omega
  change Even (2*max (L+1) r) ∧ 2*L+3 ≤ 2*max (L+1) r+1 ∧
    2*max (L+1) r ≤ 256*L ∧ 16*2^(2*L-w) ≤ (2*max (L+1) r+1)*w
  refine ⟨even_two_mul _,by omega,by omega,?_⟩
  unfold x at hceil
  nlinarith [Nat.mul_le_mul_right w (le_max_right (L+1) r)]

theorem scale_order (k : ℕ) :
    let L := 2*3^((k-7)/3)
    16 ≤ L → (tribeCut L+1)*tribeWidth L ≤ 2*3^k+1 := by
  intro L hl
  have hn : 546*L^3 ≤ 2*3^k := by
    have hk : 7 ≤ k := by
      by_contra hn
      have hx : (k-7)/3 = 0 := by omega
      unfold L at hl
      rw [hx] at hl
      norm_num at hl
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 7+((k-7)/3)*3 ≤ k by omega)
    rw [pow_add, pow_mul] at hp
    norm_num at hp
    unfold L
    rw [mul_pow]
    norm_num
    omega
  have hs := (tribe_cut_bounds L hl).2.2.1
  have hw := (tribe_width_range L hl).2.1
  calc
    _ ≤ (256*L+1)*(2*L) := Nat.mul_le_mul (by omega) hw
    _ ≤ 546*L^3 := by nlinarith [Nat.mul_le_mul_right (L^2) hl]
    _ ≤ _ := by omega

theorem dynamic_budget (L : ℕ) (hl : 16 ≤ L)
    (ε : ℝ) (he : ε ≤ 1/(2:ℝ)^((2*L+1)*(tribeCut L+1))) :
    TribesBudget (2^L) (2^L*(2^L/tribeWidth L)) (2^((L-1)/2))
      (tribeWidth L) (tribeCut L+1) ε :=
  scale_tribes_budget L _ hl (tribe_cut_bounds L hl).2.1 (tribe_cut_bounds L hl).2.2.2 ε he

end Erdos78CZ16

end

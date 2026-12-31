module

public import Mathlib

@[expose] public section


/-!
# Module 1: Finite Probability, Min-Entropy, TVD, t-wise Independence, and Bonferroni Inequalities

Minimal-sufficient finite probability toolkit over `Finset` / `Fintype` (using `ℝ` sums directly,
avoiding heavy `MeasureTheory` / `ENNReal` boilerplate) for the CZ16 simplified two-source
extractor formalization targeting `Erdos78.erdos_78.variants.cohen`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-! ## 1. Finite Probability Distributions -/

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma prob_le_one (μ : FinDist α) (x : α) : μ.prob x ≤ 1 := by
  have h1 : μ.prob x ≤ ∑ y : α, μ.prob y :=
    Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)
  linarith [μ.sum_eq_one]

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob x := if x ∈ S then (1 : ℝ) / S.card else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    field_simp [hpos]

/-- Uniform distribution on the whole `Fintype`. -/
noncomputable def univUniform [Nonempty α] : FinDist α where
  prob _ := (1 : ℝ) / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]

/-- Pushforward distribution along `f : α → β`. -/
noncomputable def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α with f x = y, μ.prob x
  nonneg y := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (f := μ.prob)
    rw [h, μ.sum_eq_one]

/-- Independent product distribution `μ × ν`. -/
noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

/-- Expectation of a real-valued function under `μ`. -/
noncomputable def expect (μ : FinDist α) (g : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * g x

/-- Probability of a decidable event `E`. -/
noncomputable def event (μ : FinDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ x : α with E x, μ.prob x

lemma event_eq_expect (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E = μ.expect (fun x => if E x then (1 : ℝ) else 0) := by
  unfold event expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : E x <;> simp [h]

lemma event_nonneg (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.event E :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

lemma event_le_one (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E ≤ 1 := by
  calc
    μ.event E ≤ ∑ x : α, μ.prob x :=
      Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_eq_one

lemma event_mono (μ : FinDist α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x → F x) : μ.event E ≤ μ.event F := by
  unfold event
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  · intro x _ _; exact μ.nonneg x

lemma event_map [DecidableEq β] (μ : FinDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  unfold event map
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have h1 : ∑ y : β, (if E y then ∑ x : α, if f x = y then μ.prob x else 0 else 0) =
      ∑ y : β, ∑ x : α, if E y ∧ f x = y then μ.prob x else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hEy
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hEy]
    · simp [hEy]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hEx : E (f x)
  · rw [Finset.sum_eq_single (f x)]
    · simp [hEx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hEx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hEx
    · rfl

lemma expect_mono (μ : FinDist α) {g h : α → ℝ} (hle : ∀ x, g x ≤ h x) :
    μ.expect g ≤ μ.expect h := by
  unfold expect
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (μ.nonneg x))

lemma expect_add (μ : FinDist α) (g h : α → ℝ) :
    μ.expect (fun x => g x + h x) = μ.expect g + μ.expect h := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sum {ι : Type*} (μ : FinDist α) (s : Finset ι) (g : ι → α → ℝ) :
    μ.expect (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, μ.expect (g i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Union bound over a finite family of events. -/
lemma event_exists_le {ι : Type*} (μ : FinDist α) (s : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] :
    μ.event (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, μ.event (E i) := by
  rw [event_eq_expect]
  have hpt : ∀ x, (if ∃ i ∈ s, E i x then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, if E i x then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h
    · obtain ⟨i, his, hi⟩ := h
      calc
        (1 : ℝ) = (if E i x then (1 : ℝ) else 0) := by simp [hi]
        _ ≤ ∑ j ∈ s, if E j x then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j => if E j x then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) his
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    μ.expect (fun x => if ∃ i ∈ s, E i x then (1 : ℝ) else 0)
      ≤ μ.expect (fun x => ∑ i ∈ s, if E i x then (1 : ℝ) else 0) := μ.expect_mono hpt
    _ = ∑ i ∈ s, μ.expect (fun x => if E i x then (1 : ℝ) else 0) := μ.expect_sum s _
    _ = ∑ i ∈ s, μ.event (E i) := Finset.sum_congr rfl (fun i _ => (μ.event_eq_expect (E i)).symm)

/-! ## 2. Total Variation Distance (TVD) -/

noncomputable def tvd (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma tvd_nonneg (μ ν : FinDist α) : 0 ≤ tvd μ ν := by
  unfold tvd
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tvd_symm (μ ν : FinDist α) : tvd μ ν = tvd ν μ := by
  unfold tvd
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma tvd_triangle (μ ν ρ : FinDist α) : tvd μ ρ ≤ tvd μ ν + tvd ν ρ := by
  unfold tvd
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun x _ => abs_sub_le (μ.prob x) (ν.prob x) (ρ.prob x))

/-- Key inequality: for every event `E`, `|μ(E) - ν(E)| ≤ tvd μ ν`. -/
lemma abs_event_sub_le_tvd (μ ν : FinDist α) (E : α → Prop) [DecidablePred E] :
    |μ.event E - ν.event E| ≤ tvd μ ν := by
  classical
  unfold event tvd
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  set S : Finset α := Finset.univ.filter E
  have hsplit : ∑ x ∈ S, (μ.prob x - ν.prob x) + ∑ x ∈ Sᶜ, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum0]
  have h1 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ S, |μ.prob x - ν.prob x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| := by
    have heq : ∑ x ∈ S, (μ.prob x - ν.prob x) = -(∑ x ∈ Sᶜ, (μ.prob x - ν.prob x)) := by
      linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ x ∈ S, |μ.prob x - ν.prob x| + ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| =
      ∑ x : α, |μ.prob x - ν.prob x| := Finset.sum_add_sum_compl S _
  rw [← Finset.sum_sub_distrib]
  linarith

/-- Data Processing Inequality: `tvd (map f μ) (map f ν) ≤ tvd μ ν`. -/
lemma tvd_map_le [DecidableEq β] (μ ν : FinDist α) (f : α → β) :
    tvd (μ.map f) (ν.map f) ≤ tvd μ ν := by
  unfold tvd map
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α with f x = y, μ.prob x) - (∑ x : α with f x = y, ν.prob x)|
      = ∑ y : β, |∑ x : α with f x = y, (μ.prob x - ν.prob x)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x : α with f x = y, |μ.prob x - ν.prob x| :=
          Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : α, |μ.prob x - ν.prob x| :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ => Finset.mem_univ _) (f := fun x => |μ.prob x - ν.prob x|)

/-- Product subadditivity: `tvd (μ₁ × ν₁) (μ₂ × ν₂) ≤ tvd μ₁ μ₂ + tvd ν₁ ν₂`. -/
lemma tvd_prod_le (μ₁ μ₂ : FinDist α) (ν₁ ν₂ : FinDist β) :
    tvd (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvd μ₁ μ₂ + tvd ν₁ ν₂ := by
  unfold tvd prod
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : α, ∑ y : β, |μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y|
      ≤ ∑ x : α, ∑ y : β,
          (|μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y|) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have hdecomp : μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y =
            (μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y) := by ring
        rw [hdecomp]
        calc
          |(μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y)|
            ≤ |(μ₁.prob x - μ₂.prob x) * ν₁.prob y| + |μ₂.prob x * (ν₁.prob y - ν₂.prob y)| :=
              abs_add_le _ _
          _ = |μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (ν₁.nonneg y), abs_of_nonneg (μ₂.nonneg x)]
    _ = (∑ x : α, |μ₁.prob x - μ₂.prob x|) * (∑ y : β, ν₁.prob y) +
        (∑ x : α, μ₂.prob x) * (∑ y : β, |ν₁.prob y - ν₂.prob y|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ x : α, |μ₁.prob x - μ₂.prob x| + ∑ y : β, |ν₁.prob y - ν₂.prob y| := by
        rw [ν₁.sum_eq_one, μ₂.sum_eq_one, mul_one, one_mul]

/-! ## 3. Min-Entropy, t-wise Independence, and NOBF Sources -/

def HasMinEntropy (μ : FinDist α) (k : ℝ) : Prop :=
  ∀ x : α, μ.prob x ≤ (2 : ℝ) ^ (-k)

lemma uniform_hasMinEntropy [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (k : ℝ)
    (hcard : (2 : ℝ) ^ k ≤ S.card) :
    (FinDist.uniform S hS).HasMinEntropy k := by
  intro x
  unfold uniform
  dsimp only
  split_ifs
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) k) hcard
  · exact Real.rpow_nonneg (by norm_num) _

/-- Restriction of a bitstring distribution to a coordinate subset `I`. -/
noncomputable def restrict {M : ℕ} (μ : FinDist (Fin M → Bool)) (I : Finset (Fin M)) :
    FinDist (I → Bool) :=
  μ.map (fun z i => z i.1)

/-- `(t, ε)`-almost `t`-wise independent bitstring distribution. -/
def IsAlmostTWiseIndep {M : ℕ} (μ : FinDist (Fin M → Bool)) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ I : Finset (Fin M), I.card ≤ t → tvd (μ.restrict I) FinDist.univUniform ≤ ε

/-- `(q, t, ε)`-non-oblivious bit-fixing (NOBF) source: at most `q` bad coordinates,
and the remaining good coordinates are `(t, ε)`-almost `t`-wise independent. -/
def IsNOBF {M : ℕ} (μ : FinDist (Fin M → Bool)) (q t : ℕ) (ε : ℝ) : Prop :=
  ∃ G : Finset (Fin M), M - q ≤ G.card ∧
    ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      tvd (μ.restrict I) FinDist.univUniform ≤ ε

end FinDist

/-! ## 4. Truncated Bonferroni Inclusion-Exclusion Inequalities -/

/-- Exact alternating binomial partial sum identity:
`∑ j ∈ range (r + 1), (-1)^j * C(m, j) = (-1)^r * C(m - 1, r)` for `m ≥ 1`. -/
lemma alternating_choose_sum : ∀ (r m : ℕ), 1 ≤ m →
    ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) =
      ((-1 : ℝ) ^ r) * (Nat.choose (m - 1) r : ℝ)
  | 0, m, _ => by simp
  | r + 1, m, hm => by
    rw [Finset.sum_range_succ, alternating_choose_sum r m hm]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Pointwise Bonferroni lower bound for even truncation `r` (`2 ∣ r`):
for any `m : ℕ`, `(if 0 < m then 1 else 0) ≥ ∑ j ∈ Icc 1 r, (-1)^(j-1) * C(m, j)`. -/
lemma bonferroni_pointwise_lower (r m : ℕ) (heven : Even r) :
    ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ) ≤
      if 0 < m then (1 : ℝ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [lt_self_iff_false, ↓reduceIte]
    have hzero : ∀ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose 0 j : ℝ) = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp
    rw [Finset.sum_eq_zero hzero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    simp only [Nat.pos_of_ne_zero hm, ↓reduceIte]
    have hsplit : ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) =
        1 - ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hshift : ∑ k ∈ Finset.range r, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose m (k + 1) : ℝ) =
          -(∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      linarith
    have hid := alternating_choose_sum r m hm1
    have hnonneg : 0 ≤ ((-1 : ℝ) ^ r) * (Nat.choose (m - 1) r : ℝ) := by
      obtain ⟨k, rfl⟩ := heven
      rw [← two_mul, pow_mul]
      norm_num
    linarith

/-- Pointwise Bonferroni upper bound for odd truncation `r`:
for any `m : ℕ`, `(if 0 < m then 1 else 0) ≤ ∑ j ∈ Icc 1 r, (-1)^(j-1) * C(m, j)`. -/
lemma bonferroni_pointwise_upper (r m : ℕ) (hodd : Odd r) :
    (if 0 < m then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp only [lt_self_iff_false, ↓reduceIte]
    have hzero : ∀ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose 0 j : ℝ) = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp
    rw [Finset.sum_eq_zero hzero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    simp only [Nat.pos_of_ne_zero hm, ↓reduceIte]
    have hsplit : ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) =
        1 - ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hshift : ∑ k ∈ Finset.range r, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose m (k + 1) : ℝ) =
          -(∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) * (Nat.choose m j : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      linarith
    have hid := alternating_choose_sum r m hm1
    have hnonpos : ((-1 : ℝ) ^ r) * (Nat.choose (m - 1) r : ℝ) ≤ 0 := by
      obtain ⟨k, rfl⟩ := hodd
      rw [pow_add, pow_mul]
      norm_num
    linarith

/-- Helper: counting subsets of size `j` of a finite family of satisfied events gives `C(m, j)`. -/
lemma sum_powersetCard_indicator {α ι : Type*} [DecidableEq ι]
    (s : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)] (j : ℕ) (x : α) :
    (∑ T ∈ s.powersetCard j, if ∀ i ∈ T, E i x then (1 : ℝ) else 0) =
      (Nat.choose (s.filter (fun i => E i x)).card j : ℝ) := by
  rw [Finset.sum_boole]
  congr 1
  have heq : (s.powersetCard j).filter (fun T => ∀ i ∈ T, E i x) =
      (s.filter (fun i => E i x)).powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTs, hTj⟩, hTE⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hTs hi, hTE i hi⟩, hTj⟩
    · rintro ⟨hT, hTj⟩
      exact ⟨⟨fun i hi => (Finset.mem_filter.mp (hT hi)).1, hTj⟩,
        fun i hi => (Finset.mem_filter.mp (hT hi)).2⟩
  rw [heq, Finset.card_powersetCard]

/-- Truncated Bonferroni Lower Bound (even `r`) for any finite distribution `μ`. -/
theorem bonferroni_lower {α ι : Type*} [Fintype α] [DecidableEq ι]
    (μ : FinDist α) (s : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    (r : ℕ) (heven : Even r) :
    ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) ≤
      μ.event (fun x => ∃ i ∈ s, E i x) := by
  rw [μ.event_eq_expect]
  have hrhs : ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) =
      μ.expect (fun x => ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        (Nat.choose (s.filter (fun i => E i x)).card j : ℝ)) := by
    rw [μ.expect_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hinner : ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) =
        μ.expect (fun x => (Nat.choose (s.filter (fun i => E i x)).card j : ℝ)) := by
      simp_rw [FinDist.event_eq_expect]
      rw [← μ.expect_sum]
      unfold FinDist.expect
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only
      rw [sum_powersetCard_indicator]
    rw [hinner]
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hrhs]
  apply μ.expect_mono
  intro x
  have hiff : (∃ i ∈ s, E i x) ↔ 0 < (s.filter (fun i => E i x)).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [hiff]
  exact bonferroni_pointwise_lower r (s.filter (fun i => E i x)).card heven

/-- Truncated Bonferroni Upper Bound (odd `r`) for any finite distribution `μ`. -/
theorem bonferroni_upper {α ι : Type*} [Fintype α] [DecidableEq ι]
    (μ : FinDist α) (s : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    (r : ℕ) (hodd : Odd r) :
    μ.event (fun x => ∃ i ∈ s, E i x) ≤
      ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) := by
  rw [μ.event_eq_expect]
  have hrhs : ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) =
      μ.expect (fun x => ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
        (Nat.choose (s.filter (fun i => E i x)).card j : ℝ)) := by
    rw [μ.expect_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hinner : ∑ T ∈ s.powersetCard j, μ.event (fun x => ∀ i ∈ T, E i x) =
        μ.expect (fun x => (Nat.choose (s.filter (fun i => E i x)).card j : ℝ)) := by
      simp_rw [FinDist.event_eq_expect]
      rw [← μ.expect_sum]
      unfold FinDist.expect
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only
      rw [sum_powersetCard_indicator]
    rw [hinner]
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hrhs]
  apply μ.expect_mono
  intro x
  have hiff : (∃ i ∈ s, E i x) ↔ 0 < (s.filter (fun i => E i x)).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [hiff]
  exact bonferroni_pointwise_upper r (s.filter (fun i => E i x)).card hodd

end Erdos78CZ16

end

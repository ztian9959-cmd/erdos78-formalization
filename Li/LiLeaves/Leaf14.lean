module

public import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1
public import Mathlib
public import LiLeaves.Leaf14_Part1

@[expose] public section
namespace Leaf14
section
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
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
noncomputable def univUniform [Nonempty α] : FinDist α where
  prob _ := (1 : ℝ) / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]
noncomputable def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α with f x = y, μ.prob x
  nonneg y := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (f := μ.prob)
    rw [h, μ.sum_eq_one]
noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]
noncomputable def expect (μ : FinDist α) (g : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * g x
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
end FinDist
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section LeftoverHash
variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]
def IsUniversalHash (h : Seed → α → β) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ)
lemma sum_sq_prob_le_of_minEntropy (μ : FinDist α) (k : ℝ) (hk : μ.HasMinEntropy k) :
    ∑ x : α, (μ.prob x) ^ 2 ≤ (2 : ℝ) ^ (-k) := by
  calc
    ∑ x : α, (μ.prob x) ^ 2
      = ∑ x : α, μ.prob x * μ.prob x := by
          refine Finset.sum_congr rfl (fun x _ => sq (μ.prob x))
    _ ≤ ∑ x : α, μ.prob x * (2 : ℝ) ^ (-k) := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hk x) (μ.nonneg x))
    _ = (∑ x : α, μ.prob x) * (2 : ℝ) ^ (-k) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (-k) := by rw [μ.sum_eq_one, one_mul]
noncomputable def strongExtDist (μ : FinDist α) (h : Seed → α → β) : FinDist (Seed × β) :=
  (FinDist.univUniform (α := Seed)).prod μ |>.map (fun p => (p.1, h p.1 p.2))
omit [Nonempty β] in
lemma strongExtDist_prob (μ : FinDist α) (h : Seed → α → β) (s : Seed) (y : β) :
    (strongExtDist μ h).prob (s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with h s x = y, μ.prob x := by
  unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hxy : h s x = y <;> simp [hxy]
  · intro s' _ hs'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hs']
  · intro hmem; exact absurd (Finset.mem_univ s) hmem
end LeftoverHash
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section AlmostUniversalLHL
variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]
def IsAlmostUniversalHash (h : Seed → α → β) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ) + δ
lemma l2_dist_almostUniversal_le (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ)
    (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (add_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg hS_pos.le hδ))
            (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤
          S_card * (μ.prob x₁ * μ.prob x₁) + (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card + S_card * δ := by
          have h1 := (div_le_iff₀ hS_pos).mp hu
          have h2 : (1 / B_card + δ) * S_card = S_card / B_card + S_card * δ := by ring
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card + S_card * δ) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + (S_card / B_card + S_card * δ) := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ)) -
      1 / (S_card * B_card) = (1 / S_card) * ((2 : ℝ) ^ (-k) + δ) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith
theorem almost_universal_lhl (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ) (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_almostUniversal_le μ h k δ hδ huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) =
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le
end AlmostUniversalLHL
end Erdos78CZ16
end
section
open Polynomial
namespace Erdos78CZ16
section LiftingTheExponentThree
lemma lte_three_step (a : ℕ) (h1 : a % 3 = 1) (h9 : a % 9 ≠ 1) :
    ∀ k : ℕ, ∃ u : ℕ, u % 3 ≠ 0 ∧ a ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  intro k
  induction k with
  | zero =>
    refine ⟨a / 3, ?_, ?_⟩
    · omega
    · simp only [pow_zero, pow_one]; omega
  | succ m ih =>
    obtain ⟨u, hu3, hpow⟩ := ih
    have hexp : a ^ (3 ^ (m + 1)) = (a ^ (3 ^ m)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hexp, hpow]
    set B : ℕ := 3 ^ (m + 1)
    have hcalc : (1 + B * u) ^ 3 = 1 + (3 * B) * (u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3) := by
      have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      ring
    refine ⟨u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3, ?_, ?_⟩
    · have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      have h3m : u + 3 * b * u ^ 2 + 3 * b ^ 2 * u ^ 3 = u + 3 * (b * u ^ 2 + b ^ 2 * u ^ 3) := by ring
      rw [h3m, Nat.add_mul_mod_self_left]
      exact hu3
    · rw [hcalc]
      congr 1
      have : 3 * B = 3 ^ (m + 1 + 1) := by simp only [B, pow_succ']
      rw [this]
lemma two_mul_three_pow_dvd_of_dvd_pow_sub_one (p : ℕ) (hp : p % 9 = 2 ∨ p % 9 = 5)
    (k d : ℕ) (hd : 0 < d) (hdvd : 3 ^ (k + 1) ∣ (p ^ d - 1)) :
    2 * 3 ^ k ∣ d := by
  have hp_pos : 1 ≤ p := by omega
  have hp_mod3 : p % 3 = 2 := by omega
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, hp_mod3]
  have hp2_mod9 : p ^ 2 % 9 ≠ 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hp with h | h <;> simp [h]
  have h2dvd : 2 ∣ d := by
    have h3 : 3 ∣ p ^ d - 1 := (pow_dvd_pow 3 (Nat.succ_pos k)).trans hdvd
    have hmod1 : p ^ d % 3 = 1 := by
      have hge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
      omega
    have hpow_mod : p ^ d % 3 = (2 ^ d) % 3 := by
      have hcon : p ≡ 2 [MOD 3] := hp_mod3
      exact hcon.pow d
    rw [hpow_mod] at hmod1
    by_contra hodd
    have hd_mod2 : d % 2 = 1 := by omega
    have h2pow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ihn =>
        have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
        rw [this, Nat.mul_mod, ihn]
    have hd_eq : d = 2 * (d / 2) + 1 := by omega
    rw [hd_eq, h2pow] at hmod1
    omega
  obtain ⟨m, rfl⟩ := h2dvd
  have hm_pos : 0 < m := by omega
  suffices h3k : 3 ^ k ∣ m by
    obtain ⟨q, rfl⟩ := h3k
    exact ⟨q, by ring⟩
  have hv_bound : ∀ v r : ℕ, r % 3 ≠ 0 → 3 ^ (k + 1) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) → k ≤ v := by
    intro v r hr3 hdiv
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu3, hpow⟩ := lte_three_step (p ^ 2) hp2_mod3 hp2_mod9 v
    have hmod : ∀ n : ℕ, (1 + 3 ^ (v + 1) * u) ^ n % 3 ^ (v + 2) =
        (1 + 3 ^ (v + 1) * (u * n)) % 3 ^ (v + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod, ihj, ← Nat.mul_mod]
        have hstep : (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u) =
            (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by
          have : 3 ^ (v + 1) * 3 ^ (v + 1) = 3 ^ (v + 2) * 3 ^ v := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u)
              = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 1) * 3 ^ (v + 1)) * (u ^ 2 * j) := by ring
            _ = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 2) * 3 ^ v) * (u ^ 2 * j) := by rw [this]
            _ = (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by ring
        rw [hstep, Nat.add_mul_mod_self_left]
    have hdiv2 : 3 ^ (v + 2) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) :=
      (pow_dvd_pow 3 (by omega : v + 2 ≤ k + 1)).trans hdiv
    have hge1 : 1 ≤ (p ^ 2) ^ (3 ^ v * r) := Nat.one_le_pow _ _ (by positivity)
    have hrem1 : (p ^ 2) ^ (3 ^ v * r) % 3 ^ (v + 2) = 1 := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      obtain ⟨q, hq⟩ := hdiv2
      have h1 : (p ^ 2) ^ (3 ^ v * r) = 3 ^ (v + 2) * q + 1 := by omega
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hgt1]
    rw [pow_mul, hpow, hmod r] at hrem1
    have h3dvd : 3 ^ (v + 2) ∣ 3 ^ (v + 1) * (u * r) := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at hrem1
      have hlt2 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) < 3 ^ (v + 2) := Nat.mod_lt _ (by positivity)
      by_cases h0 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) = 0
      · exact h0
      · have hle : 1 + 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) ≤ 3 ^ (v + 2) := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hrem1; omega
        · rw [heq, Nat.mod_self] at hrem1; omega
    have h3_ur : 3 ∣ u * r := by
      have hpow_eq : 3 ^ (v + 2) = 3 ^ (v + 1) * 3 := by rw [pow_succ]
      rw [hpow_eq] at h3dvd
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (v + 1))).mp h3dvd
    have hmod_ur : (u * r) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3_ur
    rw [Nat.mul_mod] at hmod_ur
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases ‹u % 3 = 1 ∨ u % 3 = 2› with hu | hu <;>
    rcases ‹r % 3 = 1 ∨ r % 3 = 2› with hr | hr <;>
    simp [hu, hr] at hmod_ur
  have hfactor : ∀ n : ℕ, 0 < n → ∃ v r : ℕ, r % 3 ≠ 0 ∧ n = 3 ^ v * r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h3 : n % 3 = 0
      · have hlt : n / 3 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : 0 < n / 3 := by omega
        obtain ⟨v, r, hr3, hEq⟩ := ih (n / 3) hlt hpos
        refine ⟨v + 1, r, hr3, ?_⟩
        rw [pow_succ', mul_assoc, ← hEq]
        omega
      · exact ⟨0, n, h3, by simp⟩
  obtain ⟨v, r, hr3, rfl⟩ := hfactor m hm_pos
  have hdiv' : 3 ^ (k + 1) ∣ (p ^ 2) ^ (3 ^ v * r) - 1 := by
    rw [← pow_mul]
    exact hdvd
  have hkv : k ≤ v := hv_bound v r hr3 hdiv'
  exact (pow_dvd_pow 3 hkv).trans (dvd_mul_right (3 ^ v) r)
end LiftingTheExponentThree
section ExplicitIrreducible
noncomputable def explicitIrredPoly (p k : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1
lemma explicitIrredPoly_natDegree (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).natDegree = 2 * 3 ^ k := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree < 2 * 3 ^ k := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    omega
  have h2 : (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree = 2 * 3 ^ k := by simp
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; exact h1), h2]
lemma explicitIrredPoly_monic (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).Monic := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree <
      (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    simp only [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc]
  exact (Polynomial.monic_X_pow (2 * 3 ^ k)).add_of_left (Polynomial.degree_lt_degree h1)
theorem explicitIrredPoly_irreducible (p k : ℕ) [Fact p.Prime] (hp : p % 9 = 2 ∨ p % 9 = 5) :
    Irreducible (explicitIrredPoly p k) := by
  classical
  set E := explicitIrredPoly p k
  have hE_monic : E.Monic := explicitIrredPoly_monic p k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree p k
  have hE_ne0 : E ≠ 0 := hE_monic.ne_zero
  have hE_not_unit : ¬ IsUnit E := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 2 * 3 ^ k := by positivity
    omega
  obtain ⟨q, hq_irred, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_ne0
  have hq_ne0 : q ≠ 0 := hq_irred.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hcoeff_ne : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
    exact hq_irred.not_isUnit hq_unit
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {q}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irred
  let _instFieldK : Field (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.mk I
  let α : Polynomial (ZMod p) ⧸ I := mk Polynomial.X
  have hmkq : mk q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  have hmkE : mk E = 0 := by
    obtain ⟨g, hg⟩ := hq_dvd
    rw [hg, map_mul, hmkq, zero_mul]
  have hE_rel : α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1 = 0 := by
    have h := hmkE
    simp only [E, explicitIrredPoly, map_add, map_pow, map_one] at h
    exact h
  have hα_pow : α ^ (3 ^ (k + 1)) = 1 := by
    have hmul : (α ^ (3 ^ k) - 1) * (α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1) =
        α ^ (3 ^ (k + 1)) - 1 := by
      have h2 : α ^ (2 * 3 ^ k) = (α ^ (3 ^ k)) ^ 2 := by rw [← pow_mul, mul_comm]
      have h3 : α ^ (3 ^ (k + 1)) = (α ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [h2, h3]; ring
    rw [hE_rel, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hα_ne1 : α ^ (3 ^ k) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at hE_rel
    have h3zero : (3 : Polynomial (ZMod p) ⧸ I) = 0 := by
      have : (1 : Polynomial (ZMod p) ⧸ I) + 1 + 1 = 3 := by norm_num
      rw [← this]; exact hE_rel
    have h3zmod : mk (Polynomial.C (3 : ZMod p)) = 0 := by
      simpa only [map_ofNat] using h3zero
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hprime : p.Prime := Fact.out
      have h2le : 2 ≤ p := hprime.two_le
      have hp_eq : p = 2 ∨ p = 3 := by omega
      rcases hp_eq with rfl | rfl
      · exact absurd hdvd3 (by decide)
      · rcases hp with h | h <;> norm_num at h
    have hu : IsUnit (Polynomial.C (3 : ZMod p)) := (IsUnit.mk0 _ h3ne).map Polynomial.C
    have huK : IsUnit (mk (Polynomial.C (3 : ZMod p))) := hu.map mk
    rw [h3zmod] at huK
    exact not_isUnit_zero huK
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have h1 : (0 : Polynomial (ZMod p) ⧸ I) ^ (3 ^ (k + 1)) = 0 := zero_pow (by positivity)
    rw [← h0, hα_pow] at h1
    exact one_ne_zero (h1.trans h0)
  have hord : orderOf α = 3 ^ (k + 1) := by
    have hdvd_ord : orderOf α ∣ 3 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hα_pow
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd_ord
    by_cases hjk : j ≤ k
    · exfalso
      apply hα_ne1
      have hdj : orderOf α ∣ 3 ^ k := by rw [hjeq]; exact pow_dvd_pow 3 hjk
      exact orderOf_dvd_iff_pow_eq_one.mp hdj
    · have : j = k + 1 := by omega
      rw [hjeq, this]
  have hq_monic_unit : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne0
  let qm : Polynomial (ZMod p) := Polynomial.C (q.leadingCoeff⁻¹) * q
  have hqm_monic : qm.Monic := by
    unfold qm
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hq_monic_unit]
  have hqm_deg : qm.natDegree = q.natDegree := by
    unfold qm
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hq_monic_unit)]
  have hI_eq : I = Ideal.span {qm} := by
    ext x
    simp only [I, Ideal.mem_span_singleton, qm]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨Polynomial.C q.leadingCoeff * g, ?_⟩
      calc
        q * g = 1 * (q * g) := (one_mul _).symm
        _ = Polynomial.C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * g) := by
            rw [inv_mul_cancel₀ hq_monic_unit, map_one]
        _ = Polynomial.C q.leadingCoeff⁻¹ * q * (Polynomial.C q.leadingCoeff * g) := by
            rw [map_mul]; ring
    · rintro ⟨g, rfl⟩
      exact ⟨Polynomial.C q.leadingCoeff⁻¹ * g, by ring⟩
  let toQ : (Fin q.natDegree → ZMod p) → (Polynomial (ZMod p) ⧸ I) :=
    fun c => mk (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val)
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro c₁ c₂ heq
      let p₁ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₁ j) * Polynomial.X ^ j.val
      let p₂ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₂ j) * Polynomial.X ^ j.val
      have hsub0 : mk (p₁ - p₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      have hmem : p₁ - p₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
      rw [Ideal.mem_span_singleton] at hmem
      have hdeg_lt : ∀ c : Fin q.natDegree → ZMod p,
          (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree < q.natDegree := by
        intro c
        have hle : (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree ≤
            q.natDegree - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
          calc
            (Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree
              ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + j.val := by simp
            _ ≤ q.natDegree - 1 := by omega
        omega
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hmem (sub_ne_zero.mpr hne)
        have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le p₁ p₂)
          (max_lt (hdeg_lt c₁) (hdeg_lt c₂))
        omega
      funext j
      have hc1 : p₁.coeff j.val = c₁ j := by
        unfold p₁
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hc2 : p₂.coeff j.val = c₂ j := by
        unfold p₂
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [← hc1, ← hc2, hp_eq]
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      let r := f %ₘ qm
      have hr_deg : r.natDegree < q.natDegree := by
        rw [← hqm_deg]
        exact Polynomial.natDegree_modByMonic_lt f hqm_monic
          (fun h1 => by rw [h1, Polynomial.natDegree_one] at hqm_deg; omega)
      refine ⟨fun j => r.coeff j.val, ?_⟩
      have hr_eq : ∑ j : Fin q.natDegree, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val = r := by
        ext n
        rw [Polynomial.finsetSum_coeff]
        by_cases hn : n < q.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hj
            have hne : n ≠ j.val := fun h => hj (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro j _
            have hne : n ≠ j.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      dsimp only [toQ]
      rw [hr_eq]
      have hdiff : f - r ∈ I := by
        rw [hI_eq, Ideal.mem_span_singleton]
        have hdiv := Polynomial.modByMonic_add_div f qm
        refine ⟨f /ₘ qm, ?_⟩
        calc
          f - r = (r + qm * (f /ₘ qm)) - r := by rw [hdiv]
          _ = qm * (f /ₘ qm) := by ring
      have hsub0 : mk (f - r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
      rw [map_sub] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
  let _instFintypeK : Fintype (Polynomial (ZMod p) ⧸ I) := Fintype.ofBijective toQ htoQ_bij
  have hcardK : Fintype.card (Polynomial (ZMod p) ⧸ I) = p ^ q.natDegree := by
    rw [← Fintype.card_of_bijective htoQ_bij]
    simp [ZMod.card]
  have hflt : α ^ (p ^ q.natDegree - 1) = 1 := by
    let u : (Polynomial (ZMod p) ⧸ I)ˣ := Units.mk0 α hα_ne0
    have hu_pow : u ^ (Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ) = 1 := pow_card_eq_one
    have hcard_units : Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ = p ^ q.natDegree - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_units] at hu_pow
    exact congrArg Units.val hu_pow
  have hdvd_flt : 3 ^ (k + 1) ∣ p ^ q.natDegree - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h23dvd : 2 * 3 ^ k ∣ q.natDegree :=
    two_mul_three_pow_dvd_of_dvd_pow_sub_one p hp k q.natDegree hq_deg_pos hdvd_flt
  have hq_ge : E.natDegree ≤ q.natDegree := by
    rw [hE_deg]
    exact Nat.le_of_dvd hq_deg_pos h23dvd
  obtain ⟨g, hg⟩ := hq_dvd
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hE_ne0 hg
  have hdeg_add : E.natDegree = q.natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hq_ne0 hg_ne0]
  have hg_deg0 : g.natDegree = 0 := by omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
    have hcoeff_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, hc, map_zero]
    exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
  exact (Associated.irreducible ⟨hg_unit.unit, by simp [← hg]⟩ hq_irred)
end ExplicitIrreducible
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section FieldTruncPolyAffine
variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]
def fieldPolyEval {d : ℕ} (x : Fin (d + 1) → F) (r : F) : F :=
  ∑ i : Fin (d + 1), x i * r ^ i.val
noncomputable def fieldCoeffPoly {d : ℕ} (x : Fin (d + 1) → F) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.C (x i) * Polynomial.X ^ i.val
lemma fieldCoeffPoly_eval {d : ℕ} (x : Fin (d + 1) → F) (r : F) :
    (fieldCoeffPoly x).eval r = fieldPolyEval x r := by
  unfold fieldCoeffPoly fieldPolyEval
  simp [Polynomial.eval_finsetSum]
lemma fieldCoeffPoly_natDegree_le {d : ℕ} (x : Fin (d + 1) → F) :
    (fieldCoeffPoly x).natDegree ≤ d := by
  unfold fieldCoeffPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun i _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega
lemma fieldCoeffPoly_coeff {d : ℕ} (x : Fin (d + 1) → F) (i : Fin (d + 1)) :
    (fieldCoeffPoly x).coeff i.val = x i := by
  unfold fieldCoeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm
theorem fieldPolyEval_collision_card_le {d : ℕ} (x y : Fin (d + 1) → F) (hxy : x ≠ y) :
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card ≤ d := by
  let P : Polynomial F := fieldCoeffPoly x - fieldCoeffPoly y
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hxy; funext i
    have hc := congrArg (fun q : Polynomial F => q.coeff i.val) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, fieldCoeffPoly_coeff] at hc
    exact sub_eq_zero.mp hc
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (fieldCoeffPoly_natDegree_le x) (fieldCoeffPoly_natDegree_le y))
  have hsub : Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r) ⊆ P.roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, fieldCoeffPoly_eval, hr.2, sub_self]
  calc
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hP_deg
theorem fieldAffineTrunc_isUniversal (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsUniversalHash (fun (ab : F × F) (u : F) => proj (ab.1 * u + ab.2)) := by
  intro u₁ u₂ hne
  have hF_card : Fintype.card F = Fintype.card Y * m := by
    have h1 : Fintype.card F = ∑ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    simp_rw [hfib]
    simp [Finset.sum_const, nsmul_eq_mul]
  let e : F × F ≃ F × F :=
    { toFun := fun ⟨a, b⟩ => (a * u₁ + b, a * u₂ + b)
      invFun := fun ⟨z₁, z₂⟩ => ((z₁ - z₂) * (u₁ - u₂)⁻¹, z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁)
      left_inv := fun ⟨a, b⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring, mul_assoc,
            mul_inv_cancel₀ hsub, mul_one]
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring,
            show a * (u₁ - u₂) * (u₁ - u₂)⁻¹ * u₁ = a * ((u₁ - u₂) * (u₁ - u₂)⁻¹) * u₁ by ring,
            mul_inv_cancel₀ hsub, mul_one]
          ring
      right_inv := fun ⟨z₁, z₂⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · ring
        · have h1 : (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₂ + (z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁) =
              z₁ - (z₁ - z₂) * ((u₁ - u₂)⁻¹ * (u₁ - u₂)) := by ring
          rw [h1, inv_mul_cancel₀ hsub, mul_one]; ring }
  have hcoll_card : (Finset.univ.filter (fun ab : F × F =>
      proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card = Fintype.card Y * (m * m) := by
    have hbij : (Finset.univ.filter (fun ab : F × F =>
        proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card =
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card := by
      refine Finset.card_bij (fun ab _ => e ab) ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_filter] at hab ⊢
        exact ⟨Finset.mem_univ _, hab.2⟩
      · intro ab₁ _ ab₂ _ heq; exact e.injective heq
      · intro zz hzz
        rw [Finset.mem_filter] at hzz
        refine ⟨e.symm zz, ?_, e.apply_symm_apply zz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg Prod.fst (e.apply_symm_apply zz)
        have h2 := congrArg Prod.snd (e.apply_symm_apply zz)
        dsimp only [e, Equiv.coe_fn_mk] at h1 h2
        rw [h1, h2]; exact hzz.2
    rw [hbij]
    have hpart : (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card =
        ∑ y : Y, (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun zz : F × F => proj zz.1)
        (s := Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2))
        (t := (Finset.univ : Finset Y)) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1; ext zz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h12, h1y⟩; exact ⟨h1y, h12.symm.trans h1y⟩
      · rintro ⟨h1y, h2y⟩; exact ⟨h1y.trans h2y.symm, h1y⟩
    rw [hpart]
    have hprod_card : ∀ y : Y,
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card = m * m := by
      intro y
      have heq : Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y) =
          (Finset.univ.filter (fun z : F => proj z = y)) ×ˢ
          (Finset.univ.filter (fun z : F => proj z = y)) := by
        ext ⟨z₁, z₂⟩; simp
      rw [heq, Finset.card_product, hfib y]
    simp_rw [hprod_card]
    simp [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hcoll_card, Fintype.card_prod, hF_card]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    have hm0_nat : m = 0 := Nat.cast_eq_zero.mp hm0
    rw [hm0_nat, mul_zero] at hF_card
    exact Fintype.card_ne_zero hF_card
  push_cast
  field_simp [hY_ne, hm_ne]
  exact le_rfl
def fieldTruncPolyAffineExt {d : ℕ} (proj : F → Y)
    (s : F × (F × F)) (x : Fin (d + 1) → F) : Y :=
  proj (s.2.1 * fieldPolyEval x s.1 + s.2.2)
theorem fieldTruncPolyAffineExt_isAlmostUniversal {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsAlmostUniversalHash (fieldTruncPolyAffineExt (d := d) proj)
      ((d : ℝ) / (Fintype.card F : ℝ)) := by
  have huniv := fieldAffineTrunc_isUniversal proj m hfib
  intro x₁ x₂ hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_eq :
      ((Finset.univ.filter (fun s : F × (F × F) =>
          fieldTruncPolyAffineExt proj s x₁ = fieldTruncPolyAffineExt proj s x₂)).card : ℝ) /
        (Fintype.card (F × (F × F)) : ℝ) =
      ∑ r : F, ∑ ab : F × F,
        if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0 := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [hlhs_eq]
  have hsplit : ∀ r : F,
      (∑ ab : F × F, if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) ≤
      (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
        else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
    intro r
    have hcard_prod : (Fintype.card (F × (F × F)) : ℝ) =
        (Fintype.card F : ℝ) * (Fintype.card (F × F) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    by_cases hcol : fieldPolyEval x₁ r = fieldPolyEval x₂ r
    · simp only [hcol, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
      field_simp [hF_pos.ne', hS_pos.ne']
      exact le_rfl
    · simp only [hcol, ↓reduceIte]
      have h2 := huniv (fieldPolyEval x₁ r) (fieldPolyEval x₂ r) hcol
      have h2_sum : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) ≤ (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact h2
      have hfactor : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) =
          (1 : ℝ) / (Fintype.card F : ℝ) *
          (∑ ab : F × F,
            if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
            then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        split_ifs
        · rw [hcard_prod]; ring
        · ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left h2_sum (by positivity)
  calc
    ∑ r : F, ∑ ab : F × F,
        (if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
         then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0)
      ≤ ∑ r : F, (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
          else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) :=
        Finset.sum_le_sum (fun r _ => hsplit r)
    _ ≤ ∑ r : F, ((if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ) else 0) +
          (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) := by positivity
        split_ifs <;> linarith
    _ = ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) /
          (Fintype.card F : ℝ) + (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) =
            (1 : ℝ) / (Fintype.card Y : ℝ) := by
          field_simp [hF_pos.ne']
        rw [h1, mul_one_div]
    _ ≤ (1 : ℝ) / (Fintype.card Y : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
        have hdeg : ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast fieldPolyEval_collision_card_le x₁ x₂ hne
        have hdiv := div_le_div_of_nonneg_right hdeg hF_pos.le
        linarith
theorem fieldTruncPolyAffineExt_strongExt {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m)
    (μ : FinDist (Fin (d + 1) → F)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (fieldTruncPolyAffineExt (d := d) proj)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (Fintype.card F : ℝ))) :=
  almost_universal_lhl μ (fieldTruncPolyAffineExt proj) k ((d : ℝ) / (Fintype.card F : ℝ))
    (by positivity) (fieldTruncPolyAffineExt_isAlmostUniversal proj m hfib) hk
end FieldTruncPolyAffine
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section ExplicitBinField
abbrev BinField (k : ℕ) :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))
lemma explicitIrredPoly_two_irred (k : ℕ) : Irreducible (explicitIrredPoly 2 k) :=
  explicitIrredPoly_irreducible 2 k (Or.inl rfl)
lemma explicitIrredPoly_two_monic (k : ℕ) : (explicitIrredPoly 2 k).Monic :=
  explicitIrredPoly_monic 2 k
lemma explicitIrredPoly_two_natDegree (k : ℕ) : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k :=
  explicitIrredPoly_natDegree 2 k
instance binField_isMaximal (k : ℕ) :
    (Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (explicitIrredPoly_two_irred k)
noncomputable instance binField_field (k : ℕ) : Field (BinField k) :=
  Ideal.Quotient.field _
noncomputable def bitsToPoly (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin (2 * 3 ^ k), Polynomial.C (v i) * Polynomial.X ^ i.val
lemma bitsToPoly_coeff (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) (i : Fin (2 * 3 ^ k)) :
    (bitsToPoly k v).coeff i.val = v i := by
  unfold bitsToPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm
lemma bitsToPoly_degree_lt (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) :
    (bitsToPoly k v).degree < (explicitIrredPoly 2 k).degree := by
  have hdegE : (explicitIrredPoly 2 k).degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (explicitIrredPoly_two_monic k).ne_zero,
      explicitIrredPoly_two_natDegree k]
  rw [hdegE]
  unfold bitsToPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * 3 ^ k))]
  intro i _
  have h1 : (Polynomial.C (v i) * Polynomial.X ^ i.val).degree ≤ (i.val : WithBot ℕ) := by
    calc
      (Polynomial.C (v i) * Polynomial.X ^ i.val).degree
        ≤ (Polynomial.C (v i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i.val : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add (Polynomial.degree_C_le (a := v i)) le_rfl
      _ = (i.val : WithBot ℕ) := zero_add _
  exact h1.trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
noncomputable def bitsToBinFieldEquiv (k : ℕ) :
    (Fin (2 * 3 ^ k) → ZMod 2) ≃ BinField k := by
  classical
  let E := explicitIrredPoly 2 k
  have hE_monic : E.Monic := explicitIrredPoly_two_monic k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_two_natDegree k
  refine
    { toFun := fun v => Ideal.Quotient.mk _ (bitsToPoly k v)
      invFun := fun z =>
        let r := (Quotient.out z) %ₘ E
        fun i => r.coeff i.val
      left_inv := fun v => by
        funext i
        dsimp only
        have hmk : Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) =
            Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v) := Quotient.out_eq _
        have hdvd : E ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v := by
          have hmem : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v ∈
              Ideal.span ({E} : Set (Polynomial (ZMod 2))) :=
            Ideal.Quotient.eq.mp hmk
          exact Ideal.mem_span_singleton.mp hmem
        have hmod_eq : (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) %ₘ E =
            bitsToPoly k v := by
          have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) =
              bitsToPoly k v + (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v) := by
            ring
          obtain ⟨q, hq⟩ := hdvd
          rw [hsub, hq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (bitsToPoly_degree_lt k v)]
          have hmul : (E * q) %ₘ E = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (dvd_mul_right E q)
          rw [hmul, add_zero]
        rw [hmod_eq, bitsToPoly_coeff]
      right_inv := fun z => by
        dsimp only
        let r := (Quotient.out z) %ₘ E
        have hr_deg : r.degree < E.degree := Polynomial.degree_modByMonic_lt _ hE_monic
        have hr_eq : bitsToPoly k (fun i => r.coeff i.val) = r := by
          ext n
          by_cases hn : n < 2 * 3 ^ k
          · exact bitsToPoly_coeff k (fun i => r.coeff i.val) ⟨n, hn⟩
          · push Not at hn
            have hL : (bitsToPoly k (fun i => r.coeff i.val)).coeff n = 0 := by
              unfold bitsToPoly
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hne : n ≠ i.val := by omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            have hR : r.coeff n = 0 := by
              apply Polynomial.coeff_eq_zero_of_degree_lt
              have hdegE : E.degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
                rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
              rw [hdegE] at hr_deg
              exact hr_deg.trans_le (WithBot.coe_le_coe.mpr hn)
            rw [hL, hR]
        rw [hr_eq]
        have hdvd : E ∣ (r - Quotient.out z) := by
          have hdiv := Polynomial.modByMonic_add_div (Quotient.out z) E
          refine ⟨-(Quotient.out z /ₘ E), ?_⟩
          linear_combination hdiv
        have hquot_eq : Ideal.Quotient.mk (Ideal.span {E}) r =
            Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out z) :=
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
        rw [hquot_eq]
        exact Quotient.out_eq z }
noncomputable instance binField_fintype (k : ℕ) : Fintype (BinField k) :=
  Fintype.ofEquiv _ (bitsToBinFieldEquiv k)
noncomputable instance binField_decEq (k : ℕ) : DecidableEq (BinField k) :=
  Classical.decEq _
lemma binField_card (k : ℕ) : Fintype.card (BinField k) = 2 ^ (2 * 3 ^ k) := by
  have h := Fintype.card_congr (bitsToBinFieldEquiv k)
  simpa [Fintype.card_fun, ZMod.card] using h.symm
noncomputable def binFieldTrunc (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (z : BinField k) : Fin b → ZMod 2 :=
  fun i => (bitsToBinFieldEquiv k).symm z ⟨i.val, lt_of_lt_of_le i.isLt hb⟩
theorem binFieldTrunc_fiber_card (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (y : Fin b → ZMod 2) :
    (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      2 ^ (2 * 3 ^ k - b) := by
  classical
  let e := bitsToBinFieldEquiv k
  have hbij : (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      (Finset.univ : Finset (Fin (2 * 3 ^ k - b) → ZMod 2)).card := by
    refine Finset.card_bij
      (fun z _ => fun j : Fin (2 * 3 ^ k - b) => e.symm z ⟨b + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      apply e.symm.injective
      funext m
      by_cases hm : m.val < b
      · have h1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨m.val, hm⟩
        have h2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨m.val, hm⟩
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨m.val - b, by omega⟩
        dsimp only at h3
        have hm_eq : (⟨b + (m.val - b), by omega⟩ : Fin (2 * 3 ^ k)) = m := Fin.ext (by dsimp only; omega)
        rwa [hm_eq] at h3
    · intro tail _
      let v : Fin (2 * 3 ^ k) → ZMod 2 := fun m =>
        if hm : m.val < b then y ⟨m.val, hm⟩ else tail ⟨m.val - b, by omega⟩
      refine ⟨e v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        unfold binFieldTrunc
        simp only [e, Equiv.symm_apply_apply, v, dif_pos i.isLt]
      · funext j
        simp only [e, Equiv.symm_apply_apply, v]
        have hnot : ¬ (b + j.val < b) := by omega
        simp only [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
theorem binFieldTruncExt_strongExt (k b d : ℕ) (hb : b ≤ 2 * 3 ^ k)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_ent : ℝ) (hk : μ.HasMinEntropy k_ent) :
    FinDist.tvd
      (strongExtDist μ (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k b hb)))
      FinDist.univUniform ≤
    (1 / 2 : ℝ) * Real.sqrt
      ((2 : ℝ) ^ b * ((2 : ℝ) ^ (-k_ent) + (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k))) := by
  classical
  have h := fieldTruncPolyAffineExt_strongExt (d := d) (binFieldTrunc k b hb)
    (2 ^ (2 * 3 ^ k - b)) (binFieldTrunc_fiber_card k b hb) μ k_ent hk
  have hY : (Fintype.card (Fin b → ZMod 2) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_fun, ZMod.card]
  have hF : (Fintype.card (BinField k) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ k) := by
    rw [binField_card k]; push_cast; rfl
  rw [hY, hF] at h
  exact h
end ExplicitBinField
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset Polynomial Erdos78CZ16
namespace LeafA
abbrev bfWidth (k : ℕ) : ℕ := 2 * 3 ^ k
lemma bfWidth_pos (k : ℕ) : 0 < bfWidth k := by
  dsimp [bfWidth]; positivity
lemma bfHalf_lt_bfWidth (k : ℕ) : 3 ^ k < bfWidth k := by
  have h : 0 < 3 ^ k := by positivity
  dsimp [bfWidth]
  omega
noncomputable def binFieldOfNat (k u : ℕ) : BinField k :=
  bitsToBinFieldEquiv k (fun i => if u.testBit i.val then 1 else 0)
def natOfBits {b : ℕ} (v : Fin b → ZMod 2) : ℕ :=
  ∑ i : Fin b, (v i).val * 2 ^ i.val
noncomputable def natOfBinField (k : ℕ) (z : BinField k) : ℕ :=
  natOfBits ((bitsToBinFieldEquiv k).symm z)
lemma natOfBits_lt {b : ℕ} (v : Fin b → ZMod 2) : natOfBits v < 2 ^ b := by
  induction b with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b := by
      simpa [natOfBits] using ih (fun i : Fin b => v i.castSucc)
    have h2 : (v (Fin.last b)).val ≤ 1 := by
      have := (v (Fin.last b)).val_lt
      omega
    have h3 : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by
      simpa using Nat.mul_le_mul_right (2 ^ b) h2
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ']
    omega
lemma natOfBits_testBit {b : ℕ} (v : Fin b → ZMod 2) (j : ℕ) :
    (natOfBits v).testBit j = if h : j < b then decide ((v ⟨j, h⟩).val = 1) else false := by
  induction b generalizing j with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b :=
      natOfBits_lt (fun x : Fin b => v x.castSucc)
    have hbit_eq :
        (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b).testBit j =
        if j < b then (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val).testBit j
        else if j = b then decide ((v (Fin.last b)).val = 1) else false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjb : j < b
      · rw [if_pos hjb]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hjb
        obtain ⟨q, hq⟩ := hdvd
        have hdiv :
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ j =
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
              (v (Fin.last b)).val * (2 * q) := by
          have : (v (Fin.last b)).val * 2 ^ b = ((v (Fin.last b)).val * (2 * q)) * 2 ^ j := by
            rw [hq, pow_succ]; ring
          rw [this, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
        have hmod : ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
            (v (Fin.last b)).val * (2 * q)) % 2 =
            ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j) % 2 := by
          have : (v (Fin.last b)).val * (2 * q) = 2 * ((v (Fin.last b)).val * q) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod]
      · rw [if_neg hjb]
        by_cases hjeq : j = b
        · rw [if_pos hjeq, hjeq]
          have hdiv :
              (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ b =
              (v (Fin.last b)).val := by
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
          rw [hdiv]
          have hvlt : (v (Fin.last b)).val < 2 := (v (Fin.last b)).val_lt
          interval_cases ((v (Fin.last b)).val) <;> rfl
        · rw [if_neg hjeq]
          have hgt : b + 1 ≤ j := by omega
          have hsum_lt : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ j := by
            have hv1 : (v (Fin.last b)).val ≤ 1 := by have := (v (Fin.last b)).val_lt; omega
            have h1 : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ (b + 1) := by
              rw [pow_succ']
              have : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by simpa using Nat.mul_le_mul_right (2 ^ b) hv1
              omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
          rw [Nat.div_eq_of_lt hsum_lt]
          rfl
    rw [hbit_eq]
    by_cases hjb : j < b
    · rw [if_pos hjb, dif_pos (Nat.lt_succ_of_lt hjb)]
      have hih := ih (fun x : Fin b => v x.castSucc) j
      unfold natOfBits at hih
      rw [hih, dif_pos hjb]
      rfl
    · rw [if_neg hjb]
      by_cases hjeq : j = b
      · subst hjeq
        rw [if_pos rfl, dif_pos (Nat.lt_succ_self j)]
        rfl
      · rw [if_neg hjeq, dif_neg (by omega)]
lemma natOfBinField_lt (k : ℕ) (z : BinField k) : natOfBinField k z < 2 ^ bfWidth k :=
  natOfBits_lt _
lemma natOfBinField_testBit (k : ℕ) (z : BinField k) (j : ℕ) :
    (natOfBinField k z).testBit j =
      if h : j < bfWidth k then decide (((bitsToBinFieldEquiv k).symm z ⟨j, h⟩).val = 1) else false :=
  natOfBits_testBit _ j
lemma binFieldOfNat_natOfBinField (k : ℕ) (z : BinField k) :
    binFieldOfNat k (natOfBinField k z) = z := by
  unfold binFieldOfNat
  have hfun : (fun i : Fin (2 * 3 ^ k) => if (natOfBinField k z).testBit i.val then (1 : ZMod 2) else 0) =
      (bitsToBinFieldEquiv k).symm z := by
    funext i
    rw [natOfBinField_testBit k z i.val, dif_pos i.isLt]
    generalize (bitsToBinFieldEquiv k).symm z i = b
    fin_cases b <;> rfl
  rw [hfun, Equiv.apply_symm_apply]
lemma natOfBinField_binFieldOfNat (k u : ℕ) :
    natOfBinField k (binFieldOfNat k u) = u % 2 ^ bfWidth k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [natOfBinField_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < bfWidth k
  · rw [dif_pos hj, decide_eq_true hj, Bool.true_and]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases u.testBit j <;> rfl
  · rw [dif_neg hj, decide_eq_false hj, Bool.false_and]
lemma binFieldOfNat_mod (k u : ℕ) : binFieldOfNat k (u % 2 ^ bfWidth k) = binFieldOfNat k u := by
  unfold binFieldOfNat
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
lemma binFieldOfNat_zero (k : ℕ) : binFieldOfNat k 0 = 0 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp [bitsToPoly]
lemma binFieldOfNat_one (k : ℕ) : binFieldOfNat k 1 = 1 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk]
  have hpoly : bitsToPoly k (fun i : Fin (2 * 3 ^ k) => if (1 : ℕ).testBit i.val then (1 : ZMod 2) else 0) = 1 := by
    unfold bitsToPoly
    rw [Finset.sum_eq_single (⟨0, bfWidth_pos k⟩ : Fin (2 * 3 ^ k))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have htb : (1 : ℕ).testBit i.val = false := by
        cases hval : i.val with
        | zero => exact absurd hval hne
        | succ m => simp [Nat.testBit_succ]
      simp [htb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hpoly]
  exact map_one _
def gf2Add (L u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if u.testBit i ≠ v.testBit i then 2 ^ i else 0
lemma gf2Add_eq_natOfBits (L u v : ℕ) :
    gf2Add L u v =
      natOfBits (fun i : Fin L =>
        (if u.testBit i.val then (1 : ZMod 2) else 0) +
        (if v.testBit i.val then (1 : ZMod 2) else 0)) := by
  unfold gf2Add natOfBits
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  cases u.testBit i.val <;> cases v.testBit i.val <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]
lemma gf2Add_lt (L u v : ℕ) : gf2Add L u v < 2 ^ L := by
  rw [gf2Add_eq_natOfBits]; exact natOfBits_lt _
lemma gf2Add_testBit (L u v j : ℕ) :
    (gf2Add L u v).testBit j = if j < L then xor (u.testBit j) (v.testBit j) else false := by
  rw [gf2Add_eq_natOfBits, natOfBits_testBit]
  by_cases hj : j < L
  · rw [dif_pos hj, if_pos hj]
    cases u.testBit j <;> cases v.testBit j <;> decide
  · rw [dif_neg hj, if_neg hj]
lemma binFieldOfNat_gf2Add (k u v : ℕ) :
    binFieldOfNat k (gf2Add (bfWidth k) u v) = binFieldOfNat k u + binFieldOfNat k v := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk, ← map_add]
  congr 1
  unfold bitsToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [gf2Add_testBit, if_pos i.isLt]
  cases u.testBit i.val <;> cases v.testBit i.val
  · simp
  · simp
  · simp
  · rw [← add_mul, ← map_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]
def gf2MulX (k u : ℕ) : ℕ :=
  let L := bfWidth k
  let M := 3 ^ k
  let s := (2 * (u % 2 ^ L)) % 2 ^ L
  if u.testBit (L - 1) then gf2Add L s (2 ^ M + 1) else s
lemma gf2MulX_lt (k u : ℕ) : gf2MulX k u < 2 ^ bfWidth k := by
  unfold gf2MulX
  dsimp only
  split_ifs
  · exact gf2Add_lt _ _ _
  · exact Nat.mod_lt _ (by positivity)
lemma binFieldOfNat_gf2MulX (k u : ℕ) :
    binFieldOfNat k (gf2MulX k u) =
      binFieldOfNat k u * Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X := by
  set L := bfWidth k
  set M := 3 ^ k
  have hL_pos : 0 < L := bfWidth_pos k
  have hML : M < L := bfHalf_lt_bfWidth k
  have hM_pos : 0 < M := by positivity
  let pU : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if u.testBit i.val then 1 else 0)
  let cTop : ZMod 2 := if u.testBit (L - 1) then 1 else 0
  let pRes : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if (gf2MulX k u).testBit i.val then 1 else 0)
  have hpoly_eq : pRes = pU * Polynomial.X - Polynomial.C cTop * explicitIrredPoly 2 k := by
    ext j
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hpUX_c : (pU * Polynomial.X).coeff j = if j = 0 then 0 else pU.coeff (j - 1) := by
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_mul_X]
    rw [hpUX_c]
    have hpU_c : ∀ n, pU.coeff n = if h : n < L then (if u.testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [dif_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [dif_neg hn]
        unfold pU bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hpRes_c : ∀ n, pRes.coeff n = if n < L then (if (gf2MulX k u).testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [if_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [if_neg hn]
        unfold pRes bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hE_c : ∀ n, (explicitIrredPoly 2 k).coeff n =
        (if n = L then (1 : ZMod 2) else 0) + (if n = M then 1 else 0) + (if n = 0 then 1 else 0) := by
      intro n
      unfold explicitIrredPoly
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, L, bfWidth, M]
    have hs_tb : ∀ n, ((2 * (u % 2 ^ L)) % 2 ^ L).testBit n =
        if n < L then (if n = 0 then false else u.testBit (n - 1)) else false := by
      intro n
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : n < L
      · rw [decide_eq_true hn, Bool.true_and, if_pos hn]
        cases n with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 * (u % 2 ^ L)) / 2 ^ (m + 1) = (u % 2 ^ L) / 2 ^ m := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
          rw [hdiv]
          have hm : m < L := by omega
          have htb : (u % 2 ^ L).testBit m = u.testBit m := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]
          simpa [Nat.testBit_eq_decide_div_mod_eq] using htb
      · rw [decide_eq_false hn, Bool.false_and, if_neg hn]
    have h2M1_tb : ∀ n, (2 ^ M + 1).testBit n = (decide (n = M) || decide (n = 0)) := by
      intro n
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases n with
      | zero =>
        simp only [pow_zero, Nat.div_one, decide_true, Bool.or_true]
        have heven : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM_pos)
        obtain ⟨q, hq⟩ := heven
        rw [hq]; simp
      | succ m =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
        by_cases hlt : m + 1 < M
        · have hne : m + 1 ≠ M := by omega
          rw [decide_eq_false hne]
          have hdvd : 2 ^ (m + 2) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hlt
          obtain ⟨q, hq⟩ := hdvd
          have hdiv : (2 ^ M + 1) / 2 ^ (m + 1) = 2 * q := by
            have h1 : 2 ^ M + 1 = 1 + (2 * q) * 2 ^ (m + 1) := by rw [hq, pow_succ]; ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ (m + 1) := by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]
          rw [hdiv]; simp
        · by_cases heq : m + 1 = M
          · rw [heq]; simp only [decide_true]
            have h1 : 2 ^ M + 1 = 1 + 1 * 2 ^ M := by ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ M := by
              have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]; decide
          · rw [decide_eq_false heq]
            have hgt : M + 1 ≤ m + 1 := by omega
            have hlt2 : 2 ^ M + 1 < 2 ^ (m + 1) := by
              have h2M : 2 ^ M + 1 < 2 ^ (M + 1) := by
                rw [pow_succ']
                have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
                omega
              exact lt_of_lt_of_le h2M (Nat.pow_le_pow_right (by decide) hgt)
            rw [Nat.div_eq_of_lt hlt2]; decide
    rw [hpRes_c, hE_c]
    by_cases hjL : j < L
    · rw [if_pos hjL]
      have hj_ne_L : j ≠ L := by omega
      rw [if_neg hj_ne_L, zero_add]
      unfold gf2MulX
      change (if (if u.testBit (L - 1) then gf2Add L ((2 * (u % 2 ^ L)) % 2 ^ L) (2 ^ M + 1)
          else (2 * (u % 2 ^ L)) % 2 ^ L).testBit j then (1 : ZMod 2) else 0) = _
      cases ht : u.testBit (L - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hs_tb, hjL, cTop, ht, zero_mul, sub_zero]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hpU_c]
          have hm : m < L := by omega
          rw [dif_pos hm]
      · simp only [↓reduceIte, gf2Add_testBit, hjL, hs_tb, h2M1_tb, cTop, ht, one_mul]
        cases j with
        | zero =>
          have h0neM : (0 : ℕ) ≠ M := by omega
          simp [h0neM]
        | succ m =>
          have hm : m < L := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_false, Bool.or_false,
            hpU_c, dif_pos hm]
          by_cases hmM : m + 1 = M
          · simp [hmM]
            cases u.testBit m <;> decide
          · simp [hmM]
    · rw [if_neg hjL]
      by_cases hj_eq : j = L
      · subst hj_eq
        have hj0 : L ≠ 0 := by omega
        have hjM : L ≠ M := by omega
        have hprev : L - 1 < L := by omega
        simp only [hj0, hjM, ↓reduceIte, add_zero, hpU_c, dif_pos hprev, cTop]
        cases u.testBit (L - 1) <;> decide
      · have hjgt : L < j := by omega
        have hj0 : j ≠ 0 := by omega
        have hjM : j ≠ M := by omega
        have hprev_ge : ¬ (j - 1 < L) := by omega
        simp [hpU_c, hprev_ge, hj_eq, hjM, hj0]
  change Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) pRes =
    Ideal.Quotient.mk _ pU * Ideal.Quotient.mk _ Polynomial.X
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-Polynomial.C cTop, ?_⟩
  rw [hpoly_eq]
  ring
def gf2MulStep (k v : ℕ) (i state : ℕ) : ℕ :=
  let L := bfWidth k
  let acc := state % 2 ^ L
  let cur := state / 2 ^ L
  let acc' := if v.testBit i then gf2Add L acc cur else acc
  let cur' := gf2MulX k cur
  acc' + 2 ^ L * cur'
def gf2MulLoop (k u v : ℕ) : ℕ → ℕ
  | 0 => 0 + 2 ^ bfWidth k * (u % 2 ^ bfWidth k)
  | i + 1 => gf2MulStep k v i (gf2MulLoop k u v i)
def gf2Mul (k u v : ℕ) : ℕ :=
  (gf2MulLoop k u v (bfWidth k)) % 2 ^ bfWidth k
lemma gf2Mul_lt (k u v : ℕ) : gf2Mul k u v < 2 ^ bfWidth k :=
  Nat.mod_lt _ (by positivity)
lemma gf2MulLoop_spec (k u v : ℕ) :
    ∀ n ≤ bfWidth k,
      let st := gf2MulLoop k u v n
      let acc := st % 2 ^ bfWidth k
      let cur := st / 2 ^ bfWidth k
      cur < 2 ^ bfWidth k ∧
      binFieldOfNat k cur =
        binFieldOfNat k u * (Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X) ^ n ∧
      binFieldOfNat k acc =
        binFieldOfNat k u *
          Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _))
            (∑ i ∈ Finset.range n, Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i) := by
  intro n hn
  set L := bfWidth k
  set Xbar : BinField k := Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X
  induction n with
  | zero =>
    dsimp only [gf2MulLoop]
    rw [zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity)]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [pow_zero, mul_one, binFieldOfNat_mod]
    · simp [binFieldOfNat_zero]
  | succ n ih =>
    obtain ⟨hcur_lt, hcur_eq, hacc_eq⟩ := ih (Nat.le_of_succ_le hn)
    dsimp only [gf2MulLoop, gf2MulStep]
    set st := gf2MulLoop k u v n
    set acc := st % 2 ^ L
    set cur := st / 2 ^ L
    set acc' := if v.testBit n then gf2Add L acc cur else acc
    set cur' := gf2MulX k cur
    have hacc'_lt : acc' < 2 ^ L := by
      dsimp only [acc']
      split_ifs
      · exact gf2Add_lt _ _ _
      · exact Nat.mod_lt _ (by positivity)
    have hmod : (acc' + 2 ^ L * cur') % 2 ^ L = acc' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc'_lt]
    have hdiv : (acc' + 2 ^ L * cur') / 2 ^ L = cur' := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hacc'_lt, zero_add]
    rw [hmod, hdiv]
    refine ⟨gf2MulX_lt k cur, ?_, ?_⟩
    · rw [binFieldOfNat_gf2MulX, hcur_eq, pow_succ, mul_assoc]
    · rw [Finset.sum_range_succ, map_add, mul_add, ← hacc_eq]
      dsimp only [acc']
      cases ht : v.testBit n
      · simp
      · simp only [↓reduceIte, map_one, one_mul, map_pow]
        rw [binFieldOfNat_gf2Add, hcur_eq]
lemma binFieldOfNat_gf2Mul (k u v : ℕ) :
    binFieldOfNat k (gf2Mul k u v) = binFieldOfNat k u * binFieldOfNat k v := by
  have ⟨_, _, hacc⟩ := gf2MulLoop_spec k u v (bfWidth k) le_rfl
  unfold gf2Mul
  rw [hacc]
  congr 1
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (bitsToPoly k _)
  congr 1
  unfold bitsToPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i)]
def gf2PolyEvalLoop (k d x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let L := bfWidth k
    let acc := gf2PolyEvalLoop k d x r j
    let coeff := (x / 2 ^ ((d - j) * L)) % 2 ^ L
    gf2Add L (gf2Mul k acc r) coeff
def gf2PolyEval (k d x r : ℕ) : ℕ :=
  gf2PolyEvalLoop k d x r (d + 1)
lemma gf2PolyEval_lt (k d x r : ℕ) : gf2PolyEval k d x r < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _
lemma binFieldOfNat_gf2PolyEval (k d x r : ℕ) :
    binFieldOfNat k (gf2PolyEval k d x r) =
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) := by
  set L := bfWidth k
  set c : ℕ → BinField k := fun i => binFieldOfNat k ((x / 2 ^ (i * L)) % 2 ^ L)
  set R : BinField k := binFieldOfNat k r
  have hloop : ∀ j ≤ d + 1,
      binFieldOfNat k (gf2PolyEvalLoop k d x r j) =
        ∑ t ∈ Finset.range j, c (d + 1 - j + t) * R ^ t := by
    intro j hj
    induction j with
    | zero => simp [gf2PolyEvalLoop, binFieldOfNat_zero]
    | succ j ih =>
      dsimp only [gf2PolyEvalLoop]
      rw [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul, ih (Nat.le_of_succ_le hj)]
      rw [Finset.sum_mul, Finset.sum_range_succ']
      have h0 : d + 1 - (j + 1) + 0 = d - j := by omega
      rw [h0, pow_zero, mul_one]
      refine congrArg (· + c (d - j)) (Finset.sum_congr rfl (fun t _ => ?_))
      have ht : d + 1 - j + t = d + 1 - (j + 1) + (t + 1) := by omega
      rw [ht, pow_succ, mul_assoc]
  unfold gf2PolyEval fieldPolyEval
  rw [hloop (d + 1) le_rfl]
  simp only [Nat.sub_self, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => c i * R ^ i) (d + 1)).symm
def gf2IP4 (k x y : ℕ) : ℕ :=
  let L := bfWidth k
  let t0 := gf2Mul k (x % 2 ^ L) (y % 2 ^ L)
  let t1 := gf2Mul k ((x / 2 ^ L) % 2 ^ L) ((y / 2 ^ L) % 2 ^ L)
  let t2 := gf2Mul k ((x / 2 ^ (2 * L)) % 2 ^ L) ((y / 2 ^ (2 * L)) % 2 ^ L)
  let t3 := gf2Mul k ((x / 2 ^ (3 * L)) % 2 ^ L) ((y / 2 ^ (3 * L)) % 2 ^ L)
  gf2Add L (gf2Add L t0 t1) (gf2Add L t2 t3)
lemma gf2IP4_lt (k x y : ℕ) : gf2IP4 k x y < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _
lemma binFieldOfNat_gf2IP4 (k x y : ℕ) :
    binFieldOfNat k (gf2IP4 k x y) =
      ∑ i : Fin 4,
        binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) *
        binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) := by
  unfold gf2IP4
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    zero_mul, one_mul, pow_zero, Nat.div_one]
  simp only [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul]
  ring
def gf2TruncExt (k d m_out r a b y : ℕ) : ℕ :=
  (gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b) % 2 ^ m_out
lemma gf2TruncExt_lt (k d m_out r a b y : ℕ) : gf2TruncExt k d m_out r a b y < 2 ^ m_out :=
  Nat.mod_lt _ (by positivity)
lemma gf2TruncExt_eq_natOfBits (k d m_out : ℕ) (hm : m_out ≤ bfWidth k) (r a b y : ℕ) :
    gf2TruncExt k d m_out r a b y =
      natOfBits (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k m_out hm)
        (binFieldOfNat k r, (binFieldOfNat k a, binFieldOfNat k b))
        (fun i => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))) := by
  unfold gf2TruncExt fieldTruncPolyAffineExt binFieldTrunc
  set z := gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b
  have hz_eq : binFieldOfNat k a *
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) + binFieldOfNat k b = binFieldOfNat k z := by
    rw [← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2Mul, ← binFieldOfNat_gf2Add]
  rw [hz_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, natOfBits_testBit]
  by_cases hj : j < m_out
  · rw [decide_eq_true hj, Bool.true_and, dif_pos hj]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases z.testBit j <;> rfl
  · rw [decide_eq_false hj, Bool.false_and, dif_neg hj]
lemma binField_add_self (k : ℕ) (z : BinField k) : z + z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_add]
  have hp : p + p = 0 := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    generalize p.coeff i = c
    fin_cases c <;> decide
  rw [hp, map_zero]
noncomputable def bfChar (k : ℕ) (z : BinField k) : ℝ :=
  if (bitsToBinFieldEquiv k).symm z ⟨0, bfWidth_pos k⟩ = 0 then 1 else -1
end LeafA
end
end
section
open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16
namespace LeafA
section GenericRuns
variable {X A : Type} [BitstringEncoding A] {e : X → A}
lemma runs_pow3 {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => 3 ^ k x) :=
  (Runs.const 3).pow hk hle (fun x => by
    have h1 : 2 ^ 2 ≤ 2 ^ len (e x) := Nat.pow_le_pow_right (by decide) (hlen2 x)
    omega)
lemma runs_bfWidth {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => bfWidth (k x)) :=
  (Runs.const 2).mul (runs_pow3 hk hle hlen2)
lemma runs_natLog3 {m : X → ℕ} (hm : Runs e m)
    (hle : ∀ x, m x + 1 ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => Nat.log 3 (m x)) := by
  let N : X → ℕ := fun x => m x + 1
  have hN : Runs e N := hm.add (Runs.const 1)
  have hv : ∀ x, Nat.log 3 (m x) ≤ N x := by
    intro x
    have h1 : Nat.log 3 (m x) ≤ m x := Nat.log_le_self 3 (m x)
    dsimp only [N]; omega
  have hpow : Runs (index e N) (fun t => 3 ^ (t.2.val + 1)) := by
    refine runs_pow3 (ix.add (Runs.const 1)) ?_ ?_
    · intro t
      have h1 : t.2.val < m t.1 + 1 := t.2.isLt
      have h2 := hle t.1
      have h3 := indlen e N t
      omega
    · intro t
      exact (hlen2 t.1).trans (indlen e N t)
  have hg : Runs (index e N) (fun t => decide (m t.1 < 3 ^ (t.2.val + 1))) :=
    (hm.weaken N).lt hpow
  refine Runs.find (g := fun x i => m x < 3 ^ (i + 1)) hN hle hv hg ?_
  intro x i _ hi
  constructor
  · intro hlt
    by_contra hne
    have hlt' : i + 1 ≤ Nat.log 3 (m x) := by omega
    have hm_pos : m x ≠ 0 := by
      intro hz; rw [hz, Nat.log_zero_right] at hlt'; omega
    have h1 : 3 ^ (i + 1) ≤ 3 ^ Nat.log 3 (m x) := Nat.pow_le_pow_right (by decide) hlt'
    have h2 : 3 ^ Nat.log 3 (m x) ≤ m x := Nat.pow_log_le_self 3 hm_pos
    omega
  · intro heq
    rw [← heq]
    by_cases hm0 : m x = 0
    · rw [hm0, Nat.log_zero_right]; decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m x)
lemma runs_gf2Add {L u v : X → ℕ}
    (hL : Runs e L) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, L x ≤ len (e x)) (hlen1 : ∀ x, 0 < len (e x)) :
    Runs e (fun x => gf2Add (L x) (u x) (v x)) := by
  unfold gf2Add
  have hbitU : Runs (index e L) (fun t => (u t.1).testBit t.2.val) := (hu.weaken L).bit ix
  have hbitV : Runs (index e L) (fun t => (v t.1).testBit t.2.val) := (hv.weaken L).bit ix
  have hneq : Runs (index e L) (fun t => decide ((u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val)) :=
    (hbitU.bin (fun a b => xor a b) hbitV).eqv (fun t => by
      cases (u t.1).testBit t.2.val <;> cases (v t.1).testBit t.2.val <;> decide)
  have hpow2 : Runs (index e L) (fun t => 2 ^ t.2.val) :=
    Runs.two ix
      (fun t => le_trans (le_of_lt t.2.isLt) ((hL_le t.1).trans (indlen e L t)))
      (fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e L t))
  have hterm : Runs (index e L) (fun t => if (u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val then 2 ^ t.2.val else 0) :=
    (hneq.branch hpow2 (Runs.const 0)).eqv (fun t => by simp only [decide_eq_true_eq])
  refine Runs.sum hL hL_le hterm ?_
  intro x i hi
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (le_trans (le_of_lt hi) (hL_le x))
  · exact Nat.zero_le _
lemma runs_gf2MulX {k u : X → ℕ}
    (hk : Runs e k) (hu : Runs e u)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2MulX (k x) (u x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hM_le : ∀ x, 3 ^ k x ≤ len (e x) := fun x =>
    le_trans (le_of_lt (bfHalf_lt_bfWidth (k x))) (hL_le x)
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have hM : Runs e (fun x => 3 ^ k x) := runs_pow3 hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  have h2M : Runs e (fun x => 2 ^ (3 ^ k x)) := Runs.two hM hM_le hlen1
  have hs : Runs e (fun x => (2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) :=
    ((Runs.const 2).mul (hu.mod h2L)).mod h2L
  have hcond : Runs e (fun x => (u x).testBit (bfWidth (k x) - 1)) :=
    hu.bit (hL.sub (Runs.const 1))
  have hadd : Runs e (fun x => gf2Add (bfWidth (k x)) ((2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) (2 ^ (3 ^ k x) + 1)) :=
    runs_gf2Add hL hs (h2M.add (Runs.const 1)) hL_le hlen1
  exact (hcond.branch hadd hs).eqv (fun x => by rfl)
lemma runs_gf2Mul {k u v : X → ℕ}
    (hk : Runs e k) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2Mul (k x) (u x) (v x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  let Lfn : X → ℕ := fun x => bfWidth (k x)
  let f : X → ℕ → ℕ := fun x i => gf2MulLoop (k x) (u x) (v x) i
  have hloop : Runs e (fun x => f x (Lfn x)) := by
    refine Runs.loop (f := f) hL hL_le ?_ ?_ ?_
    · exact ((Runs.const 0).add (h2L.mul (hu.mod h2L))).eqv (fun x => by rfl)
    · have hkU : Runs (extend e Lfn f) (fun t => k t.1) := hk.up Lfn f
      have hvU : Runs (extend e Lfn f) (fun t => v t.1) := hv.up Lfn f
      have hLU : Runs (extend e Lfn f) (fun t => bfWidth (k t.1)) := hL.up Lfn f
      have h2LU : Runs (extend e Lfn f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up Lfn f
      have hL_leU : ∀ t : Domain Lfn, bfWidth (k t.1) ≤ len (extend e Lfn f t) :=
        fun t => (hL_le t.1).trans (extlen e Lfn f t)
      have hlen1U : ∀ t : Domain Lfn, 0 < len (extend e Lfn f t) :=
        fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e Lfn f t)
      have hlen2U : ∀ t : Domain Lfn, 2 ≤ len (extend e Lfn f t) :=
        fun t => (hlen2 t.1).trans (extlen e Lfn f t)
      have hst : Runs (extend e Lfn f) (fun t => f t.1 t.2.val) := acc
      have hacc : Runs (extend e Lfn f) (fun t => f t.1 t.2.val % 2 ^ bfWidth (k t.1)) := hst.mod h2LU
      have hcur : Runs (extend e Lfn f) (fun t => f t.1 t.2.val / 2 ^ bfWidth (k t.1)) := hst.div h2LU
      have hbit : Runs (extend e Lfn f) (fun t => (v t.1).testBit t.2.val) := hvU.bit axis
      have hacc' : Runs (extend e Lfn f) (fun t =>
          if (v t.1).testBit t.2.val then gf2Add (bfWidth (k t.1)) (f t.1 t.2.val % 2 ^ bfWidth (k t.1))
            (f t.1 t.2.val / 2 ^ bfWidth (k t.1))
          else f t.1 t.2.val % 2 ^ bfWidth (k t.1)) :=
        hbit.branch (runs_gf2Add hLU hacc hcur hL_leU hlen1U) hacc
      have hcur' : Runs (extend e Lfn f) (fun t => gf2MulX (k t.1) (f t.1 t.2.val / 2 ^ bfWidth (k t.1))) :=
        runs_gf2MulX hkU hcur hL_leU hlen2U
      exact (hacc'.add (h2LU.mul hcur')).eqv (fun t => by rfl)
    · intro x i hi
      dsimp only [f, gf2MulLoop, gf2MulStep]
      set L := bfWidth (k x)
      set st := gf2MulLoop (k x) (u x) (v x) i
      set acc' := if (v x).testBit i then gf2Add L (st % 2 ^ L) (st / 2 ^ L) else st % 2 ^ L
      set cur' := gf2MulX (k x) (st / 2 ^ L)
      have hacc'_lt : acc' < 2 ^ L := by
        dsimp only [acc']
        split_ifs
        · exact gf2Add_lt _ _ _
        · exact Nat.mod_lt _ (by positivity)
      have hcur'_lt : cur' < 2 ^ L := gf2MulX_lt (k x) _
      have h1 : acc' + 2 ^ L * cur' < 2 ^ (2 * L) := by
        have hmul : 2 ^ L * (cur' + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_left _ hcur'_lt
        rw [mul_add, mul_one, ← pow_add, ← two_mul] at hmul
        omega
      have h2 : 2 ^ (2 * L) ≤ 2 ^ (2 * len (e x)) :=
        Nat.pow_le_pow_right (by decide) (by have := hL_le x; omega)
      exact lt_of_lt_of_le h1 (h2.trans_lt (bound_two (len (e x))) |>.le)
  exact (hloop.mod h2L).eqv (fun x => by rfl)
lemma runs_gf2PolyEval {k d x r : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hx : Runs e x) (hr : Runs e r)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2PolyEval (k s) (d s) (x s) (r s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  let N : X → ℕ := fun s => d s + 1
  let f : X → ℕ → ℕ := fun s j => gf2PolyEvalLoop (k s) (d s) (x s) (r s) j
  have hN : Runs e N := hd.add (Runs.const 1)
  refine (Runs.loop (f := f) hN hd_le ?_ ?_ ?_).eqv (fun s => by rfl)
  · exact (Runs.const 0).eqv (fun s => by rfl)
  · have hkU : Runs (extend e N f) (fun t => k t.1) := hk.up N f
    have hdU : Runs (extend e N f) (fun t => d t.1) := hd.up N f
    have hxU : Runs (extend e N f) (fun t => x t.1) := hx.up N f
    have hrU : Runs (extend e N f) (fun t => r t.1) := hr.up N f
    have hLU : Runs (extend e N f) (fun t => bfWidth (k t.1)) := hL.up N f
    have h2LU : Runs (extend e N f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up N f
    have hL_leU : ∀ t : Domain N, bfWidth (k t.1) ≤ len (extend e N f t) :=
      fun t => (hL_le t.1).trans (extlen e N f t)
    have hlen1U : ∀ t : Domain N, 0 < len (extend e N f t) :=
      fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e N f t)
    have hlen2U : ∀ t : Domain N, 2 ≤ len (extend e N f t) :=
      fun t => (hlen2 t.1).trans (extlen e N f t)
    have hexp : Runs (extend e N f) (fun t => (d t.1 - t.2.val) * bfWidth (k t.1)) :=
      (hdU.sub axis).mul hLU
    have hexp_le : ∀ t : Domain N, (d t.1 - t.2.val) * bfWidth (k t.1) ≤ len (extend e N f t) := by
      intro t
      have h1 : (d t.1 - t.2.val) * bfWidth (k t.1) ≤ d t.1 * bfWidth (k t.1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact (h1.trans (hdL_le t.1)).trans (extlen e N f t)
    have h2exp : Runs (extend e N f) (fun t => 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) :=
      Runs.two hexp hexp_le hlen1U
    have hcoeff : Runs (extend e N f) (fun t => (x t.1 / 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hxU.div h2exp).mod h2LU
    have hmul : Runs (extend e N f) (fun t => gf2Mul (k t.1) (f t.1 t.2.val) (r t.1)) :=
      runs_gf2Mul hkU acc hrU hL_leU hlen2U
    exact (runs_gf2Add hLU hmul hcoeff hL_leU hlen1U).eqv (fun t => by rfl)
  · intro s j _
    have h1 : f s (j + 1) < 2 ^ bfWidth (k s) := gf2Add_lt _ _ _
    have h2 : 2 ^ bfWidth (k s) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hL_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))
lemma runs_gf2IP4 {k x y : X → ℕ}
    (hk : Runs e k) (hx : Runs e x) (hy : Runs e y)
    (h3L_le : ∀ s, 3 * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2IP4 (k s) (x s) (y s)) := by
  have hL_le : ∀ s, bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have h2L_le : ∀ s, 2 * bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  have h2_2L : Runs e (fun s => 2 ^ (2 * bfWidth (k s))) := Runs.two ((Runs.const 2).mul hL) h2L_le hlen1
  have h2_3L : Runs e (fun s => 2 ^ (3 * bfWidth (k s))) := Runs.two ((Runs.const 3).mul hL) h3L_le hlen1
  have ht0 := runs_gf2Mul hk (hx.mod h2L) (hy.mod h2L) hL_le hlen2
  have ht1 := runs_gf2Mul hk ((hx.div h2L).mod h2L) ((hy.div h2L).mod h2L) hL_le hlen2
  have ht2 := runs_gf2Mul hk ((hx.div h2_2L).mod h2L) ((hy.div h2_2L).mod h2L) hL_le hlen2
  have ht3 := runs_gf2Mul hk ((hx.div h2_3L).mod h2L) ((hy.div h2_3L).mod h2L) hL_le hlen2
  have ha01 := runs_gf2Add hL ht0 ht1 hL_le hlen1
  have ha23 := runs_gf2Add hL ht2 ht3 hL_le hlen1
  exact (runs_gf2Add hL ha01 ha23 hL_le hlen1).eqv (fun s => by rfl)
lemma runs_gf2TruncExt {k d m r a b y : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hm : Runs e m)
    (hr : Runs e r) (ha : Runs e a) (hb : Runs e b) (hy : Runs e y)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hm_le : ∀ s, m s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2TruncExt (k s) (d s) (m s) (r s) (a s) (b s) (y s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have hpe := runs_gf2PolyEval hk hd hy hr hd_le hL_le hdL_le hlen2
  have hmul := runs_gf2Mul hk ha hpe hL_le hlen2
  have hadd := runs_gf2Add hL hmul hb hL_le hlen1
  have h2m : Runs e (fun s => 2 ^ m s) := Runs.two hm hm_le hlen1
  exact (hadd.mod h2m).eqv (fun s => by rfl)
end GenericRuns
end LeafA
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
def natToBits (D : ℕ) (n : Fin (2 ^ D)) : Fin D → ZMod 2 :=
  fun i => if (n.val / 2 ^ i.val) % 2 = 1 then 1 else 0
def bitsToNat (D : ℕ) (v : Fin D → ZMod 2) : ℕ :=
  ∑ i : Fin D, (v i).val * 2 ^ i.val
lemma bitsToNat_lt (D : ℕ) (v : Fin D → ZMod 2) : bitsToNat D v < 2 ^ D := by
  unfold bitsToNat
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlt : ∑ i : Fin D, (v i.castSucc).val * 2 ^ i.val < 2 ^ D := ih (fun i => v i.castSucc)
    have hlast : (v (Fin.last D)).val ≤ 1 := by
      have := (v (Fin.last D)).val_lt; omega
    have hmul : (v (Fin.last D)).val * 2 ^ D ≤ 2 ^ D := by
      calc (v (Fin.last D)).val * 2 ^ D ≤ 1 * 2 ^ D := Nat.mul_le_mul_right _ hlast
        _ = 2 ^ D := one_mul _
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
lemma natToBits_injective (D : ℕ) : Function.Injective (natToBits D) := by
  intro a b hab
  apply Fin.ext
  have hbit : ∀ i : ℕ, i < D → a.val.testBit i = b.val.testBit i := by
    intro i hi
    have h := congrFun hab ⟨i, hi⟩
    unfold natToBits at h
    dsimp only at h
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases ha : (a.val / 2 ^ i) % 2 = 1 <;> by_cases hb : (b.val / 2 ^ i) % 2 = 1
    · simp [ha, hb]
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp [ha, hb]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < D
  · exact hbit i hi
  · push Not at hi
    have ha0 : a.val < 2 ^ i := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) hi)
    have hb0 : b.val < 2 ^ i := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hi)
    rw [Nat.testBit_eq_false_of_lt ha0, Nat.testBit_eq_false_of_lt hb0]
noncomputable def natToBitsEquiv (D : ℕ) : Fin (2 ^ D) ≃ (Fin D → ZMod 2) :=
  Equiv.ofBijective (natToBits D)
    ((Fintype.bijective_iff_injective_and_card (natToBits D)).mpr
      ⟨natToBits_injective D, by simp⟩)
noncomputable def natToBinFieldEquiv (k : ℕ) : Fin (2 ^ (2 * 3 ^ k)) ≃ BinField k :=
  (natToBitsEquiv (2 * 3 ^ k)).trans (bitsToBinFieldEquiv k)
lemma baseQDigits_injective (q d : ℕ) (hq : 0 < q) :
    Function.Injective (fun n : Fin (q ^ (d + 1)) => fun j : Fin (d + 1) =>
      (⟨(n.val / q ^ j.val) % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  intro a b hab
  apply Fin.ext
  have hdigits : ∀ (k : ℕ) (x y : ℕ), x < q ^ k → y < q ^ k →
      (∀ j : ℕ, j < k → (x / q ^ j) % q = (y / q ^ j) % q) → x = y := by
    intro k
    induction k with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ k ih =>
      intro x y hx hy h
      have h0 := h 0 (Nat.zero_lt_succ k)
      simp only [pow_zero, Nat.div_one] at h0
      have hx' : x / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hx
      have hy' : y / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hy
      have hrec : x / q = y / q := ih (x / q) (y / q) hx' hy' (fun j hj => by
        have h1 := h (j + 1) (Nat.succ_lt_succ hj)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
        exact h1)
      have hdx := Nat.div_add_mod x q
      have hdy := Nat.div_add_mod y q
      rw [hrec, h0] at hdx
      omega
  exact hdigits (d + 1) a.val b.val a.isLt b.isLt (fun j hj => by
    have := congrArg Fin.val (congrFun hab ⟨j, hj⟩)
    exact this)
end Erdos78CZ16
end
section
namespace Erdos78CZ16
section ConditionalMinEntropy
variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
noncomputable def marginalProb (μ : FinDist α) (g : α → γ) (w : γ) : ℝ :=
  ∑ x : α with g x = w, μ.prob x
omit [Fintype γ] in
lemma marginalProb_nonneg (μ : FinDist α) (g : α → γ) (w : γ) :
    0 ≤ marginalProb μ g w :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)
lemma sum_marginalProb (μ : FinDist α) (g : α → γ) :
    ∑ w : γ, marginalProb μ g w = 1 := by
  unfold marginalProb
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (f := μ.prob), μ.sum_eq_one]
noncomputable def condDist (μ : FinDist α) (g : α → γ) (w : γ)
    (hw : 0 < marginalProb μ g w) : FinDist α where
  prob x := if g x = w then μ.prob x / marginalProb μ g w else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hw.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hw.ne'
end ConditionalMinEntropy
lemma tvd_map_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ ν : FinDist α) (f : α → β) :
    FinDist.tvd (μ.map f) (ν.map f) ≤ FinDist.tvd μ ν := by
  unfold FinDist.tvd FinDist.map
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |(∑ a ∈ Finset.univ.filter (fun a => f a = b), μ.prob a) -
        (∑ a ∈ Finset.univ.filter (fun a => f a = b), ν.prob a)|
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b), (μ.prob a - ν.prob a)| := by
        refine Finset.sum_congr rfl (fun b _ => by rw [Finset.sum_sub_distrib])
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |μ.prob a - ν.prob a| :=
        Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ a : α, |μ.prob a - ν.prob a| := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext a; simp
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
end Erdos78CZ16
end
section
namespace Erdos78CZ16
lemma tvd_le_one {τ : Type*} [Fintype τ] (μ ν : FinDist τ) :
    FinDist.tvd μ ν ≤ 1 := by
  unfold FinDist.tvd
  have hpt : ∀ x : τ, |μ.prob x - ν.prob x| ≤ μ.prob x + ν.prob x := by
    intro x
    have h1 := μ.nonneg x
    have h2 := ν.nonneg x
    rw [abs_le]
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) * ∑ x : τ, |μ.prob x - ν.prob x|
      ≤ (1 / 2 : ℝ) * ∑ x : τ, (μ.prob x + ν.prob x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt x)) (by norm_num)
    _ = (1 / 2 : ℝ) * (∑ x : τ, μ.prob x + ∑ x : τ, ν.prob x) := by
        rw [Finset.sum_add_distrib]
    _ = 1 := by rw [μ.sum_eq_one, ν.sum_eq_one]; norm_num
lemma map_univUniform_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq β]
    (e : α ≃ β) :
    (FinDist.univUniform (α := α)).map e = FinDist.univUniform := by
  have hprob : ((FinDist.univUniform (α := α)).map e).prob =
      (FinDist.univUniform (α := β)).prob := by
    funext b
    unfold FinDist.map FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single (e.symm b)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Fintype.card_congr e]
    · intro a _ ha
      have hne : e a ≠ b := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {x y : FinDist β}, x.prob = y.prob → x = y := by
    intro x y h; cases x; cases y; congr
  exact hfin hprob
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
def finPow2Cast {a b : ℕ} (h : a = b) : Fin (2 ^ a) ≃ Fin (2 ^ b) :=
  finCongr (congrArg (2 ^ ·) h)
def finPow2ProdEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    (⟨x.val / 2 ^ b, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact x.isLt⟩,
     ⟨x.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
  invFun p :=
    ⟨p.1.val * 2 ^ b + p.2.val, by
      have h1 : p.1.val + 1 ≤ 2 ^ a := p.1.isLt
      calc p.1.val * 2 ^ b + p.2.val
          < p.1.val * 2 ^ b + 2 ^ b := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * 2 ^ b := by ring
        _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (a + b) := (pow_add 2 a b).symm⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    rw [mul_comm]; exact Nat.div_add_mod x.val (2 ^ b)
  right_inv p := by
    rcases p with ⟨hi, lo⟩
    ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lo.isLt, add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
noncomputable def finPow2VecEquiv (m b : ℕ) : Fin (2 ^ (m * b)) ≃ (Fin m → Fin (2 ^ b)) := by
  have hq : 0 < 2 ^ b := by positivity
  let f : Fin (2 ^ (m * b)) → (Fin m → Fin (2 ^ b)) := fun x j =>
    ⟨(x.val / (2 ^ b) ^ j.val) % 2 ^ b, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective f := by
    cases m with
    | zero =>
      intro x y _
      apply Fin.ext
      have hx := x.isLt; have hy := y.isLt
      simp only [zero_mul, pow_zero] at hx hy; omega
    | succ m' =>
      intro x y hxy
      have hpow : 2 ^ ((m' + 1) * b) = (2 ^ b) ^ (m' + 1) := by
        rw [← pow_mul, mul_comm]
      let e := finCongr hpow
      have heq : e x = e y := baseQDigits_injective (2 ^ b) m' hq (by
        funext j
        have hj := congrFun hxy j
        simpa [e, f] using hj)
      exact e.injective heq
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]⟩)
lemma finPow2VecEquiv_apply (m b : ℕ) (x : Fin (2 ^ (m * b))) (j : Fin m) :
    (finPow2VecEquiv m b x j).val = (x.val / 2 ^ (j.val * b)) % 2 ^ b := by
  unfold finPow2VecEquiv
  cases m with
  | zero => exact j.elim0
  | succ m' =>
    simp only [Equiv.ofBijective_apply]
    rw [← pow_mul, mul_comm b j.val]
def zmod2BoolEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> decide
noncomputable def finPow2BoolEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  (natToBitsEquiv m).trans (Equiv.arrowCongr (Equiv.refl (Fin m)) zmod2BoolEquiv)
lemma finPow2BoolEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) (j : Fin m) :
    finPow2BoolEquiv m x j = decide ((x.val / 2 ^ j.val) % 2 = 1) := by
  simp only [finPow2BoolEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, natToBitsEquiv, Equiv.ofBijective_apply, zmod2BoolEquiv, Equiv.coe_fn_mk]
  unfold natToBits
  by_cases h : (x.val / 2 ^ j.val) % 2 = 1 <;> simp [h]
noncomputable def finPow2BinFieldVecEquiv (k d : ℕ) :
    Fin (2 ^ (d * (2 * 3 ^ k))) ≃ (Fin d → BinField k) :=
  (finPow2VecEquiv d (2 * 3 ^ k)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin d)) (natToBinFieldEquiv k))
def sixBlocksToBitsEquiv (k : ℕ) :
    (Fin 6 → Fin (3 ^ k) → ZMod 2) ≃ (Fin (2 * 3 ^ (k + 1)) → ZMod 2) where
  toFun blk idx :=
    blk ⟨idx.val / 3 ^ k, by
        have hpos : 0 < 3 ^ k := by positivity
        rw [Nat.div_lt_iff_lt_mul hpos]
        have h6 : 2 * 3 ^ (k + 1) = 6 * 3 ^ k := by rw [pow_succ]; ring
        omega⟩
      ⟨idx.val % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
  invFun v b r :=
    v ⟨b.val * 3 ^ k + r.val, by
      have h6 : 2 * 3 ^ (k + 1) = 6 * 3 ^ k := by rw [pow_succ]; ring
      have hb : b.val + 1 ≤ 6 := b.isLt
      calc b.val * 3 ^ k + r.val
          < b.val * 3 ^ k + 3 ^ k := Nat.add_lt_add_left r.isLt _
        _ = (b.val + 1) * 3 ^ k := by ring
        _ ≤ 6 * 3 ^ k := Nat.mul_le_mul_right _ hb
        _ = 2 * 3 ^ (k + 1) := h6.symm⟩
  left_inv blk := by
    funext b r; dsimp only
    congr 1
    · apply Fin.ext; dsimp only
      rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt r.isLt, add_zero]
    · apply Fin.ext; dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  right_inv v := by
    funext idx; dsimp only
    congr 1; apply Fin.ext; dsimp only
    rw [mul_comm]; exact Nat.div_add_mod idx.val (3 ^ k)
noncomputable def explicitSeedStepEquiv (k : ℕ) :
    (Fin 18 → Fin (3 ^ k) → ZMod 2) ≃
      (BinField (k + 1) × (BinField (k + 1) × BinField (k + 1))) where
  toFun v :=
    let e := (sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))
    (e (fun b => v ⟨b.val, by omega⟩),
     (e (fun b => v ⟨6 + b.val, by omega⟩),
      e (fun b => v ⟨12 + b.val, by omega⟩)))
  invFun s i :=
    let e := (sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))
    if h1 : i.val < 6 then e.symm s.1 ⟨i.val, h1⟩
    else if h2 : i.val < 12 then e.symm s.2.1 ⟨i.val - 6, by omega⟩
    else e.symm s.2.2 ⟨i.val - 12, by omega⟩
  left_inv v := by
    funext i; dsimp only
    split_ifs with h1 h2
    · rw [Equiv.symm_apply_apply]
    · rw [Equiv.symm_apply_apply]; exact congrArg v (Fin.ext (by dsimp only; omega))
    · rw [Equiv.symm_apply_apply]; exact congrArg v (Fin.ext (by dsimp only; omega))
  right_inv s := by
    rcases s with ⟨s0, s1, s2⟩
    dsimp only
    have h0 : (fun b : Fin 6 =>
        if h1 : b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨b.val, h1⟩
        else if h2 : b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 := by
      funext b; simp [b.isLt]
    have h1 : (fun b : Fin 6 =>
        if h1 : 6 + b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨6 + b.val, h1⟩
        else if h2 : 6 + b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨6 + b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨6 + b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 := by
      funext b
      have ha : ¬ (6 + b.val < 6) := by omega
      have hb : 6 + b.val < 12 := by omega
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg _ (Fin.ext (by dsimp only; omega))
    have h2 : (fun b : Fin 6 =>
        if h1 : 12 + b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨12 + b.val, h1⟩
        else if h2 : 12 + b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨12 + b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨12 + b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 := by
      funext b
      have ha : ¬ (12 + b.val < 6) := by omega
      have hb : ¬ (12 + b.val < 12) := by omega
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg _ (Fin.ext (by dsimp only; omega))
    rw [h0, h1, h2]
    simp
noncomputable def explicitBinFieldSeedEquiv (k : ℕ) :
    Fin (2 ^ (6 * 3 ^ k)) ≃ (BinField k × (BinField k × BinField k)) :=
  (finPow2Cast (show 6 * 3 ^ k = 2 * 3 ^ k + (2 * 3 ^ k + 2 * 3 ^ k) by ring)).trans
    ((finPow2ProdEquiv (2 * 3 ^ k) (2 * 3 ^ k + 2 * 3 ^ k)).trans
      (Equiv.prodCongr (natToBinFieldEquiv k)
        ((finPow2ProdEquiv (2 * 3 ^ k) (2 * 3 ^ k)).trans
          (Equiv.prodCongr (natToBinFieldEquiv k) (natToBinFieldEquiv k)))))
end Erdos78CZ16
end
section
open scoped BigOperators
open Polynomial
namespace Erdos78CZ16
lemma three_dvd_sq_add_add_one (a : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) :
    3 ∣ (a ^ 2 + a + 1) ∧ ¬ (9 ∣ (a ^ 2 + a + 1)) := by
  obtain ⟨m, hm⟩ := h3
  have ha_eq : a = 3 * m + 1 := by omega
  subst ha_eq
  constructor
  · exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩
  · intro ⟨t, ht⟩
    have : 3 * (3 * m ^ 2 + 3 * m + 1) = 3 * (3 * t) := by linarith
    have : 3 * m ^ 2 + 3 * m + 1 = 3 * t := by omega
    omega
lemma not_three_dvd_geom_sum (a u : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) (hu : ¬ (3 ∣ u)) :
    ¬ (3 ∣ ∑ i ∈ Finset.range u, a ^ i) := by
  have hmod : (∑ i ∈ Finset.range u, a ^ i) % 3 = u % 3 := by
    have h1 : ∀ i, a ^ i % 3 = 1 := by
      intro i
      have ha1 : a % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
      rw [Nat.pow_mod, ha1, one_pow]; norm_num
    have hmod_all : ∀ m : ℕ, (∑ i ∈ Finset.range m, a ^ i) % 3 = m % 3 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, h1 n]; omega
    exact hmod_all u
  intro hdvd
  have h0 : (∑ i ∈ Finset.range u, a ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at h0
  exact hu (Nat.dvd_of_mod_eq_zero h0)
theorem lte_three_dvd_exp (q d e s : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (h3 : 3 ∣ q - 1) (hs : ¬ (3 ^ (s + 1) ∣ q - 1))
    (he : 3 ^ e ∣ q ^ d - 1) :
    3 ^ (e - s) ∣ d := by
  induction d using Nat.strong_induction_on generalizing e with
  | ind d ih =>
    by_cases hle : e ≤ s
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd d
    · have hgt : s < e := Nat.lt_of_not_ge hle
      by_cases h3d : 3 ∣ d
      · obtain ⟨d', rfl⟩ := h3d
        have hd'_pos : 1 ≤ d' := by omega
        have hlt : d' < 3 * d' := by omega
        have hqd1 : 1 ≤ q ^ d' := Nat.one_le_pow _ _ hq
        have h3_qd : 3 ∣ q ^ d' - 1 := by
          have hqmod : q % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
          have hpow : q ^ d' % 3 = 1 := by rw [Nat.pow_mod, hqmod, one_pow]; norm_num
          omega
        have hfac : q ^ (3 * d') - 1 = (q ^ d' - 1) * ((q ^ d') ^ 2 + q ^ d' + 1) := by
          have h1 : q ^ (3 * d') = (q ^ d') ^ 3 := by rw [mul_comm, pow_mul]
          rw [h1]
          zify [hqd1, Nat.one_le_pow 3 (q ^ d') hqd1]
          ring
        obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (q ^ d') hqd1 h3_qd
        obtain ⟨c, hc⟩ := h3_tri
        have h3_not_c : ¬ (3 ∣ c) := by
          intro ⟨t, ht⟩; exact h9_tri ⟨t, by rw [hc, ht]; ring⟩
        rw [hfac, hc] at he
        have he1 : 3 ^ (e - 1) ∣ (q ^ d' - 1) * c := by
          have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => rw [pow_succ', Nat.add_sub_cancel]
          rw [hpow] at he
          have he' : 3 * 3 ^ (e - 1) ∣ 3 * ((q ^ d' - 1) * c) := by
            convert he using 1; ring
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp he'
        have hcop : Nat.Coprime (3 ^ (e - 1)) c :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
        have hdvd' : 3 ^ (e - 1) ∣ q ^ d' - 1 := hcop.dvd_of_dvd_mul_right he1
        have hih := ih d' hlt (e - 1) hd'_pos hdvd'
        have hsub : e - s = (e - 1 - s) + 1 := by omega
        rw [hsub, pow_succ']
        exact Nat.mul_dvd_mul_left 3 hih
      · -- `3 ∤ d`: `q^d - 1 = (q - 1) * ∑_{i < d} q^i`, and `3 ∤ ∑_{i < d} q^i`!
        have hgeom : q ^ d - 1 = (q - 1) * ∑ i ∈ Finset.range d, q ^ i := by
          have h1 := geom_sum_mul_neg (R := ℤ) (q : ℤ) d
          have h2 : (q : ℤ) ^ d - 1 = ((q : ℤ) - 1) * ∑ i ∈ Finset.range d, (q : ℤ) ^ i := by
            linarith
          have h3' : ((q ^ d - 1 : ℕ) : ℤ) = (((q - 1) * ∑ i ∈ Finset.range d, q ^ i : ℕ) : ℤ) := by
            push_cast [hq, Nat.one_le_pow d q hq]; exact h2
          exact_mod_cast h3'
        rw [hgeom] at he
        have hnot3 := not_three_dvd_geom_sum q d hq h3 h3d
        have hcop : Nat.Coprime (3 ^ e) (∑ i ∈ Finset.range d, q ^ i) :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3)
        have hdvd_q : 3 ^ e ∣ q - 1 := hcop.dvd_of_dvd_mul_right he
        have hpow_le : 3 ^ (s + 1) ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
        exact absurd (hpow_le.trans hdvd_q) hs
lemma three_val_four_pow_three_pow (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hdvd, hndvd⟩ := ih
    have h4ge : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by norm_num)
    have h3_4 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans hdvd
    have hfac : 4 ^ (3 ^ (k + 1)) - 1 =
        (4 ^ (3 ^ k) - 1) * ((4 ^ (3 ^ k)) ^ 2 + 4 ^ (3 ^ k) + 1) := by
      have h1 : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
        rw [pow_succ, pow_mul]
      rw [h1]
      zify [h4ge, Nat.one_le_pow 3 (4 ^ (3 ^ k)) h4ge]
      ring
    obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (4 ^ (3 ^ k)) h4ge h3_4
    obtain ⟨c, hc⟩ := h3_tri
    have h3_not_c : ¬ (3 ∣ c) := fun ⟨t, ht⟩ => h9_tri ⟨t, by rw [hc, ht]; ring⟩
    rw [hfac, hc]
    constructor
    · rw [pow_succ]
      exact (Nat.mul_dvd_mul hdvd (dvd_mul_right 3 c))
    · intro hbad
      have hpow : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      rw [hpow] at hbad
      have hbad' : 3 * 3 ^ (k + 2) ∣ 3 * ((4 ^ (3 ^ k) - 1) * c) := by
        convert hbad using 1; ring
      have h1 : 3 ^ (k + 2) ∣ (4 ^ (3 ^ k) - 1) * c :=
        (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hbad'
      have hcop : Nat.Coprime (3 ^ (k + 2)) c :=
        Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
      exact hndvd (hcop.dvd_of_dvd_mul_right h1)
noncomputable def binFieldGen (k : ℕ) : BinField k :=
  Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) Polynomial.X
lemma binFieldGen_pow_three_pow_ne_one (k : ℕ) :
    (binFieldGen k) ^ (3 ^ k) ≠ 1 := by
  intro heq
  have hmk : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ k) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    exact sub_eq_zero.mpr heq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
  obtain ⟨q, hq⟩ := hmk
  have hne : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have h0' : (Polynomial.X ^ (3 ^ k) : Polynomial (ZMod 2)).coeff (3 ^ k) =
        (1 : Polynomial (ZMod 2)).coeff (3 ^ k) := congrArg (fun P => P.coeff (3 ^ k)) (sub_eq_zero.mp h0)
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_one] at h0'
    simp at h0'
  have hdeg_le : (explicitIrredPoly 2 k).natDegree ≤ (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree :=
    Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hne
  have hdeg_P : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree 2 k
  have hdeg_rhs : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree ≤ 3 ^ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le (3 ^ k)) (by simp))
  have hpos : 0 < 3 ^ k := by positivity
  omega
lemma binFieldGen_pow_three_pow_succ (k : ℕ) :
    (binFieldGen k) ^ (3 ^ (k + 1)) = 1 := by
  apply sub_eq_zero.mp
  have hmk : (binFieldGen k) ^ (3 ^ (k + 1)) - 1 =
      Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ (k + 1)) - 1) := by
    rw [map_sub, map_pow, map_one]; rfl
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨Polynomial.X ^ (3 ^ k) - 1, ?_⟩
  unfold explicitIrredPoly
  have h3 : (3 ^ (k + 1) : ℕ) = 3 * 3 ^ k := by rw [pow_succ']
  have h2 : (2 * 3 ^ k : ℕ) = 3 ^ k + 3 ^ k := by ring
  rw [h3, show (3 * 3 ^ k : ℕ) = 2 * 3 ^ k + 3 ^ k by omega, pow_add, h2, pow_add]
  ring
noncomputable def binFieldBinomial (k r : ℕ) : Polynomial (BinField k) :=
  Polynomial.X ^ (3 ^ r) - Polynomial.C (binFieldGen k)
lemma binFieldBinomial_monic (k r : ℕ) : (binFieldBinomial k r).Monic :=
  Polynomial.monic_X_pow_sub_C (binFieldGen k) (by positivity)
lemma binFieldBinomial_natDegree (k r : ℕ) : (binFieldBinomial k r).natDegree = 3 ^ r :=
  Polynomial.natDegree_X_pow_sub_C _
theorem binFieldBinomial_irreducible (k r : ℕ) : Irreducible (binFieldBinomial k r) := by
  classical
  set F := BinField k
  set P := binFieldBinomial k r
  have hP_monic : P.Monic := binFieldBinomial_monic k r
  have hP_deg : P.natDegree = 3 ^ r := binFieldBinomial_natDegree k r
  have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 3 ^ r := by positivity
    omega
  have hfac_deg : ∀ Q : Polynomial F, Irreducible Q → Q ∣ P → Q.natDegree = 3 ^ r := by
    intro Q hQ_irr hQ_dvd
    have hQ_ne0 : Q ≠ 0 := hQ_irr.ne_zero
    have hQ_deg_pos : 0 < Q.natDegree := by
      by_contra h0
      have h0' : Q.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hne : Q.coeff 0 ≠ 0 := fun hc => hQ_ne0 (by rw [hC, hc, map_zero])
      exact hQ_irr.not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    have hQ_deg_le : Q.natDegree ≤ 3 ^ r := by
      rw [← hP_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd hP_ne0
    letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let L := AdjoinRoot Q
    let β : L := AdjoinRoot.root Q
    have hβ_pow : β ^ (3 ^ r) = AdjoinRoot.of Q (binFieldGen k) := by
      have hroot : Polynomial.aeval β P = 0 := by
        obtain ⟨R, hR⟩ := hQ_dvd
        rw [hR, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have hsub : β ^ (3 ^ r) - AdjoinRoot.of Q (binFieldGen k) = 0 := by
        change β ^ (3 ^ r) - algebraMap F L (binFieldGen k) = 0
        simpa only [P, binFieldBinomial, map_sub, map_pow, aeval_X, aeval_C] using hroot
      exact sub_eq_zero.mp hsub
    have hβ_one : β ^ (3 ^ (r + k + 1)) = 1 := by
      rw [show r + k + 1 = r + (k + 1) by omega, pow_add, pow_mul, hβ_pow, ← map_pow,
          binFieldGen_pow_three_pow_succ k, map_one]
    have hβ_ne : β ^ (3 ^ (r + k)) ≠ 1 := by
      rw [pow_add, pow_mul, hβ_pow, ← map_pow]
      intro heq
      have h1 : (binFieldGen k) ^ (3 ^ k) = 1 :=
        (AdjoinRoot.of Q).injective (by simpa [map_one] using heq)
      exact binFieldGen_pow_three_pow_ne_one k h1
    have hβ_ne0 : β ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hβ_one
      exact zero_ne_one hβ_one
    have hL_dim : Module.finrank F L = Q.natDegree := by
      rw [(AdjoinRoot.powerBasis hQ_ne0).finrank]; exact AdjoinRoot.powerBasis_dim hQ_ne0
    haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
    haveI : Finite L := Module.finite_of_finite F
    letI : Fintype L := Fintype.ofFinite L
    have hL_card : Fintype.card L = (Fintype.card F) ^ Q.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := L)
      rw [hL_dim] at h1
      exact h1
    let u : Lˣ := Units.mk0 β hβ_ne0
    have hu_one : u ^ (3 ^ (r + k + 1)) = 1 := Units.ext (by simpa [u] using hβ_one)
    have hu_ne : u ^ (3 ^ (r + k)) ≠ 1 := fun h => hβ_ne (by simpa [u] using congrArg Units.val h)
    have hord_dvd : orderOf u ∣ 3 ^ (r + k + 1) := orderOf_dvd_of_pow_eq_one hu_one
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
    have hj_full : j = r + k + 1 := by
      by_contra hne
      have hj_le' : j ≤ r + k := by omega
      have h1 : u ^ (3 ^ (r + k)) = 1 := by
        rw [show 3 ^ (r + k) = 3 ^ j * 3 ^ (r + k - j) by rw [← pow_add, Nat.add_sub_cancel' hj_le'],
            pow_mul, ← hj_eq, pow_orderOf_eq_one, one_pow]
      exact hu_ne h1
    have hord_eq : orderOf u = 3 ^ (r + k + 1) := by rw [hj_eq, hj_full]
    have hlag : 3 ^ (r + k + 1) ∣ Fintype.card L - 1 := by
      rw [← hord_eq]
      have hcard_u : Fintype.card Lˣ = Fintype.card L - 1 := Fintype.card_units L
      rw [← hcard_u]
      exact orderOf_dvd_card
    have hq_eq : Fintype.card F = 4 ^ (3 ^ k) := by
      rw [binField_card k, show 2 * 3 ^ k = 2 * 3 ^ k from rfl, pow_mul]
      norm_num
    rw [hL_card, hq_eq] at hlag
    obtain ⟨h3_q, hnot_q⟩ := three_val_four_pow_three_pow k
    have h3_q1 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans h3_q
    have hdvd_d : 3 ^ ((r + k + 1) - (k + 1)) ∣ Q.natDegree :=
      lte_three_dvd_exp (4 ^ (3 ^ k)) Q.natDegree (r + k + 1) (k + 1)
        (Nat.one_le_pow _ _ (by norm_num)) hQ_deg_pos h3_q1 hnot_q hlag
    rw [show r + k + 1 - (k + 1) = r by omega] at hdvd_d
    have hle_d : 3 ^ r ≤ Q.natDegree := Nat.le_of_dvd hQ_deg_pos hdvd_d
    omega
  refine ⟨hP_not_unit, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  have ha0 : a ≠ 0 := fun h => hP_ne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hP_ne0 (by rw [hab, h, mul_zero])
  obtain ⟨Q, hQ_irr, hQ_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  have hQ_deg : Q.natDegree = 3 ^ r := hfac_deg Q hQ_irr (hQ_dvd_a.trans ⟨b, hab⟩)
  have ha_ge : 3 ^ r ≤ a.natDegree := by
    rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd_a ha0
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := by omega
    have hC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
    have hne : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hC, hc, map_zero])
    exact hb (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
  have hdeg_add : P.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  omega
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section BaseHEncoding
def baseH {m : ℕ} (h : ℕ) (e : Fin m → Fin h) : ℕ :=
  ∑ i : Fin m, (e i).val * h ^ i.val
lemma baseH_lt {m h : ℕ} (e : Fin m → Fin h) : baseH h e < h ^ m := by
  induction m with
  | zero =>
    simp [baseH]
  | succ k ih =>
    unfold baseH
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin k, (e i.castSucc).val * h ^ i.val < h ^ k :=
      ih (fun i => e i.castSucc)
    have hlast : (e (Fin.last k)).val + 1 ≤ h := (e (Fin.last k)).isLt
    have hstep : (∑ i : Fin k, (e i.castSucc).val * h ^ i.val) +
        (e (Fin.last k)).val * h ^ k < ((e (Fin.last k)).val + 1) * h ^ k := by
      have : ((e (Fin.last k)).val + 1) * h ^ k = h ^ k + (e (Fin.last k)).val * h ^ k := by ring
      omega
    have hle : ((e (Fin.last k)).val + 1) * h ^ k ≤ h ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (h ^ k) hlast
    exact lt_of_lt_of_le hstep hle
lemma baseH_injective {m h : ℕ} : Function.Injective (baseH (m := m) h) := by
  induction m with
  | zero =>
    intro e₁ e₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro e₁ e₂ heq
    unfold baseH at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have h1 : ∑ i : Fin k, (e₁ i.castSucc).val * h ^ i.val < h ^ k :=
      baseH_lt (fun i => e₁ i.castSucc)
    have h2 : ∑ i : Fin k, (e₂ i.castSucc).val * h ^ i.val < h ^ k :=
      baseH_lt (fun i => e₂ i.castSucc)
    have hdiv : ∀ (a b q₁ q₂ M : ℕ), a < M → b < M → a + q₁ * M = b + q₂ * M → a = b ∧ q₁ = q₂ := by
      intro a b q₁ q₂ M ha hb h
      have hq : q₁ = q₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (q₁ + 1) * M ≤ q₂ * M := Nat.mul_le_mul_right M hlt
          have : q₁ * M + M ≤ q₂ * M := by linarith
          omega
        · have : (q₂ + 1) * M ≤ q₁ * M := Nat.mul_le_mul_right M hgt
          have : q₂ * M + M ≤ q₁ * M := by linarith
          omega
      subst hq
      exact ⟨by omega, rfl⟩
    obtain ⟨hinit_eq, hlast_eq⟩ := hdiv _ _ _ _ (h ^ k) h1 h2 heq
    have hinit : (fun i : Fin k => e₁ i.castSucc) = (fun i : Fin k => e₂ i.castSucc) :=
      ih hinit_eq
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact Fin.ext hlast_eq
    · intro j
      exact congrFun hinit j
end BaseHEncoding
section ParvareshVardyCondenser
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def pvPoly (E : Polynomial F) (h : ℕ) (f : Polynomial F) (i : ℕ) : Polynomial F :=
  (f ^ (h ^ i)) %ₘ E
noncomputable def pvEval (E : Polynomial F) (h m : ℕ) (f : Polynomial F) (r : F) :
    F × (Fin m → F) :=
  (r, fun i => (pvPoly E h f i.val).eval r)
def evalInterpPoly {D m h : ℕ} (c : Fin D × (Fin m → Fin h) → F) (pt : F × (Fin m → F)) : F :=
  ∑ e : Fin m → Fin h, (∑ d : Fin D, c (d, e) * pt.1 ^ d.val) * ∏ i : Fin m, (pt.2 i) ^ (e i).val
theorem pv_exists_interpolating_poly {D m h : ℕ} (S : Finset (F × (Fin m → F)))
    (hS : S.card < D * h ^ m) :
    ∃ c : Fin D × (Fin m → Fin h) → F, c ≠ 0 ∧ ∀ pt ∈ S, evalInterpPoly c pt = 0 := by
  let evalMap : (Fin D × (Fin m → Fin h) → F) → (S → F) :=
    fun c pt => evalInterpPoly c pt.1
  have hcard_lt : Fintype.card (S → F) < Fintype.card (Fin D × (Fin m → Fin h) → F) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (Fintype.one_lt_card) hS
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt evalMap hcard_lt
  refine ⟨fun x => c₁ x - c₂ x, ?_, ?_⟩
  · intro h0
    apply hne
    funext x
    have hx := congrFun h0 x
    exact sub_eq_zero.mp hx
  · intro pt hpt
    have hpt_eq : evalInterpPoly c₁ pt = evalInterpPoly c₂ pt := congrFun heq ⟨pt, hpt⟩
    have hsub : evalInterpPoly (fun x => c₁ x - c₂ x) pt =
        evalInterpPoly c₁ pt - evalInterpPoly c₂ pt := by
      unfold evalInterpPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun d _ => ?_)
      ring
    rw [hsub, hpt_eq, sub_self]
noncomputable def pvComposedPoly {D m h : ℕ} (E : Polynomial F)
    (c : Fin D × (Fin m → Fin h) → F) (f : Polynomial F) : Polynomial F :=
  ∑ e : Fin m → Fin h,
    (∑ d : Fin D, Polynomial.C (c (d, e)) * Polynomial.X ^ d.val) *
    ∏ i : Fin m, (pvPoly E h f i.val) ^ (e i).val
omit [Fintype F] [DecidableEq F] in
lemma pvComposedPoly_eval {D m h : ℕ} (E : Polynomial F)
    (c : Fin D × (Fin m → Fin h) → F) (f : Polynomial F) (r : F) :
    (pvComposedPoly E c f).eval r = evalInterpPoly c (pvEval E h m f r) := by
  unfold pvComposedPoly evalInterpPoly pvEval
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  congr 1
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    simp
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp
theorem pv_list_size_bound {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m) :
    (Finset.univ.filter (fun coeff : Fin n₀ → F =>
      let f : Polynomial F := ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
      t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m f r ∈ S)).card)).card ≤ h ^ m := by
  classical
  obtain ⟨c, hc_ne, hc_vanish⟩ := pv_exists_interpolating_poly S hS
  let I : Ideal (Polynomial F) := Ideal.span {E}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hE_irred
  let _instFieldK : Field (Polynomial F ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial F →+* (Polynomial F ⧸ I) := Ideal.Quotient.mk I
  let A : (Fin m → Fin h) → Polynomial F :=
    fun e => ∑ d : Fin D, Polynomial.C (c (d, e)) * Polynomial.X ^ d.val
  let Qtilde : Polynomial (Polynomial F ⧸ I) :=
    ∑ e : Fin m → Fin h, Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)
  have hQ_ne : Qtilde ≠ 0 := by
    have hex : ∃ p : Fin D × (Fin m → Fin h), c p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc_ne
      funext p
      exact hall p
    obtain ⟨⟨d₀, e₀⟩, hc0⟩ := hex
    have hAe0_ne : A e₀ ≠ 0 := by
      intro h0
      have hcoeff : (A e₀).coeff d₀.val = 0 := by rw [h0]; simp
      have hcalc : (A e₀).coeff d₀.val = c (d₀, e₀) := by
        unfold A
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single d₀]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro d _ hd
          have hne : d₀.val ≠ d.val := fun h => hd (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ d₀) hm
      exact hc0 (hcalc.symm.trans hcoeff)
    have hAe0_deg : (A e₀).natDegree < E.natDegree := by
      rw [hE_deg]
      have hle : (A e₀).natDegree ≤ D - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun d _ => ?_)
        calc
          (Polynomial.C (c (d, e₀)) * Polynomial.X ^ d.val).natDegree
            ≤ (Polynomial.C (c (d, e₀))).natDegree + (Polynomial.X ^ d.val).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + d.val := by simp
          _ ≤ D - 1 := by omega
      omega
    have hmk_ne : mk (A e₀) ≠ 0 := by
      intro h0
      have hmem : A e₀ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_span_singleton] at hmem
      have hle := Polynomial.natDegree_le_of_dvd hmem hAe0_ne
      omega
    intro hQ0
    have hcoeff0 : Qtilde.coeff (baseH h e₀) = 0 := by rw [hQ0]; simp
    have hcoeff_calc : Qtilde.coeff (baseH h e₀) = mk (A e₀) := by
      unfold Qtilde
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single e₀]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro e _ he
        have hne : baseH h e₀ ≠ baseH h e := fun h => he (baseH_injective h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ e₀) hm
    exact hmk_ne (hcoeff_calc.symm.trans hcoeff0)
  have hQ_deg : Qtilde.natDegree ≤ h ^ m := by
    unfold Qtilde
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e _ => ?_)
    calc
      (Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)).natDegree
        ≤ (Polynomial.C (mk (A e))).natDegree + (Polynomial.X ^ (baseH h e)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ baseH h e := by simp
      _ ≤ h ^ m := (baseH_lt e).le
  let toPoly : (Fin n₀ → F) → Polynomial F :=
    fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
  have htoPoly_deg : ∀ coeff, (toPoly coeff).natDegree < n₀ := by
    intro coeff
    have hle : (toPoly coeff).natDegree ≤ n₀ - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      calc
        (Polynomial.C (coeff j) * Polynomial.X ^ j.val).natDegree
          ≤ (Polynomial.C (coeff j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + j.val := by simp
        _ ≤ n₀ - 1 := by omega
    omega
  have htoPoly_inj : Function.Injective (fun coeff => mk (toPoly coeff)) := by
    intro c₁ c₂ heq
    have hsub0 : mk (toPoly c₁ - toPoly c₂) = 0 := by
      dsimp only at heq
      rw [map_sub, heq, sub_self]
    have hmem : toPoly c₁ - toPoly c₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
    rw [Ideal.mem_span_singleton] at hmem
    have hpoly_eq : toPoly c₁ = toPoly c₂ := by
      by_contra hne
      have hsub_ne : toPoly c₁ - toPoly c₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd hmem hsub_ne
      have hdeg_lt : (toPoly c₁ - toPoly c₂).natDegree < n₀ :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt (htoPoly_deg c₁) (htoPoly_deg c₂))
      omega
    funext j
    have hc1 : (toPoly c₁).coeff j.val = c₁ j := by
      unfold toPoly
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hc2 : (toPoly c₂).coeff j.val = c₂ j := by
      unfold toPoly
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [← hc1, ← hc2, hpoly_eq]
  let GoodCoeff := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card)
  have hmap_sub : GoodCoeff.image (fun coeff => mk (toPoly coeff)) ⊆ Qtilde.roots.toFinset := by
    intro z hz
    obtain ⟨coeff, hcoeff, rfl⟩ := Finset.mem_image.mp hz
    have hhit : t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card :=
      (Finset.mem_filter.mp hcoeff).2
    have hR0 : pvComposedPoly E c (toPoly coeff) = 0 := by
      by_contra hRne
      have hroots_sub : Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S) ⊆
          (pvComposedPoly E c (toPoly coeff)).roots.toFinset := by
        intro r hr
        have hrS : pvEval E h m (toPoly coeff) r ∈ S := (Finset.mem_filter.mp hr).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot,
          pvComposedPoly_eval]
        exact hc_vanish _ hrS
      have hcard_le : (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card ≤
          (pvComposedPoly E c (toPoly coeff)).natDegree :=
        (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      have hdeg_lt : (pvComposedPoly E c (toPoly coeff)).natDegree < D + m * (h - 1) * n₀ := by
        rw [← hE_deg]
        have hle_tot : (pvComposedPoly E c (toPoly coeff)).natDegree ≤ (D - 1) + m * (h - 1) * E.natDegree := by
          unfold pvComposedPoly
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e _ => ?_)
          have hA_deg : (A e).natDegree ≤ D - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun d _ => ?_)
            calc
              (Polynomial.C (c (d, e)) * Polynomial.X ^ d.val).natDegree
                ≤ (Polynomial.C (c (d, e))).natDegree + (Polynomial.X ^ d.val).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 0 + d.val := by simp
              _ ≤ D - 1 := by omega
          have hP_deg : (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree ≤
              m * (h - 1) * E.natDegree := by
            calc
              (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree
                ≤ ∑ i : Fin m, ((pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree :=
                  Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ i : Fin m, (e i).val * (pvPoly E h (toPoly coeff) i.val).natDegree :=
                  Finset.sum_le_sum (fun i _ => Polynomial.natDegree_pow_le)
              _ ≤ ∑ _i : Fin m, (h - 1) * E.natDegree := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  have hei : (e i).val ≤ h - 1 := by omega
                  have hmod : (pvPoly E h (toPoly coeff) i.val).natDegree ≤ E.natDegree := by
                    unfold pvPoly
                    by_cases hEdeg : E.natDegree = 0
                    · have hE1 : E = 1 := Polynomial.eq_one_of_monic_natDegree_zero hE_monic hEdeg
                      rw [hE1, Polynomial.modByMonic_one]; simp
                    · exact (Polynomial.natDegree_modByMonic_lt _ hE_monic
                      (fun h1 => hEdeg (by rw [h1, Polynomial.natDegree_one]))).le
                  exact Nat.mul_le_mul hei hmod
              _ = m * ((h - 1) * E.natDegree) := by simp
              _ = m * (h - 1) * E.natDegree := by ring
          calc
            (A e * ∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree
              ≤ (A e).natDegree + (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (D - 1) + m * (h - 1) * E.natDegree := Nat.add_le_add hA_deg hP_deg
        omega
      omega
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    have hmod_eq : ∀ i : Fin m, mk (pvPoly E h (toPoly coeff) i.val) = (mk (toPoly coeff)) ^ (h ^ i.val) := by
      intro i
      unfold pvPoly
      have hdiv := Polynomial.modByMonic_add_div (toPoly coeff ^ (h ^ i.val)) E
      have hmkE : mk E = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton E))
      have h1 : mk ((toPoly coeff ^ (h ^ i.val)) %ₘ E + E * ((toPoly coeff ^ (h ^ i.val)) /ₘ E)) =
          mk (toPoly coeff ^ (h ^ i.val)) := congrArg mk hdiv
      rw [map_add, map_mul, hmkE, zero_mul, add_zero, map_pow] at h1
      exact h1
    have hQeval : Qtilde.eval (mk (toPoly coeff)) = mk (pvComposedPoly E c (toPoly coeff)) := by
      rw [show Qtilde.eval (mk (toPoly coeff)) =
            ∑ e : Fin m → Fin h, (Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)).eval (mk (toPoly coeff)) from
            Polynomial.eval_finsetSum _ _ _]
      rw [show mk (pvComposedPoly E c (toPoly coeff)) =
            ∑ e : Fin m → Fin h, mk (A e * ∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val) from
            map_sum mk _ _]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_prod]
      congr 1
      have hprod : ∏ i : Fin m, mk ((pvPoly E h (toPoly coeff) i.val) ^ (e i).val) =
          (mk (toPoly coeff)) ^ (baseH h e) := by
        unfold baseH
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [map_pow, hmod_eq i, ← pow_mul, mul_comm (h ^ i.val)]
      exact hprod.symm
    rw [hQeval, hR0, map_zero]
  calc
    GoodCoeff.card = (GoodCoeff.image (fun coeff => mk (toPoly coeff))).card :=
      (Finset.card_image_of_injective GoodCoeff htoPoly_inj).symm
    _ ≤ Qtilde.roots.toFinset.card := Finset.card_le_card hmap_sub
    _ ≤ Qtilde.roots.card := Multiset.toFinset_card_le _
    _ ≤ Qtilde.natDegree := Polynomial.card_roots' Qtilde
    _ ≤ h ^ m := hQ_deg
end ParvareshVardyCondenser
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section ProductSplitChainRule
variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
lemma marginal_minEntropy_of_prod (μ : FinDist (W₁ × W₂)) (M_inv : ℝ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) (w₁ : W₁) :
    (μ.map Prod.fst).prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv := by
  unfold FinDist.map
  dsimp only
  have hfilt : Finset.univ.filter (fun w : W₁ × W₂ => w.1 = w₁) =
      Finset.univ.image (fun w₂ : W₂ => (w₁, w₂)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨b, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  calc
    ∑ w₂ : W₂, μ.prob (w₁, w₂) ≤ ∑ _w₂ : W₂, M_inv := Finset.sum_le_sum (fun w₂ _ => hμ (w₁, w₂))
    _ = (Fintype.card W₂ : ℝ) * M_inv := by simp
lemma cond_prob_le_of_prod (μ : FinDist (W₁ × W₂)) (M_inv θ : ℝ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) (hθ_pos : 0 < θ)
    (w₁ : W₁) (hw₁ : θ ≤ marginalProb μ Prod.fst w₁) :
    ∀ w₂ : W₂, ((condDist μ Prod.fst w₁ (lt_of_lt_of_le hθ_pos hw₁)).map Prod.snd).prob w₂ ≤
      M_inv / θ := by
  intro w₂
  have hpos : 0 < marginalProb μ Prod.fst w₁ := lt_of_lt_of_le hθ_pos hw₁
  unfold FinDist.map condDist
  dsimp only
  rw [Finset.sum_filter]
  have hsingle : (∑ x : W₁ × W₂, if x.2 = w₂ then
      (if x.1 = w₁ then μ.prob x / marginalProb μ Prod.fst w₁ else 0) else 0) =
      μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁ := by
    rw [Finset.sum_eq_single (w₁, w₂)]
    · simp
    · intro ⟨a, b⟩ _ hne
      by_cases hb : b = w₂
      · subst hb
        have ha : a ≠ w₁ := fun h => hne (by rw [h])
        simp [ha]
      · simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsingle]
  have hM_nn : 0 ≤ M_inv := le_trans (μ.nonneg (w₁, w₂)) (hμ (w₁, w₂))
  calc
    μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁
      ≤ M_inv / marginalProb μ Prod.fst w₁ := div_le_div_of_nonneg_right (hμ (w₁, w₂)) hpos.le
    _ ≤ M_inv / θ := div_le_div_of_nonneg_left hM_nn hθ_pos hw₁
omit [DecidableEq W₂] in
lemma small_marginal_event_le (μ : FinDist (W₁ × W₂)) (θ : ℝ) (hθ : 0 ≤ θ) :
    μ.event (fun w => marginalProb μ Prod.fst w.1 < θ) ≤ (Fintype.card W₁ : ℝ) * θ := by
  unfold FinDist.event
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc
    ∑ w₁ : W₁, ∑ w₂ : W₂, (if marginalProb μ Prod.fst w₁ < θ then μ.prob (w₁, w₂) else 0)
      = ∑ w₁ : W₁, if marginalProb μ Prod.fst w₁ < θ then marginalProb μ Prod.fst w₁ else 0 := by
          refine Finset.sum_congr rfl (fun w₁ _ => ?_)
          by_cases h : marginalProb μ Prod.fst w₁ < θ
          · simp only [h, ↓reduceIte]
            unfold marginalProb
            rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
            · simp
            · intro a _ ha; simp [ha]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [h]
    _ ≤ ∑ _w₁ : W₁, θ := by
          refine Finset.sum_le_sum (fun w₁ _ => ?_)
          by_cases h : marginalProb μ Prod.fst w₁ < θ
          · simp [h, h.le]
          · simp [h, hθ]
    _ = (Fintype.card W₁ : ℝ) * θ := by simp
end ProductSplitChainRule
section JointConditionalTVD
theorem tvd_joint_cond_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : FinDist (A × B)) (f : A → B → C) (ν : FinDist C)
    (Good : A → Prop) [DecidablePred Good] (δ ε : ℝ)
    (hε : 0 ≤ ε)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hgood : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν ≤ ε) :
    FinDist.tvd (μ.map (fun p => (p.1, f p.1 p.2))) ((μ.map Prod.fst).prod ν) ≤ δ + ε := by
  let ρ := μ.map (fun p => (p.1, f p.1 p.2))
  let π := (μ.map Prod.fst).prod ν
  have hmarg_eq : ∀ a : A, (μ.map Prod.fst).prob a = marginalProb μ Prod.fst a := fun _ => rfl
  have htvd_split : FinDist.tvd ρ π =
      ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Finset.mul_sum]
  rw [htvd_split]
  have hfiber : ∀ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| ≤
      marginalProb μ Prod.fst a * (if Good a then ε else 1) := by
    intro a
    by_cases ha : 0 < marginalProb μ Prod.fst a
    · -- Factor out `marginalProb μ Prod.fst a`
      have hρ_eq : ∀ c : C, ρ.prob (a, c) =
          marginalProb μ Prod.fst a * ((condDist μ Prod.fst a ha).map (fun p => f a p.2)).prob c := by
        intro c
        unfold ρ FinDist.map condDist
        dsimp only
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ⟨a', b'⟩ _ => ?_)
        by_cases h1 : a' = a
        · subst h1
          by_cases h2 : f a' b' = c
          · simp [h2, mul_div_cancel₀ _ ha.ne']
          · simp [h2]
        · have hne : (a', f a' b') ≠ (a, c) := fun h => h1 (congrArg Prod.fst h)
          simp [h1, hne]
      have hπ_eq : ∀ c : C, π.prob (a, c) = marginalProb μ Prod.fst a * ν.prob c := by
        intro c; unfold π FinDist.prod; rfl
      have hterm : (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| =
          marginalProb μ Prod.fst a *
            FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν := by
        unfold FinDist.tvd
        simp_rw [hρ_eq, hπ_eq, ← mul_sub, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
        ring
      rw [hterm]
      apply mul_le_mul_of_nonneg_left _ ha.le
      by_cases hG : Good a
      · simp only [hG, ↓reduceIte]
        exact hgood a hG ha
      · simp only [hG, ↓reduceIte]
        exact tvd_le_one _ _
    · -- `marginalProb μ Prod.fst a = 0`, so both `ρ.prob (a, c)` and `π.prob (a, c)` are 0
      have hm0 : marginalProb μ Prod.fst a = 0 := by
        have hnn : 0 ≤ marginalProb μ Prod.fst a :=
          Finset.sum_nonneg (fun x _ => μ.nonneg x)
        linarith
      have hρ0 : ∀ c : C, ρ.prob (a, c) = 0 := by
        intro c
        unfold ρ FinDist.map
        dsimp only
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxa : x.1 = a := congrArg Prod.fst (Finset.mem_filter.mp hx).2
        have hle : μ.prob x ≤ marginalProb μ Prod.fst a := by
          unfold marginalProb
          exact Finset.single_le_sum (fun y _ => μ.nonneg y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxa⟩)
        linarith [μ.nonneg x]
      have hπ0 : ∀ c : C, π.prob (a, c) = 0 := by
        intro c; unfold π FinDist.prod; dsimp only; rw [hmarg_eq, hm0, zero_mul]
      simp [hρ0, hπ0, hm0]
  have hsum_good : ∑ a : A, marginalProb μ Prod.fst a = 1 := by
    have := (μ.map Prod.fst).sum_eq_one
    exact this
  have hsum_bad : ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) =
      μ.event (fun p => ¬ Good p.1) := by
    unfold FinDist.event
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hG : Good a
    · simp [hG]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      unfold marginalProb
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)|
      ≤ ∑ a : A, marginalProb μ Prod.fst a * (if Good a then ε else 1) :=
        Finset.sum_le_sum (fun a _ => hfiber a)
    _ ≤ ∑ a : A, (marginalProb μ Prod.fst a * ε +
          (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a)) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hnn : 0 ≤ marginalProb μ Prod.fst a := Finset.sum_nonneg (fun x _ => μ.nonneg x)
        by_cases hG : Good a
        · simp [hG]
        · simp only [hG, ↓reduceIte, mul_one]
          nlinarith
    _ = (∑ a : A, marginalProb μ Prod.fst a) * ε +
        ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = 1 * ε + μ.event (fun p => ¬ Good p.1) := by rw [hsum_good, hsum_bad]
    _ ≤ δ + ε := by linarith
end JointConditionalTVD
section BlockSourceComposition
lemma finDist_map_comp {X Y Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z']
    [DecidableEq Y] [DecidableEq Z'] (ρ : FinDist X) (g₁ : X → Y) (g₂ : Y → Z') :
    (ρ.map g₁).map g₂ = ρ.map (g₂ ∘ g₁) := by
  have hp : ((ρ.map g₁).map g₂).prob = (ρ.map (g₂ ∘ g₁)).prob := by
    funext z'
    unfold FinDist.map
    dsimp only
    simp_rw [Finset.sum_filter]
    have hite : ∀ y : Y, (if g₂ y = z' then ∑ x : X, if g₁ x = y then ρ.prob x else 0 else 0) =
        ∑ x : X, if g₁ x = y ∧ g₂ y = z' then ρ.prob x else 0 := by
      intro y; by_cases hy : g₂ y = z' <;> simp [hy]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (g₁ x)]
    · simp [Function.comp]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {a b : FinDist Z'}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hp
theorem block_source_strongExt_comp
    {W₁ W₂ S₀ S₁ Z : Type*}
    [Fintype W₁] [Fintype W₂] [Fintype S₀] [Fintype S₁] [Fintype Z]
    [Nonempty S₀] [Nonempty S₁] [Nonempty Z]
    [DecidableEq W₁] [DecidableEq W₂] [DecidableEq S₀] [DecidableEq S₁] [DecidableEq Z]
    (μ : FinDist (W₁ × W₂))
    (Ext₂ : S₀ → W₂ → S₁) (Ext₁ : S₁ → W₁ → Z)
    (Good : W₁ → Prop) [DecidablePred Good] (δ ε₁ ε₂ : ℝ)
    (hε₂ : 0 ≤ ε₂)
    (hbad : μ.event (fun w => ¬ Good w.1) ≤ δ)
    (hExt₂ : ∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ Prod.fst w₁),
      FinDist.tvd (strongExtDist ((condDist μ Prod.fst w₁ hw₁).map Prod.snd) Ext₂)
        FinDist.univUniform ≤ ε₂)
    (hExt₁ : FinDist.tvd (strongExtDist (μ.map Prod.fst) Ext₁) FinDist.univUniform ≤ ε₁) :
    let compExt : S₀ → W₁ × W₂ → S₁ × Z :=
      fun s₀ w => let s₁ := Ext₂ s₀ w.2; (s₁, Ext₁ s₁ w.1)
    FinDist.tvd (strongExtDist μ compExt) FinDist.univUniform ≤ δ + ε₂ + ε₁ := by
  intro compExt
  let eSW : S₀ × (W₁ × W₂) ≃ W₁ × (S₀ × W₂) :=
    { toFun := fun ⟨s₀, w₁, w₂⟩ => (w₁, s₀, w₂)
      invFun := fun ⟨w₁, s₀, w₂⟩ => (s₀, w₁, w₂)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let μ' : FinDist (W₁ × (S₀ × W₂)) := ((FinDist.univUniform (α := S₀)).prod μ).map eSW
  have hμ'_marg : ∀ w₁ : W₁, marginalProb μ' Prod.fst w₁ = marginalProb μ Prod.fst w₁ := by
    intro w₁
    unfold marginalProb μ' FinDist.map FinDist.prod FinDist.univUniform
    dsimp only [eSW, Equiv.coe_fn_mk]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS : ∑ x ∈ Finset.univ.filter (fun x : W₁ × W₂ => x.1 = w₁), μ.prob x =
        ∑ w₂ : W₂, μ.prob (w₁, w₂) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
      · simp
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hRHS, Finset.sum_eq_single w₁]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have hpt : ∀ (s₀ : S₀) (w₂ : W₂),
          (∑ x ∈ Finset.univ.filter (fun x : S₀ × W₁ × W₂ => (x.2.1, x.1, x.2.2) = (w₁, s₀, w₂)),
            (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob x.2) =
          (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob (w₁, w₂) := by
        intro s₀ w₂
        rw [Finset.sum_filter, Finset.sum_eq_single (s₀, w₁, w₂)]
        · simp
        · intro ⟨s', a', b'⟩ _ hne
          have : (a', s', b') ≠ (w₁, s₀, w₂) := by
            intro h; apply hne
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            dsimp only at h1 h2 h3; rw [h1, h2, h3]
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS0]
    · intro a _ ha
      refine Finset.sum_eq_zero (fun _ _ => by simp [ha])
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμ'_bad : μ'.event (fun p => ¬ Good p.1) ≤ δ := by
    have heq : μ'.event (fun p => ¬ Good p.1) = μ.event (fun w => ¬ Good w.1) := by
      unfold FinDist.event
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun w₁ _ => ?_)
      by_cases hG : Good w₁
      · simp [hG]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hL : ∑ p : S₀ × W₂, μ'.prob (w₁, p) = marginalProb μ' Prod.fst w₁ := by
          unfold marginalProb
          symm
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
          · simp
          · intro a _ ha; simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hR : ∑ w₂ : W₂, μ.prob (w₁, w₂) = marginalProb μ Prod.fst w₁ := by
          unfold marginalProb
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single w₁]
          · simp
          · intro a _ ha; simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, hμ'_marg w₁]
    rw [heq]; exact hbad
  have hμ'_good : ∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ' Prod.fst w₁),
      FinDist.tvd ((condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)))
        FinDist.univUniform ≤ ε₂ := by
    intro w₁ hG hw₁
    have hw₁' : 0 < marginalProb μ Prod.fst w₁ := by rwa [← hμ'_marg w₁]
    have hdist_eq : (condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)) =
        strongExtDist ((condDist μ Prod.fst w₁ hw₁').map Prod.snd) Ext₂ := by
      have hprob : ((condDist μ' Prod.fst w₁ hw₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))).prob =
          (strongExtDist ((condDist μ Prod.fst w₁ hw₁').map Prod.snd) Ext₂).prob := by
        funext ⟨s₀, s₁⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform condDist
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Finset.sum_eq_single s₀]
            · simp only [hμ'_marg w₁]
              refine Finset.sum_congr rfl (fun w₂ _ => ?_)
              by_cases hExt : Ext₂ s₀ w₂ = s₁
              · simp only [hExt, ↓reduceIte]
                have hμ'_pt : μ'.prob (w₁, s₀, w₂) =
                    (1 : ℝ) / (Fintype.card S₀ : ℝ) * μ.prob (w₁, w₂) := by
                  unfold μ' FinDist.map FinDist.prod FinDist.univUniform
                  dsimp only [eSW, Equiv.coe_fn_mk]
                  rw [Finset.sum_filter, Finset.sum_eq_single (s₀, w₁, w₂)]
                  · simp
                  · intro ⟨s', a', b'⟩ _ hne
                    have : (a', s', b') ≠ (w₁, s₀, w₂) := by
                      intro h; apply hne
                      have h1 := congrArg Prod.fst h
                      have h2 := congrArg (fun p => p.2.1) h
                      have h3 := congrArg (fun p => p.2.2) h
                      dsimp only at h1 h2 h3; rw [h1, h2, h3]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hR_pt : (∑ x ∈ Finset.univ.filter (fun x : W₁ × W₂ => x.2 = w₂),
                    if x.1 = w₁ then μ.prob x / marginalProb μ Prod.fst w₁ else 0) =
                    μ.prob (w₁, w₂) / marginalProb μ Prod.fst w₁ := by
                  rw [Finset.sum_filter, Finset.sum_eq_single (w₁, w₂)]
                  · simp
                  · intro ⟨a', b'⟩ _ hne
                    by_cases hb : b' = w₂
                    · subst hb; have ha : a' ≠ w₁ := fun h => hne (by rw [h]); simp [ha]
                    · simp [hb]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hμ'_pt, hR_pt]
                simp only [and_self, ↓reduceIte]
                ring
              · simp [hExt]
            · intro s' _ hs'
              refine Finset.sum_eq_zero (fun w₂ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s' _ hs'
            refine Finset.sum_eq_zero (fun w₂ _ => by simp [hs'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha
          refine Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hfin : ∀ {a b : FinDist (S₀ × S₁)}, a.prob = b.prob → a = b := by
        intro a b hab; cases a; cases b; congr
      exact hfin hprob
    rw [hdist_eq]
    exact hExt₂ w₁ hG hw₁'
  have hstep1 := tvd_joint_cond_le μ' (fun _ p => (p.1, Ext₂ p.1 p.2))
    (FinDist.univUniform (α := S₀ × S₁)) Good δ ε₂ hε₂ hμ'_bad hμ'_good
  let post : W₁ × (S₀ × S₁) → S₀ × (S₁ × Z) := fun ⟨w₁, s₀, s₁⟩ => (s₀, s₁, Ext₁ s₁ w₁)
  have hLHS_eq : (μ'.map (fun p => (p.1, p.2.1, Ext₂ p.2.1 p.2.2))).map post =
      strongExtDist μ compExt := by
    unfold μ' strongExtDist compExt
    rw [finDist_map_comp, finDist_map_comp]
    rfl
  have h1 : FinDist.tvd (strongExtDist μ compExt) (((μ'.map Prod.fst).prod FinDist.univUniform).map post) ≤ δ + ε₂ := by
    rw [← hLHS_eq]
    exact FinDist.tvd_map_le _ _ post |>.trans hstep1
  have hmid_eq : ((μ'.map Prod.fst).prod (FinDist.univUniform (α := S₀ × S₁))).map post =
      (FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁) := by
    have hmarg_dist : μ'.map Prod.fst = μ.map Prod.fst := by
      have hp : (μ'.map Prod.fst).prob = (μ.map Prod.fst).prob := funext hμ'_marg
      have hfin : ∀ {a b : FinDist W₁}, a.prob = b.prob → a = b := by
        intro a b hab; cases a; cases b; congr
      exact hfin hp
    rw [hmarg_dist]
    have hprob : (((μ.map Prod.fst).prod (FinDist.univUniform (α := S₀ × S₁))).map post).prob =
        ((FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁)).prob := by
      funext ⟨s₀, s₁, z⟩
      unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
      dsimp only [post]
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum, Finset.sum_eq_single s₁]
      · simp only [Prod.mk.injEq, true_and]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single s₀]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single s₁]
          · simp only [true_and, Fintype.card_prod, Nat.cast_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w₁ _ => ?_)
            by_cases hz : Ext₁ s₁ w₁ = z
            · simp only [hz, ↓reduceIte]
              have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have hS1 : (Fintype.card S₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              field_simp [hS0, hS1]
            · simp [hz]
          · intro s1' _ hs1'
            refine Finset.sum_eq_zero (fun w₁ _ => by simp [hs1'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro s0' _ hs0'
          refine Finset.sum_eq_zero (fun w₁ _ => Finset.sum_eq_zero (fun s1' _ => by simp [hs0']))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s1' _ hs1'
        rw [Finset.sum_eq_zero (fun w₁ _ => by simp [hs1']), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {a b : FinDist (S₀ × S₁ × Z)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hprob
  have huniv_prod : (FinDist.univUniform (α := S₀)).prod (FinDist.univUniform (α := S₁ × Z)) =
      FinDist.univUniform := by
    have hp : ((FinDist.univUniform (α := S₀)).prod (FinDist.univUniform (α := S₁ × Z))).prob =
        (FinDist.univUniform (α := S₀ × S₁ × Z)).prob := by
      funext ⟨s₀, s₁, z⟩
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      have hcard : (Fintype.card (S₀ × S₁ × Z) : ℝ) =
          (Fintype.card S₀ : ℝ) * (Fintype.card (S₁ × Z) : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul]
      rw [hcard]
      have hS0 : (Fintype.card S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hS1Z : (Fintype.card (S₁ × Z) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS0, hS1Z]
    have hfin : ∀ {a b : FinDist (S₀ × S₁ × Z)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hp
  have h2 : FinDist.tvd (((μ'.map Prod.fst).prod FinDist.univUniform).map post) FinDist.univUniform ≤ ε₁ := by
    rw [hmid_eq, ← huniv_prod]
    calc
      FinDist.tvd ((FinDist.univUniform (α := S₀)).prod (strongExtDist (μ.map Prod.fst) Ext₁))
          ((FinDist.univUniform (α := S₀)).prod FinDist.univUniform)
        ≤ FinDist.tvd (FinDist.univUniform (α := S₀)) FinDist.univUniform +
          FinDist.tvd (strongExtDist (μ.map Prod.fst) Ext₁) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ 0 + ε₁ := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := S₀)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [hExt₁, h0]
      _ = ε₁ := zero_add _
  exact (FinDist.tvd_triangle _ _ _).trans (add_le_add h1 h2)
end BlockSourceComposition
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section HeavySetMinEntropy
theorem exists_minEntropy_close_of_heavy_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ρ : FinDist Ω) (K : ℕ) (ε : ℝ)
    (hK1 : 1 ≤ K) (hK_card : K ≤ Fintype.card Ω)
    (hsmall : ∀ S : Finset Ω, S.card < K → ρ.event (fun ω => ω ∈ S) ≤ ε) :
    ∃ ρ' : FinDist Ω,
      (∀ ω, ρ'.prob ω ≤ (1 : ℝ) / (K : ℝ)) ∧
      FinDist.tvd ρ ρ' ≤ ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let cap : ℝ := (1 : ℝ) / (K : ℝ)
  have hcap_pos : 0 < cap := div_pos one_pos hK_pos
  let Heavy : Finset Ω := Finset.univ.filter (fun ω => cap < ρ.prob ω)
  let Light : Finset Ω := Finset.univ.filter (fun ω => ρ.prob ω ≤ cap)
  have hdisj : Disjoint Heavy Light := by
    rw [Finset.disjoint_left]; intro ω h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : Heavy ∪ Light = Finset.univ := by
    ext ω; simp only [Heavy, Light, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge cap (ρ.prob ω))
  have hHeavy_lt : Heavy.card < K := by
    by_contra hge
    push Not at hge
    have hsum_gt : (1 : ℝ) < ∑ ω ∈ Heavy, ρ.prob ω := by
      have hne : Heavy.Nonempty := Finset.card_pos.mp (by omega)
      have hstrict : ∑ _ω ∈ Heavy, cap < ∑ ω ∈ Heavy, ρ.prob ω :=
        Finset.sum_lt_sum_of_nonempty hne (fun ω hω => (Finset.mem_filter.mp hω).2)
      have hconst : ∑ _ω ∈ Heavy, cap = (Heavy.card : ℝ) / (K : ℝ) := by
        simp [cap, nsmul_eq_mul, div_eq_mul_inv]
      have h1le : (1 : ℝ) ≤ (Heavy.card : ℝ) / (K : ℝ) := by
        rw [one_le_div hK_pos]; exact_mod_cast hge
      linarith
    have hsum_le : ∑ ω ∈ Heavy, ρ.prob ω ≤ 1 := by
      rw [← ρ.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => ρ.nonneg ω)
    linarith
  let Δ : ℝ := ∑ ω ∈ Heavy, (ρ.prob ω - cap)
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg (fun ω hω => by linarith [(Finset.mem_filter.mp hω).2])
  have hΔ_le_heavy : Δ ≤ ρ.event (fun ω => ω ∈ Heavy) := by
    unfold Δ FinDist.event
    have hfilt : Finset.univ.filter (fun ω => ω ∈ Heavy) = Heavy := by ext ω; simp
    rw [hfilt]
    refine Finset.sum_le_sum (fun ω _ => by linarith)
  have hΔ_le_eps : Δ ≤ ε := hΔ_le_heavy.trans (hsmall Heavy hHeavy_lt)
  let Slack : ℝ := ∑ ω ∈ Light, (cap - ρ.prob ω)
  have hSlack_ge : Δ ≤ Slack := by
    have hdiff : Slack - Δ = (Fintype.card Ω : ℝ) * cap - 1 := by
      unfold Slack Δ
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hcard_add : (Heavy.card : ℝ) + (Light.card : ℝ) = (Fintype.card Ω : ℝ) := by
        have hnat : Heavy.card + Light.card = Fintype.card Ω := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        exact_mod_cast hnat
      have hprob_add : (∑ ω ∈ Heavy, ρ.prob ω) + (∑ ω ∈ Light, ρ.prob ω) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, ρ.sum_eq_one]
      nlinarith
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) * cap := by
      unfold cap
      rw [mul_one_div, one_le_div hK_pos]
      exact_mod_cast hK_card
    linarith
  by_cases hΔ0 : Δ = 0
  · -- Already has min-entropy `≥ log₂ K`!
    have hprob_le : ∀ ω, ρ.prob ω ≤ cap := by
      intro ω
      by_contra hgt
      push Not at hgt
      have hmem : ω ∈ Heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hgt⟩
      have hle : ρ.prob ω - cap ≤ Δ :=
        Finset.single_le_sum (f := fun x => ρ.prob x - cap)
          (fun x hx => by linarith [(Finset.mem_filter.mp hx).2]) hmem
      linarith
    refine ⟨ρ, hprob_le, ?_⟩
    have h0 : FinDist.tvd ρ ρ = 0 := by unfold FinDist.tvd; simp
    rw [h0]
    exact hΔ_nn.trans hΔ_le_eps
  · -- `0 < Δ ≤ Slack`, so redistribute `Δ` proportionally to `cap - ρ.prob ω` on `Light`!
    have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    have hSlack_pos : 0 < Slack := lt_of_lt_of_le hΔ_pos hSlack_ge
    let t : ℝ := Δ / Slack
    have ht_nn : 0 ≤ t := div_nonneg hΔ_pos.le hSlack_pos.le
    have ht_le1 : t ≤ 1 := (div_le_one hSlack_pos).mpr hSlack_ge
    let p' : Ω → ℝ := fun ω =>
      if cap < ρ.prob ω then cap else ρ.prob ω + t * (cap - ρ.prob ω)
    have hp'_nn : ∀ ω, 0 ≤ p' ω := by
      intro ω; unfold p'
      by_cases h : cap < ρ.prob ω
      · simp [h, hcap_pos.le]
      · simp only [h, ↓reduceIte]
        have hle : ρ.prob ω ≤ cap := not_lt.mp h
        have h1 : 0 ≤ t * (cap - ρ.prob ω) := mul_nonneg ht_nn (by linarith)
        linarith [ρ.nonneg ω]
    have hp'_le : ∀ ω, p' ω ≤ cap := by
      intro ω; unfold p'
      by_cases h : cap < ρ.prob ω
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hle : ρ.prob ω ≤ cap := not_lt.mp h
        have h1 : t * (cap - ρ.prob ω) ≤ 1 * (cap - ρ.prob ω) :=
          mul_le_mul_of_nonneg_right ht_le1 (by linarith)
        linarith
    have hp'_sum : ∑ ω : Ω, p' ω = 1 := by
      rw [← hunion, Finset.sum_union hdisj]
      have hH : ∑ ω ∈ Heavy, p' ω = (∑ ω ∈ Heavy, ρ.prob ω) - Δ := by
        have hpt : ∀ ω ∈ Heavy, p' ω = cap := fun ω hω => if_pos (Finset.mem_filter.mp hω).2
        rw [Finset.sum_congr rfl hpt]
        unfold Δ; rw [Finset.sum_sub_distrib]; ring
      have hL : ∑ ω ∈ Light, p' ω = (∑ ω ∈ Light, ρ.prob ω) + Δ := by
        have hpt : ∀ ω ∈ Light, p' ω = ρ.prob ω + t * (cap - ρ.prob ω) := fun ω hω =>
          if_neg (not_lt.mpr (Finset.mem_filter.mp hω).2)
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have htS : t * Slack = Δ := div_mul_cancel₀ Δ hSlack_pos.ne'
        change (∑ ω ∈ Light, ρ.prob ω) + t * Slack = (∑ ω ∈ Light, ρ.prob ω) + Δ
        rw [htS]
      rw [hH, hL]
      have htot : (∑ ω ∈ Heavy, ρ.prob ω) + (∑ ω ∈ Light, ρ.prob ω) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, ρ.sum_eq_one]
      linarith
    let ρ' : FinDist Ω := ⟨p', hp'_nn, hp'_sum⟩
    refine ⟨ρ', hp'_le, ?_⟩
    have htvd : FinDist.tvd ρ ρ' = Δ := by
      unfold FinDist.tvd
      rw [← hunion, Finset.sum_union hdisj]
      have hH : ∑ ω ∈ Heavy, |ρ.prob ω - p' ω| = Δ := by
        unfold Δ
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        have hgt := (Finset.mem_filter.mp hω).2
        have hp' : p' ω = cap := if_pos hgt
        rw [hp', abs_of_pos (by linarith)]
      have hL : ∑ ω ∈ Light, |ρ.prob ω - p' ω| = Δ := by
        have hpt : ∀ ω ∈ Light, |ρ.prob ω - p' ω| = t * (cap - ρ.prob ω) := by
          intro ω hω
          have hle := (Finset.mem_filter.mp hω).2
          have hp' : p' ω = ρ.prob ω + t * (cap - ρ.prob ω) := if_neg (not_lt.mpr hle)
          rw [hp', show ρ.prob ω - (ρ.prob ω + t * (cap - ρ.prob ω)) = -(t * (cap - ρ.prob ω)) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg ht_nn (by linarith))]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        exact div_mul_cancel₀ Δ hSlack_pos.ne'
      change (1 / 2 : ℝ) * ((∑ ω ∈ Heavy, |ρ.prob ω - p' ω|) + (∑ ω ∈ Light, |ρ.prob ω - p' ω|)) = Δ
      rw [hH, hL]; ring
    rw [htvd]
    exact hΔ_le_eps
end HeavySetMinEntropy
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section MultiBlockSeedReuse
theorem seed_reuse_step_tvd
    {A B S Z_A Z_B : Type*}
    [Fintype A] [Fintype B] [Fintype S] [Fintype Z_A] [Fintype Z_B]
    [Nonempty S] [Nonempty Z_A] [Nonempty Z_B]
    [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq Z_A] [DecidableEq Z_B]
    (μ : FinDist (A × B))
    (extA : S → A → Z_A) (extB : S → B → Z_B)
    (Good : A → Prop) [DecidablePred Good] (δ ε_A ε_B : ℝ)
    (hεB : 0 ≤ ε_B)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hB : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd (strongExtDist ((condDist μ Prod.fst a ha).map Prod.snd) extB)
        FinDist.univUniform ≤ ε_B)
    (hA : FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform ≤ ε_A) :
    FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      FinDist.univUniform ≤ δ + ε_B + ε_A := by
  let eSW : S × (A × B) ≃ A × (S × B) :=
    { toFun := fun ⟨s, a, b⟩ => (a, s, b)
      invFun := fun ⟨a, s, b⟩ => (s, a, b)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let μ' : FinDist (A × (S × B)) := ((FinDist.univUniform (α := S)).prod μ).map eSW
  have hμ'_marg : ∀ a : A, marginalProb μ' Prod.fst a = marginalProb μ Prod.fst a := by
    intro a
    unfold marginalProb μ' FinDist.map FinDist.prod FinDist.univUniform
    dsimp only [eSW, Equiv.coe_fn_mk]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS : ∑ x ∈ Finset.univ.filter (fun x : A × B => x.1 = a), μ.prob x =
        ∑ b : B, μ.prob (a, b) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hRHS, Finset.sum_eq_single a]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have hpt : ∀ (s : S) (b : B),
          (∑ x ∈ Finset.univ.filter (fun x : S × A × B => (x.2.1, x.1, x.2.2) = (a, s, b)),
            (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob x.2) =
          (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
        intro s b
        rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
        · simp
        · intro ⟨s', a', b'⟩ _ hne
          have : (a', s', b') ≠ (a, s, b) := by
            intro h; apply hne
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            dsimp only at h1 h2 h3; rw [h1, h2, h3]
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS]
    · intro a' _ ha'
      refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμ'_bad : μ'.event (fun p => ¬ Good p.1) ≤ δ := by
    have heq : μ'.event (fun p => ¬ Good p.1) = μ.event (fun p => ¬ Good p.1) := by
      unfold FinDist.event
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hG : Good a
      · simp [hG]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hL : ∑ p : S × B, μ'.prob (a, p) = marginalProb μ' Prod.fst a := by
          unfold marginalProb; symm
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hR : ∑ b : B, μ.prob (a, b) = marginalProb μ Prod.fst a := by
          unfold marginalProb
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, hμ'_marg a]
    rw [heq]; exact hbad
  have hμ'_good : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ' Prod.fst a),
      FinDist.tvd ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)))
        FinDist.univUniform ≤ ε_B := by
    intro a hG ha
    have ha' : 0 < marginalProb μ Prod.fst a := by rwa [← hμ'_marg a]
    have hdist_eq : (condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)) =
        strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB := by
      have hprob : ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2))).prob =
          (strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB).prob := by
        funext ⟨s, zb⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform condDist
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Finset.sum_eq_single s]
            · simp only [hμ'_marg a]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hExt : extB s b = zb
              · simp only [hExt, ↓reduceIte]
                have hμ'_pt : μ'.prob (a, s, b) = (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
                  unfold μ' FinDist.map FinDist.prod FinDist.univUniform
                  dsimp only [eSW, Equiv.coe_fn_mk]
                  rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
                  · simp
                  · intro ⟨s', a', b'⟩ _ hne
                    have : (a', s', b') ≠ (a, s, b) := by
                      intro h; apply hne
                      have h1 := congrArg Prod.fst h
                      have h2 := congrArg (fun p => p.2.1) h
                      have h3 := congrArg (fun p => p.2.2) h
                      dsimp only at h1 h2 h3; rw [h1, h2, h3]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hR_pt : (∑ x ∈ Finset.univ.filter (fun x : A × B => x.2 = b),
                    if x.1 = a then μ.prob x / marginalProb μ Prod.fst a else 0) =
                    μ.prob (a, b) / marginalProb μ Prod.fst a := by
                  rw [Finset.sum_filter, Finset.sum_eq_single (a, b)]
                  · simp
                  · intro ⟨a', b'⟩ _ hne
                    by_cases hb : b' = b
                    · subst hb; have ha : a' ≠ a := fun h => hne (by rw [h]); simp [ha]
                    · simp [hb]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hμ'_pt, hR_pt]; simp only [and_self, ↓reduceIte]; ring
              · simp [hExt]
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a' _ ha'; refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hfin : ∀ {x y : FinDist (S × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hprob
    rw [hdist_eq]; exact hB a hG ha'
  have hstep1 := tvd_joint_cond_le μ' (fun _ p => (p.1, extB p.1 p.2))
    (FinDist.univUniform (α := S × Z_B)) Good δ ε_B hεB hμ'_bad hμ'_good
  let post : A × (S × Z_B) → S × (Z_A × Z_B) := fun ⟨a, s, zb⟩ => (s, extA s a, zb)
  have hLHS_eq : (μ'.map (fun p => (p.1, p.2.1, extB p.2.1 p.2.2))).map post =
      strongExtDist μ (fun s p => (extA s p.1, extB s p.2)) := by
    unfold μ' strongExtDist
    rw [finDist_map_comp, finDist_map_comp]; rfl
  have h1 : FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      (((μ'.map Prod.fst).prod FinDist.univUniform).map post) ≤ δ + ε_B := by
    rw [← hLHS_eq]; exact (FinDist.tvd_map_le _ _ post).trans hstep1
  let reassoc : (S × Z_A) × Z_B ≃ S × (Z_A × Z_B) :=
    { toFun := fun ⟨⟨s, za⟩, zb⟩ => (s, za, zb)
      invFun := fun ⟨s, za, zb⟩ => ((s, za), zb)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hmid_eq : ((μ'.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post =
      ((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc := by
    have hmarg_dist : μ'.map Prod.fst = μ.map Prod.fst := by
      have hp : (μ'.map Prod.fst).prob = (μ.map Prod.fst).prob := funext hμ'_marg
      have hfin : ∀ {x y : FinDist A}, x.prob = y.prob → x = y := by intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hmarg_dist]
    have hprob : (((μ.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post).prob =
        (((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc).prob := by
      funext ⟨s, za, zb⟩
      unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
      dsimp only [post, reassoc, Equiv.coe_fn_mk]
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single za]
        · rw [Finset.sum_eq_single zb]
          · simp only [↓reduceIte]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_comm]
              rw [Finset.sum_eq_single zb]
              · rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  by_cases hza : extA s a = za
                  · simp only [hza, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
                    have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    have hZB : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    field_simp [hS, hZB]
                  · simp [hza]
                · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro zb' _ hzb'; refine Finset.sum_eq_zero (fun _ _ => by simp [hzb'])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro zb' _ hzb'; simp [hzb']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro za' _ hza'; refine Finset.sum_eq_zero (fun _ _ => by simp [hza'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {x y : FinDist (S × Z_A × Z_B)}, x.prob = y.prob → x = y := by
      intro x y h; cases x; cases y; congr
    exact hfin hprob
  have huniv_eq : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).map reassoc =
      FinDist.univUniform := by
    have hprod : (FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B)) =
        FinDist.univUniform := by
      have hp : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).prob =
          (FinDist.univUniform (α := (S × Z_A) × Z_B)).prob := by
        funext ⟨⟨s, za⟩, zb⟩
        unfold FinDist.prod FinDist.univUniform; dsimp only
        have hcard : (Fintype.card ((S × Z_A) × Z_B) : ℝ) =
            (Fintype.card (S × Z_A) : ℝ) * (Fintype.card Z_B : ℝ) := by
          rw [Fintype.card_prod, Nat.cast_mul]
        rw [hcard]
        have h1 : (Fintype.card (S × Z_A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h2 : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [h1, h2]
      have hfin : ∀ {x y : FinDist ((S × Z_A) × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hprod]
    exact map_univUniform_equiv reassoc
  have h2 : FinDist.tvd (((μ'.map Prod.fst).prod FinDist.univUniform).map post) FinDist.univUniform ≤ ε_A := by
    rw [hmid_eq, ← huniv_eq]
    calc
      FinDist.tvd (((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform).map reassoc)
          ((FinDist.univUniform.prod FinDist.univUniform).map reassoc)
        ≤ FinDist.tvd ((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform)
            (FinDist.univUniform.prod FinDist.univUniform) := FinDist.tvd_map_le _ _ reassoc
      _ ≤ FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform +
          FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ ε_A + 0 := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [hA, h0]
      _ = ε_A := add_zero _
  exact (FinDist.tvd_triangle _ _ _).trans (add_le_add h1 h2)
end MultiBlockSeedReuse
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section GUVGlueLemmas
theorem high_rate_split_block_source {W₁ W₂ : Type*}
    [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    (μ : FinDist (W₁ × W₂)) (M_inv θ : ℝ) (hθ : 0 < θ)
    (hμ : ∀ w, μ.prob w ≤ M_inv) :
    let Good : W₁ → Prop := fun w₁ => θ ≤ marginalProb μ Prod.fst w₁
    μ.event (fun w => ¬ Good w.1) ≤ (Fintype.card W₁ : ℝ) * θ ∧
    (∀ w₁ : W₁, (μ.map Prod.fst).prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv) ∧
    (∀ (w₁ : W₁), Good w₁ → ∀ (hw₁ : 0 < marginalProb μ Prod.fst w₁),
      ∀ w₂ : W₂, ((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ ≤ M_inv / θ) := by
  intro Good
  refine ⟨?_, marginal_minEntropy_of_prod μ M_inv hμ, ?_⟩
  · -- Bad-prefix event `= ∑ w₁ with ¬ Good w₁, marginalProb μ Prod.fst w₁ ≤ |W₁| * θ`
    have hev_eq : μ.event (fun w => ¬ Good w.1) =
        ∑ w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), marginalProb μ Prod.fst w₁ := by
      unfold FinDist.event marginalProb
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w₁ _ => ?_)
      by_cases hg : Good w₁
      · simp [hg]
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single w₁]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
    rw [hev_eq]
    calc ∑ w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), marginalProb μ Prod.fst w₁
        ≤ ∑ _w₁ ∈ Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁), θ := by
          refine Finset.sum_le_sum (fun w₁ hw₁ => ?_)
          have hlt : marginalProb μ Prod.fst w₁ < θ := not_le.mp (Finset.mem_filter.mp hw₁).2
          exact hlt.le
      _ = ((Finset.univ.filter (fun w₁ : W₁ => ¬ Good w₁)).card : ℝ) * θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card W₁ : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hθ.le
  · intro w₁ hgood hw₁ w₂
    have hprob_eq : ((condDist μ Prod.fst w₁ hw₁).map Prod.snd).prob w₂ =
        (condDist μ Prod.fst w₁ hw₁).prob (w₁, w₂) := by
      unfold FinDist.map condDist
      dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single w₁]
      · rw [Finset.sum_eq_single w₂]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero (fun b _ => ?_)
        by_cases hb : b = w₂ <;> simp [ha, hb]
      · simp
    rw [hprob_eq]
    unfold condDist
    dsimp only
    rw [if_pos rfl]
    exact div_le_div₀ (le_trans (μ.nonneg (w₁, w₂)) (hμ (w₁, w₂))) (hμ (w₁, w₂)) hθ hgood
theorem condenser_compose_strongExt_tvd
    {X S₁ S₂ Y Z : Type*}
    [Fintype X] [Fintype S₁] [Fintype S₂] [Fintype Y] [Fintype Z]
    [Nonempty S₁] [Nonempty S₂] [Nonempty Z]
    [DecidableEq X] [DecidableEq S₁] [DecidableEq S₂] [DecidableEq Y] [DecidableEq Z]
    (μ : FinDist X) (C : S₁ → X → Y) (Ext₂ : S₂ → Y → Z)
    (ρ' : FinDist (S₁ × Y)) (M_inv θ ε₁ ε₂ : ℝ) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (hρ'_ent : ∀ p : S₁ × Y, ρ'.prob p ≤ M_inv)
    (hρ'_tvd : FinDist.tvd
      (((FinDist.univUniform (α := S₁)).prod μ).map (fun p => (p.1, C p.1 p.2)))
      ρ' ≤ ε₁)
    (hExt₂ : ∀ ν : FinDist Y, (∀ y : Y, ν.prob y ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν Ext₂) FinDist.univUniform ≤ ε₂) :
    FinDist.tvd (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x)))
      FinDist.univUniform ≤ 2 * ε₁ + (Fintype.card S₁ : ℝ) * θ + ε₂ := by
  let eOut : (S₁ × S₂) × Z ≃ S₁ × (S₂ × Z) := Equiv.prodAssoc S₁ S₂ Z
  let ρ_C : FinDist (S₁ × Y) :=
    ((FinDist.univUniform (α := S₁)).prod μ).map (fun p => (p.1, C p.1 p.2))
  let lift : FinDist (S₁ × Y) → FinDist (S₁ × (S₂ × Z)) := fun ν =>
    (ν.prod (FinDist.univUniform (α := S₂))).map (fun p => (p.1.1, (p.2, Ext₂ p.2 p.1.2)))
  have hreal_eq : (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut =
      lift ρ_C := by
    have hprob : ∀ q : S₁ × (S₂ × Z),
        ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut).prob q =
        (lift ρ_C).prob q := by
      rintro ⟨s₁, s₂, z⟩
      have hLHS : ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut).prob
          (s₁, (s₂, z)) =
          ((1 : ℝ) / (Fintype.card S₁ : ℝ)) * ((1 : ℝ) / (Fintype.card S₂ : ℝ)) *
            ∑ x : X with Ext₂ s₂ (C s₁ x) = z, μ.prob x := by
        unfold FinDist.map
        dsimp only
        have hfilt : Finset.univ.filter (fun p : (S₁ × S₂) × Z => eOut p = (s₁, (s₂, z))) =
            {((s₁, s₂), z)} := by
          ext ⟨⟨a, b⟩, c⟩
          simp [eOut, Prod.mk.injEq]; tauto
        rw [hfilt, Finset.sum_singleton, strongExtDist_prob, Fintype.card_prod, Nat.cast_mul]
        ring
      have hRHS : (lift ρ_C).prob (s₁, (s₂, z)) =
          ((1 : ℝ) / (Fintype.card S₁ : ℝ)) * ((1 : ℝ) / (Fintype.card S₂ : ℝ)) *
            ∑ x : X with Ext₂ s₂ (C s₁ x) = z, μ.prob x := by
        unfold lift ρ_C FinDist.map FinDist.prod FinDist.univUniform
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s₁]
        · have hinner : ∀ y : Y,
              (∑ b : S₂, if (s₁, (b, Ext₂ b y)) = (s₁, (s₂, z)) then
                (∑ a : S₁, ∑ x : X, if (a, C a x) = (s₁, y) then
                  (1 / (Fintype.card S₁ : ℝ)) * μ.prob x else 0) *
                (1 / (Fintype.card S₂ : ℝ)) else 0) =
              if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X with C s₁ x = y, μ.prob x else 0 := by
            intro y
            rw [Finset.sum_eq_single s₂]
            · simp only [Prod.mk.injEq, true_and]
              by_cases hz : Ext₂ s₂ y = z
              · simp only [hz, ↓reduceIte]
                rw [Finset.sum_eq_single s₁]
                · simp only [true_and, ← Finset.sum_filter, ← Finset.mul_sum]
                  ring
                · intro a _ ha
                  exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
                · simp
              · simp [hz]
            · intro b _ hb; simp [hb]
            · simp
          simp_rw [Finset.sum_filter] at hinner
          have hstep : (∑ y : Y, ∑ b : S₂, if (s₁, (b, Ext₂ b y)) = (s₁, (s₂, z)) then
              (∑ p ∈ Finset.univ.filter (fun p : S₁ × X => (p.1, C p.1 p.2) = (s₁, y)),
                1 / (Fintype.card S₁ : ℝ) * μ.prob p.2) * (1 / (Fintype.card S₂ : ℝ)) else 0) =
              ∑ y : Y, if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hconv : (∑ p ∈ Finset.univ.filter (fun p : S₁ × X => (p.1, C p.1 p.2) = (s₁, y)),
                1 / (Fintype.card S₁ : ℝ) * μ.prob p.2) =
                ∑ a : S₁, ∑ x : X, if (a, C a x) = (s₁, y) then
                  1 / (Fintype.card S₁ : ℝ) * μ.prob x else 0 := by
              rw [Finset.sum_filter, Fintype.sum_prod_type]
            rw [hconv]
            exact hinner y
          rw [hstep]
          have hpull : (∑ y : Y, if Ext₂ s₂ y = z then
                ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                  ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0) =
              ((1 / (Fintype.card S₁ : ℝ)) * (1 / (Fintype.card S₂ : ℝ))) *
                ∑ y : Y, if Ext₂ s₂ y = z then ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
          rw [hpull]
          congr 1
          have hsum_y : (∑ y : Y, if Ext₂ s₂ y = z then
                ∑ x : X, if C s₁ x = y then μ.prob x else 0 else 0) =
              ∑ x : X, ∑ y : Y, if Ext₂ s₂ y = z then (if C s₁ x = y then μ.prob x else 0) else 0 := by
            calc _ = ∑ y : Y, ∑ x : X, if Ext₂ s₂ y = z then
                      (if C s₁ x = y then μ.prob x else 0) else 0 :=
                  Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
              _ = _ := Finset.sum_comm
          rw [hsum_y, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (C s₁ x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro a _ ha
          exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [ha]))
        · simp
      rw [hLHS, hRHS]
    cases h1 : (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut
    cases h2 : lift ρ_C
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  have hunif_eq : (FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut =
      (FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)) := by
    have hprob : ∀ q : S₁ × (S₂ × Z),
        ((FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut).prob q =
        ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))).prob q := by
      rintro ⟨s₁, s₂, z⟩
      unfold FinDist.map FinDist.prod FinDist.univUniform
      dsimp only
      have hfilt : Finset.univ.filter (fun p : (S₁ × S₂) × Z => eOut p = (s₁, (s₂, z))) =
          {((s₁, s₂), z)} := by
        ext ⟨⟨a, b⟩, c⟩; simp [eOut, Prod.mk.injEq]; tauto
      rw [hfilt, Finset.sum_singleton, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      ring
    cases h1 : (FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut
    cases h2 : (FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  have htvd_eOut : FinDist.tvd (strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x)))
        FinDist.univUniform =
      FinDist.tvd (lift ρ_C) ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) := by
    rw [← hreal_eq, ← hunif_eq]
    refine le_antisymm ?_ (tvd_map_le _ _ eOut)
    have hback := tvd_map_le
      ((strongExtDist μ (fun s : S₁ × S₂ => fun x => Ext₂ s.2 (C s.1 x))).map eOut)
      ((FinDist.univUniform (α := (S₁ × S₂) × Z)).map eOut) eOut.symm
    have hcancel : ∀ ν : FinDist ((S₁ × S₂) × Z), (ν.map eOut).map eOut.symm = ν := by
      intro ν
      have hprob : ∀ p, ((ν.map eOut).map eOut.symm).prob p = ν.prob p := by
        intro p
        unfold FinDist.map; dsimp only
        have h1 : Finset.univ.filter (fun q => eOut.symm q = p) = {eOut p} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eOut.apply_symm_apply], fun h => by rw [h, eOut.symm_apply_apply]⟩
        have h2 : Finset.univ.filter (fun p' => eOut p' = eOut p) = {p} := by
          ext p'; simp [eOut.injective.eq_iff]
        rw [h1, Finset.sum_singleton, h2, Finset.sum_singleton]
      cases hA : (ν.map eOut).map eOut.symm; cases hB : ν
      congr; funext p; have := hprob p; rwa [hA, hB] at this
    rwa [hcancel, hcancel] at hback
  have hstep1 : FinDist.tvd (lift ρ_C) (lift ρ') ≤ ε₁ := by
    refine (tvd_map_le (ρ_C.prod (FinDist.univUniform (α := S₂)))
      (ρ'.prod (FinDist.univUniform (α := S₂))) _).trans ?_
    have hprod_tvd : FinDist.tvd (ρ_C.prod (FinDist.univUniform (α := S₂)))
        (ρ'.prod (FinDist.univUniform (α := S₂))) = FinDist.tvd ρ_C ρ' := by
      unfold FinDist.tvd FinDist.prod FinDist.univUniform
      dsimp only
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hS2_pos : (0 : ℝ) < (Fintype.card S₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hpt : ∀ s₂ : S₂,
          |ρ_C.prob p * (1 / (Fintype.card S₂ : ℝ)) - ρ'.prob p * (1 / (Fintype.card S₂ : ℝ))| =
          (1 / (Fintype.card S₂ : ℝ)) * |ρ_C.prob p - ρ'.prob p| := by
        intro _; rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card S₂ : ℝ))]
        ring
      rw [Finset.sum_congr rfl (fun s₂ _ => hpt s₂), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hS2_pos.ne']
    rw [hprod_tvd]
    exact hρ'_tvd
  have hstep2 : FinDist.tvd (lift ρ')
      ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z))) ≤
      (Fintype.card S₁ : ℝ) * θ + ε₂ := by
    obtain ⟨hbad, _, hcond_ent⟩ := high_rate_split_block_source ρ' M_inv θ hθ hρ'_ent
    let eSwap : (S₁ × Y) × S₂ ≃ S₁ × (S₂ × Y) :=
      { toFun := fun p => (p.1.1, (p.2, p.1.2))
        invFun := fun q => ((q.1, q.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let μ' : FinDist (S₁ × (S₂ × Y)) := (ρ'.prod (FinDist.univUniform (α := S₂))).map eSwap
    have hμ'_map : μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2))) = lift ρ' := by
      have hprob : ∀ q : S₁ × (S₂ × Z),
          (μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2)))).prob q = (lift ρ').prob q := by
        rintro ⟨s₁, s₂, z⟩
        unfold μ' lift FinDist.map; dsimp only
        have hfilt : ∀ p : S₁ × (S₂ × Y),
            (Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = p)) = {eSwap.symm p} := by
          intro p; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eSwap.symm_apply_apply], fun h => by rw [h, eSwap.apply_symm_apply]⟩
        simp_rw [hfilt, Finset.sum_singleton]
        refine Finset.sum_bij (fun p _ => eSwap.symm p) ?_ ?_ ?_ ?_
        · intro ⟨a, b, y⟩ hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_univ _, hp.2⟩
        · intro _ _ _ _ h; exact eSwap.symm.injective h
        · intro ⟨⟨a, y⟩, b⟩ hq
          rw [Finset.mem_filter] at hq
          exact ⟨(a, (b, y)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
        · intro _ _; rfl
      cases h1 : μ'.map (fun p => (p.1, (p.2.1, Ext₂ p.2.1 p.2.2)))
      cases h2 : lift ρ'
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hμ'_fst : μ'.map Prod.fst = ρ'.map Prod.fst := by
      have hprob : ∀ s₁ : S₁, (μ'.map Prod.fst).prob s₁ = (ρ'.map Prod.fst).prob s₁ := by
        intro s₁
        unfold μ' FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        have hfilt : ∀ p : S₁ × (S₂ × Y),
            (Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = p)) = {eSwap.symm p} := by
          intro p; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eSwap.symm_apply_apply], fun h => by rw [h, eSwap.apply_symm_apply]⟩
        simp_rw [hfilt, Finset.sum_singleton]
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
        · simp only [↓reduceIte, Fintype.sum_prod_type, eSwap]
          rw [Finset.sum_comm, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hS2_pos : (0 : ℝ) < (Fintype.card S₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            simp only [Equiv.coe_fn_symm_mk]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hS2_pos.ne']
          · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
      cases h1 : μ'.map Prod.fst; cases h2 : ρ'.map Prod.fst
      congr; funext s₁; have := hprob s₁; rwa [h1, h2] at this
    rw [← hμ'_map, ← hμ'_fst]
    let Good : S₁ → Prop := fun s₁ => θ ≤ marginalProb ρ' Prod.fst s₁
    have hbad' : μ'.event (fun p => ¬ Good p.1) ≤ (Fintype.card S₁ : ℝ) * θ := by
      have heq : μ'.event (fun p => ¬ Good p.1) = ρ'.event (fun p => ¬ Good p.1) := by
        have h1 : μ'.event (fun p => ¬ Good p.1) = (μ'.map Prod.fst).event (fun s₁ => ¬ Good s₁) :=
          (FinDist.event_map μ' Prod.fst (fun s₁ => ¬ Good s₁)).symm
        have h2 : ρ'.event (fun p => ¬ Good p.1) = (ρ'.map Prod.fst).event (fun s₁ => ¬ Good s₁) :=
          (FinDist.event_map ρ' Prod.fst (fun s₁ => ¬ Good s₁)).symm
        rw [h1, h2, hμ'_fst]
      rw [heq]; exact hbad
    refine tvd_joint_cond_le μ' (fun _ p => (p.1, Ext₂ p.1 p.2)) FinDist.univUniform Good
      ((Fintype.card S₁ : ℝ) * θ) ε₂ hε₂ hbad' ?_
    intro s₁ hgood hs₁
    have hs₁' : 0 < marginalProb ρ' Prod.fst s₁ := by
      change 0 < (μ'.map Prod.fst).prob s₁ at hs₁
      rwa [hμ'_fst] at hs₁
    have hcond_eq : (condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2)) =
        strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂ := by
      have hprob : ∀ q : S₂ × Z,
          ((condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))).prob q =
          (strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂).prob q := by
        rintro ⟨s₂, z⟩
        rw [strongExtDist_prob]
        have hmarg_eq : marginalProb μ' Prod.fst s₁ = marginalProb ρ' Prod.fst s₁ := by
          change (μ'.map Prod.fst).prob s₁ = (ρ'.map Prod.fst).prob s₁; rw [hμ'_fst]
        unfold FinDist.map condDist
        dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
        · simp only [↓reduceIte, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single s₂]
          · simp only [Prod.mk.injEq, true_and]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hz : Ext₂ s₂ y = z
            · simp only [hz, ↓reduceIte]
              have hμ'_pt : μ'.prob (s₁, (s₂, y)) = ρ'.prob (s₁, y) * (1 / (Fintype.card S₂ : ℝ)) := by
                unfold μ' FinDist.map FinDist.prod FinDist.univUniform; dsimp only
                have hfilt : Finset.univ.filter (fun x : (S₁ × Y) × S₂ => eSwap x = (s₁, (s₂, y))) =
                    {((s₁, y), s₂)} := by
                  ext ⟨⟨a, b⟩, c⟩; simp [eSwap, Prod.mk.injEq]; tauto
                rw [hfilt, Finset.sum_singleton]
              have hcond_y : (∑ x ∈ Finset.univ.filter (fun x : S₁ × Y => x.2 = y),
                  if x.1 = s₁ then ρ'.prob x / marginalProb ρ' Prod.fst s₁ else 0) =
                  ρ'.prob (s₁, y) / marginalProb ρ' Prod.fst s₁ := by
                rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
                · rw [Finset.sum_eq_single y] <;> simp (config := { contextual := true })
                · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
                · simp
              rw [hμ'_pt, hmarg_eq, hcond_y]; ring
            · simp [hz]
          · intro b _ hb; exact Finset.sum_eq_zero (fun _ _ => by simp [hb])
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
        · simp
      cases h1 : (condDist μ' Prod.fst s₁ hs₁).map (fun p => (p.2.1, Ext₂ p.2.1 p.2.2))
      cases h2 : strongExtDist ((condDist ρ' Prod.fst s₁ hs₁').map Prod.snd) Ext₂
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    rw [hcond_eq]
    exact hExt₂ _ (hcond_ent s₁ hgood hs₁')
  have hstep3 : FinDist.tvd ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
      ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) ≤ ε₁ := by
    have hprod_tvd : FinDist.tvd ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
        ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z))) =
        FinDist.tvd (ρ'.map Prod.fst) FinDist.univUniform := by
      unfold FinDist.tvd FinDist.prod FinDist.univUniform; dsimp only
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      have hpos : (0 : ℝ) < (Fintype.card (S₂ × Z) : ℝ) := by
        rw [Fintype.card_prod]; exact Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      have hpt : ∀ q : S₂ × Z,
          |(ρ'.map Prod.fst).prob s₁ * (1 / (Fintype.card (S₂ × Z) : ℝ)) -
            1 / (Fintype.card S₁ : ℝ) * (1 / (Fintype.card (S₂ × Z) : ℝ))| =
          (1 / (Fintype.card (S₂ × Z) : ℝ)) *
            |(ρ'.map Prod.fst).prob s₁ - 1 / (Fintype.card S₁ : ℝ)| := by
        intro _; rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card (S₂ × Z) : ℝ))]
        ring
      rw [Finset.sum_congr rfl (fun s₂ _ => hpt s₂), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hpos.ne']
    have hρC_fst : ρ_C.map Prod.fst = FinDist.univUniform := by
      have hprob : ∀ s₁ : S₁, (ρ_C.map Prod.fst).prob s₁ = (FinDist.univUniform (α := S₁)).prob s₁ := by
        intro s₁
        unfold ρ_C FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        have hsum_y : (∑ p ∈ Finset.univ.filter (fun p : S₁ × Y => p.1 = s₁),
            ∑ q ∈ Finset.univ.filter (fun q : S₁ × X => (q.1, C q.1 q.2) = p),
              1 / (Fintype.card S₁ : ℝ) * μ.prob q.2) =
            ∑ x : X, 1 / (Fintype.card S₁ : ℝ) * μ.prob x := by
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
          · simp only [↓reduceIte]
            have hrew : ∀ y : Y,
                (∑ q ∈ Finset.univ.filter (fun q : S₁ × X => (q.1, C q.1 q.2) = (s₁, y)),
                  1 / (Fintype.card S₁ : ℝ) * μ.prob q.2) =
                ∑ x : X, if C s₁ x = y then 1 / (Fintype.card S₁ : ℝ) * μ.prob x else 0 := by
              intro y
              rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
              · simp
              · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
              · simp
            simp_rw [hrew]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_eq_single (C s₁ x)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · simp
          · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha])
          · simp
        rw [hsum_y, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
      cases h1 : ρ_C.map Prod.fst; cases h2 : (FinDist.univUniform (α := S₁))
      congr; funext s₁; have := hprob s₁; rwa [h1, h2] at this
    rw [hprod_tvd, ← hρC_fst, FinDist.tvd_symm]
    exact (tvd_map_le ρ_C ρ' Prod.fst).trans hρ'_tvd
  rw [htvd_eOut]
  have htri1 := FinDist.tvd_triangle (lift ρ_C) (lift ρ')
    ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)))
  have htri2 := FinDist.tvd_triangle (lift ρ')
    ((ρ'.map Prod.fst).prod (FinDist.univUniform (α := S₂ × Z)))
    ((FinDist.univUniform (α := S₁)).prod (FinDist.univUniform (α := S₂ × Z)))
  linarith
theorem split_block_seed_reuse_tvd {W₁ W₂ S Z₁ Z₂ : Type*}
    [Fintype W₁] [Fintype W₂] [Fintype S] [Fintype Z₁] [Fintype Z₂]
    [Nonempty S] [Nonempty Z₁] [Nonempty Z₂]
    [DecidableEq W₁] [DecidableEq W₂] [DecidableEq S] [DecidableEq Z₁] [DecidableEq Z₂]
    (μ : FinDist (W₁ × W₂)) (M_inv θ ε₁ ε₂ : ℝ) (hθ : 0 < θ) (hε₂ : 0 ≤ ε₂)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (ext₁ : S → W₁ → Z₁) (ext₂ : S → W₂ → Z₂)
    (hExt₁ : ∀ ν : FinDist W₁, (∀ w₁, ν.prob w₁ ≤ (Fintype.card W₂ : ℝ) * M_inv) →
      FinDist.tvd (strongExtDist ν ext₁) FinDist.univUniform ≤ ε₁)
    (hExt₂ : ∀ ν : FinDist W₂, (∀ w₂, ν.prob w₂ ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν ext₂) FinDist.univUniform ≤ ε₂) :
    FinDist.tvd (strongExtDist μ (fun s p => (ext₁ s p.1, ext₂ s p.2)))
      FinDist.univUniform ≤ (Fintype.card W₁ : ℝ) * θ + ε₂ + ε₁ := by
  obtain ⟨hbad, hmarg, hcond⟩ := high_rate_split_block_source μ M_inv θ hθ hμ
  exact seed_reuse_step_tvd μ ext₁ ext₂ (fun w₁ => θ ≤ marginalProb μ Prod.fst w₁)
    ((Fintype.card W₁ : ℝ) * θ) ε₁ ε₂ hε₂ hbad
    (fun w₁ hg hw₁ => hExt₂ _ (hcond w₁ hg hw₁))
    (hExt₁ _ hmarg)
end GUVGlueLemmas
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section IteratedSeedReuse
theorem iterated_seed_reuse_tvd {W S Z : Type*}
    [Fintype W] [Nonempty W] [DecidableEq W]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : ℕ) (μ : FinDist (Fin L → W)) (M_inv δ_step ε : ℝ)
    (hδ_pos : 0 < δ_step) (hε : 0 ≤ ε)
    (hM_nn : 0 ≤ M_inv)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (ext : S → W → Z)
    (hExt : ∀ ν : FinDist W,
      (∀ x : W, ν.prob x ≤ ((Fintype.card W : ℝ) ^ (L - 1)) * M_inv / δ_step) →
      FinDist.tvd (strongExtDist ν ext) FinDist.univUniform ≤ ε) :
    FinDist.tvd (strongExtDist μ (fun s w j => ext s (w j)))
      FinDist.univUniform ≤ (L : ℝ) * (δ_step + ε) := by
  induction L generalizing M_inv with
  | zero =>
    have hprob : ∀ p : S × (Fin 0 → Z),
        (strongExtDist μ (fun s w j => ext s (w j))).prob p =
          (FinDist.univUniform (α := S × (Fin 0 → Z))).prob p := by
      rintro ⟨s, f⟩
      rw [strongExtDist_prob]
      have hall : Finset.univ.filter (fun w : Fin 0 → W => (fun j : Fin 0 => ext s (w j)) = f) =
          Finset.univ := by
        ext w; simp [Subsingleton.elim _ f]
      rw [hall, μ.sum_eq_one, mul_one]
      unfold FinDist.univUniform; dsimp only
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one]
    unfold FinDist.tvd
    simp [hprob]
  | succ k ih =>
    let eW : (Fin (k + 1) → W) ≃ (Fin k → W) × W :=
      { toFun := fun w => (Fin.init w, w (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => W) p.1 p.2
        left_inv := fun w => Fin.snoc_init_self w
        right_inv := fun ⟨v, x⟩ => Prod.ext (Fin.init_snoc (α := fun _ => W) x v) (Fin.snoc_last (α := fun _ => W) x v) }
    let eZ : (Fin k → Z) × Z ≃ (Fin (k + 1) → Z) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Z) p.1 p.2
        invFun := fun z => (Fin.init z, z (Fin.last k))
        left_inv := fun ⟨v, x⟩ => Prod.ext (Fin.init_snoc (α := fun _ => Z) x v) (Fin.snoc_last (α := fun _ => Z) x v)
        right_inv := fun z => Fin.snoc_init_self z }
    let μ' : FinDist ((Fin k → W) × W) := μ.map eW
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hμ'_le : ∀ p : (Fin k → W) × W, μ'.prob p ≤ M_inv := by
      intro p
      have hprob : μ'.prob p = μ.prob (eW.symm p) := by
        unfold μ' FinDist.map; dsimp only
        have hfilt : Finset.univ.filter (fun w => eW w = p) = {eW.symm p} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eW.symm_apply_apply], fun h => by rw [h, eW.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton]
      rw [hprob]; exact hμ _
    let cardK : ℝ := (Fintype.card (Fin k → W) : ℝ)
    have hcardK_eq : cardK = (Fintype.card W : ℝ) ^ k := by
      simp [cardK, Fintype.card_fin]
    have hcardK_pos : 0 < cardK := by rw [hcardK_eq]; positivity
    let θ : ℝ := δ_step / cardK
    have hθ_pos : 0 < θ := div_pos hδ_pos hcardK_pos
    have hstep := split_block_seed_reuse_tvd μ' M_inv θ ((k : ℝ) * (δ_step + ε)) ε hθ_pos hε hμ'_le
      (fun s (v : Fin k → W) j => ext s (v j)) ext
      (fun ν hν => by
        by_cases hk0 : k = 0
        · subst hk0
          have hprob : ∀ p : S × (Fin 0 → Z),
              (strongExtDist ν (fun s w j => ext s (w j))).prob p =
                (FinDist.univUniform (α := S × (Fin 0 → Z))).prob p := by
            rintro ⟨s, f⟩
            rw [strongExtDist_prob]
            have hall : Finset.univ.filter (fun w : Fin 0 → W => (fun j : Fin 0 => ext s (w j)) = f) =
                Finset.univ := by ext w; simp [Subsingleton.elim _ f]
            rw [hall, ν.sum_eq_one, mul_one]
            unfold FinDist.univUniform; dsimp only
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one]
          unfold FinDist.tvd; simp [hprob]
        · exact ih ν ((Fintype.card W : ℝ) * M_inv) (mul_nonneg hW_pos.le hM_nn) hν
            (fun ν' hν' => hExt ν' (fun x => (hν' x).trans (by
              have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
              have hpow : (Fintype.card W : ℝ) ^ (k - 1) * ((Fintype.card W : ℝ) * M_inv) =
                  (Fintype.card W : ℝ) ^ k * M_inv := by
                calc (Fintype.card W : ℝ) ^ (k - 1) * ((Fintype.card W : ℝ) * M_inv)
                    = ((Fintype.card W : ℝ) ^ (k - 1) * (Fintype.card W : ℝ)) * M_inv := by ring
                  _ = (Fintype.card W : ℝ) ^ k * M_inv := by rw [← pow_succ, hk1]
              rw [hpow]; simp))))
      (fun ν hν => hExt ν (fun x => (hν x).trans (by
        have heq : M_inv / θ = ((Fintype.card W : ℝ) ^ k) * M_inv / δ_step := by
          unfold θ; rw [hcardK_eq]; field_simp [hδ_pos.ne']
        rw [heq]; simp)))
    let eOut : S × ((Fin k → Z) × Z) ≃ S × (Fin (k + 1) → Z) :=
      Equiv.prodCongr (Equiv.refl S) eZ
    have hmap_real : (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut =
        strongExtDist μ (fun s w j => ext s (w j)) := by
      have hprob : ∀ q : S × (Fin (k + 1) → Z),
          ((strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut).prob q =
          (strongExtDist μ (fun s w j => ext s (w j))).prob q := by
        rintro ⟨s, f⟩
        unfold FinDist.map; dsimp only
        have hfilt : Finset.univ.filter (fun p : S × ((Fin k → Z) × Z) => eOut p = (s, f)) =
            {(s, eZ.symm f)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by
              have := congrArg eOut.symm h
              rw [eOut.symm_apply_apply] at this
              exact this,
            fun h => by rw [h]; simp [eOut]⟩
        rw [hfilt, Finset.sum_singleton, strongExtDist_prob, strongExtDist_prob]
        congr 1
        refine Finset.sum_bij (fun p _ => eW.symm p) ?_ ?_ ?_ ?_
        · intro ⟨v, x⟩ hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          funext j
          have h1 := congrArg Prod.fst hp.2
          have h2 := congrArg Prod.snd hp.2
          dsimp only [eZ] at h1 h2
          refine Fin.lastCases ?_ ?_ j
          · simp only [eW, Equiv.coe_fn_symm_mk, Fin.snoc_last]; exact h2
          · intro i
            simp only [eW, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
            exact congrFun h1 i
        · intro _ _ _ _ h; exact eW.symm.injective h
        · intro w hw
          rw [Finset.mem_filter] at hw
          refine ⟨eW w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eW.symm_apply_apply w⟩
          apply Prod.ext
          · funext i; dsimp only [eW, eZ, Fin.init]; exact congrFun hw.2 i.castSucc
          · dsimp only [eW, eZ]; exact congrFun hw.2 (Fin.last k)
        · intro p _
          unfold μ' FinDist.map; dsimp only
          have hfilt2 : Finset.univ.filter (fun w => eW w = p) = {eW.symm p} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => by rw [← h, eW.symm_apply_apply], fun h => by rw [h, eW.apply_symm_apply]⟩
          rw [hfilt2, Finset.sum_singleton]
      cases h1 : (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut
      cases h2 : strongExtDist μ (fun s w j => ext s (w j))
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hmap_unif : (FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut =
        FinDist.univUniform := by
      have hprob : ∀ q : S × (Fin (k + 1) → Z),
          ((FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut).prob q =
          (FinDist.univUniform (α := S × (Fin (k + 1) → Z))).prob q := by
        intro q
        unfold FinDist.map FinDist.univUniform; dsimp only
        have hfilt : Finset.univ.filter (fun p => eOut p = q) = {eOut.symm q} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, eOut.symm_apply_apply], fun h => by rw [h, eOut.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton, Fintype.card_congr eOut]
      cases h1 : (FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut
      cases h2 : (FinDist.univUniform (α := S × (Fin (k + 1) → Z)))
      congr; funext q; have := hprob q; rwa [h1, h2] at this
    have hθ_mul : (Fintype.card (Fin k → W) : ℝ) * θ = δ_step := by
      unfold θ cardK; field_simp [hcardK_pos.ne']
    calc FinDist.tvd (strongExtDist μ (fun s w j => ext s (w j))) FinDist.univUniform
        = FinDist.tvd ((strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2))).map eOut)
            ((FinDist.univUniform (α := S × ((Fin k → Z) × Z))).map eOut) := by
          rw [hmap_real, hmap_unif]
      _ ≤ FinDist.tvd (strongExtDist μ' (fun s p => (fun j => ext s (p.1 j), ext s p.2)))
            FinDist.univUniform := tvd_map_le _ _ eOut
      _ ≤ (Fintype.card (Fin k → W) : ℝ) * θ + ε + (k : ℝ) * (δ_step + ε) := hstep
      _ = ((k + 1 : ℕ) : ℝ) * (δ_step + ε) := by rw [hθ_mul, Nat.cast_add, Nat.cast_one]; ring
theorem guv_block_amp_step_tvd {W₁ W₂ S₀ S₁ Z : Type*}
    [Fintype W₁] [Nonempty W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    [Fintype S₀] [Nonempty S₀] [DecidableEq S₀]
    [Fintype S₁] [Nonempty S₁] [DecidableEq S₁]
    [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : ℕ) (μ : FinDist ((Fin L → W₁) × W₂)) (M_inv θ δ₁ ε₁ ε₂ : ℝ)
    (hθ : 0 < θ) (hδ₁ : 0 < δ₁) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hM_nn : 0 ≤ M_inv)
    (hμ : ∀ w, μ.prob w ≤ M_inv)
    (Ext₂ : S₀ → W₂ → S₁) (Ext₁ : S₁ → W₁ → Z)
    (hExt₂ : ∀ ν : FinDist W₂, (∀ w₂, ν.prob w₂ ≤ M_inv / θ) →
      FinDist.tvd (strongExtDist ν Ext₂) FinDist.univUniform ≤ ε₂)
    (hExt₁ : ∀ ν : FinDist W₁,
      (∀ x : W₁, ν.prob x ≤ ((Fintype.card W₁ : ℝ) ^ (L - 1)) * ((Fintype.card W₂ : ℝ) * M_inv) / δ₁) →
      FinDist.tvd (strongExtDist ν Ext₁) FinDist.univUniform ≤ ε₁) :
    let compExt : S₀ → (Fin L → W₁) × W₂ → S₁ × (Fin L → Z) :=
      fun s₀ w => let s₁ := Ext₂ s₀ w.2; (s₁, fun j => Ext₁ s₁ (w.1 j))
    FinDist.tvd (strongExtDist μ compExt) FinDist.univUniform ≤
      (Fintype.card (Fin L → W₁) : ℝ) * θ + ε₂ + (L : ℝ) * (δ₁ + ε₁) := by
  obtain ⟨hbad, hmarg, hcond⟩ := high_rate_split_block_source μ M_inv θ hθ hμ
  have h1 : FinDist.tvd (strongExtDist (μ.map Prod.fst) (fun s₁ w₁ j => Ext₁ s₁ (w₁ j)))
      FinDist.univUniform ≤ (L : ℝ) * (δ₁ + ε₁) :=
    iterated_seed_reuse_tvd L (μ.map Prod.fst) ((Fintype.card W₂ : ℝ) * M_inv) δ₁ ε₁
      hδ₁ hε₁ (mul_nonneg (Nat.cast_nonneg _) hM_nn) hmarg Ext₁ hExt₁
  exact block_source_strongExt_comp μ Ext₂ (fun s₁ w₁ j => Ext₁ s₁ (w₁ j))
    (fun w₁ => θ ≤ marginalProb μ Prod.fst w₁)
    ((Fintype.card (Fin L → W₁) : ℝ) * θ) ((L : ℝ) * (δ₁ + ε₁)) ε₂ hε₂ hbad
    (fun w₁ hg hw₁ => hExt₂ _ (hcond w₁ hg hw₁)) h1
end IteratedSeedReuse
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section GUVTower
abbrev BinFieldSeed (k : ℕ) := BinField k × (BinField k × BinField k)
lemma binFieldSeed_card (k : ℕ) :
    Fintype.card (BinFieldSeed k) = 2 ^ (6 * 3 ^ k) := by
  simp only [BinFieldSeed, Fintype.card_prod, binField_card]
  rw [← pow_add, ← pow_add]
  congr 1; ring
noncomputable def seedStepEquiv (k : ℕ) :
    (Fin 18 → Fin (3 ^ k) → ZMod 2) ≃ BinFieldSeed (k + 1) :=
  explicitSeedStepEquiv k
abbrev TowerBlock (k₀ T j : ℕ) := Fin (3 ^ (T - j)) → BinField (k₀ + j)
lemma towerBlock_card (k₀ T j : ℕ) (hj : j ≤ T) :
    Fintype.card (TowerBlock k₀ T j) = 2 ^ (2 * 3 ^ (k₀ + T)) := by
  simp only [TowerBlock, Fintype.card_fun, Fintype.card_fin, binField_card]
  rw [← pow_mul]
  congr 1
  have h1 : 3 ^ (k₀ + j) * 3 ^ (T - j) = 3 ^ (k₀ + T) := by
    rw [← pow_add]; congr 1; omega
  calc 2 * 3 ^ (k₀ + j) * 3 ^ (T - j) = 2 * (3 ^ (k₀ + j) * 3 ^ (T - j)) := by ring
    _ = 2 * 3 ^ (k₀ + T) := by rw [h1]
def TowerInput (k₀ T : ℕ) : ℕ → Type
  | 0 => Fin 18 → TowerBlock k₀ T 0
  | t + 1 => (Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t
noncomputable instance instFintypeTowerInput (k₀ T : ℕ) : (t : ℕ) → Fintype (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      haveI := instFintypeTowerInput k₀ T t
      infer_instance
noncomputable instance instDecidableEqTowerInput (k₀ T : ℕ) :
    (t : ℕ) → DecidableEq (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      haveI := instDecidableEqTowerInput k₀ T t
      infer_instance
instance instNonemptyTowerInput (k₀ T : ℕ) : (t : ℕ) → Nonempty (TowerInput k₀ T t)
  | 0 => by unfold TowerInput; infer_instance
  | t + 1 => by
      unfold TowerInput
      have := instNonemptyTowerInput k₀ T t
      infer_instance
lemma towerInput_card (k₀ T : ℕ) :
    ∀ t ≤ T, Fintype.card (TowerInput k₀ T t) = (2 ^ (2 * 3 ^ (k₀ + T))) ^ (18 * (t + 1))
  | 0, h0 => by
      change Fintype.card (Fin 18 → TowerBlock k₀ T 0) = _
      rw [Fintype.card_fun, Fintype.card_fin, towerBlock_card k₀ T 0 h0]
  | t + 1, ht => by
      change Fintype.card ((Fin 18 → TowerBlock k₀ T (t + 1)) × TowerInput k₀ T t) = _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        towerBlock_card k₀ T (t + 1) ht, towerInput_card k₀ T t (Nat.le_of_succ_le ht),
        ← pow_add]
      congr 1; ring
lemma three_pow_le_two_mul_three_pow (k : ℕ) : 3 ^ k ≤ 2 * 3 ^ k := by omega
noncomputable def towerBlockExt (k₀ T j : ℕ) :
    BinFieldSeed (k₀ + j) → TowerBlock k₀ T j → (Fin (3 ^ (k₀ + j)) → ZMod 2) :=
  let hpos : 0 < 3 ^ (T - j) := Nat.pow_pos (by decide)
  let e : TowerBlock k₀ T j ≃ (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hpos).symm) (Equiv.refl _)
  fun s x =>
    fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
      (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)) s (e x)
theorem towerBlockExt_tvd (k₀ T j : ℕ) (ν : FinDist (TowerBlock k₀ T j)) (P_max : ℝ)
    (hP_pos : 0 < P_max) (hν : ∀ x, ν.prob x ≤ P_max) :
    FinDist.tvd (strongExtDist ν (towerBlockExt k₀ T j)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
          (P_max + ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) := by
  let hpos : 0 < 3 ^ (T - j) := Nat.pow_pos (by decide)
  let e : TowerBlock k₀ T j ≃ (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hpos).symm) (Equiv.refl _)
  let ν' : FinDist (Fin ((3 ^ (T - j) - 1) + 1) → BinField (k₀ + j)) := ν.map e
  have hν'_prob : ∀ y, ν'.prob y = ν.prob (e.symm y) := by
    intro y
    unfold ν' FinDist.map; dsimp only
    have hfilt : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
    rw [hfilt, Finset.sum_singleton]
  have hmin : ν'.HasMinEntropy (-Real.logb 2 P_max) := by
    intro y
    rw [hν'_prob, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hP_pos]
    exact hν _
  have hstrong : strongExtDist ν (towerBlockExt k₀ T j) =
      strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
        (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _))) := by
    have hprob : ∀ p, (strongExtDist ν (towerBlockExt k₀ T j)).prob p =
        (strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
          (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)))).prob p := by
      rintro ⟨s, z⟩
      rw [strongExtDist_prob, strongExtDist_prob]
      congr 1
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
        unfold towerBlockExt; dsimp only [e]; rw [Equiv.apply_symm_apply]; exact hy.2
      · intro x _; rw [hν'_prob, e.symm_apply_apply]
    cases h1 : strongExtDist ν (towerBlockExt k₀ T j)
    cases h2 : strongExtDist ν' (fieldTruncPolyAffineExt (d := 3 ^ (T - j) - 1)
      (binFieldTrunc (k₀ + j) (3 ^ (k₀ + j)) (three_pow_le_two_mul_three_pow _)))
    congr; funext p; have := hprob p; rwa [h1, h2] at this
  rw [hstrong]
  have hmain := binFieldTruncExt_strongExt (k₀ + j) (3 ^ (k₀ + j)) (3 ^ (T - j) - 1)
    (three_pow_le_two_mul_three_pow _) ν' (-Real.logb 2 P_max) hmin
  rwa [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hP_pos] at hmain
end GUVTower
end Erdos78CZ16
end
section
open scoped BigOperators
open Finset
namespace Erdos78CZ16
section BinaryWrappers
noncomputable def explicitTowerBlockEquiv (k₀ T j : ℕ) (hj : j ≤ T) :
    Fin (2 ^ (2 * 3 ^ (k₀ + T))) ≃ TowerBlock k₀ T j :=
  (finPow2Cast (by
    have hpow : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * 3 ^ (k₀ + T) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by rw [hpow]
      _ = 3 ^ (T - j) * (2 * 3 ^ (k₀ + j)) := by ring)).trans
    (finPow2BinFieldVecEquiv (k₀ + j) (3 ^ (T - j)))
noncomputable def binSeedEquiv (k_F k₀ : ℕ) :
    Fin (2 ^ (2 * 3 ^ k_F + 6 * 3 ^ k₀)) ≃ BinField k_F × BinFieldSeed k₀ :=
  (finPow2ProdEquiv (2 * 3 ^ k_F) (6 * 3 ^ k₀)).trans
    (Equiv.prodCongr (natToBinFieldEquiv k_F) (explicitBinFieldSeedEquiv k₀))
noncomputable def binInputEquiv (k_F r : ℕ) :
    Fin (2 ^ (2 * 3 ^ (k_F + r))) ≃ (Fin (3 ^ r) → BinField k_F) :=
  (finPow2Cast (by rw [pow_add]; ring)).trans (finPow2BinFieldVecEquiv k_F (3 ^ r))
def binTruncProj (W_full W_out : ℕ) : Fin (2 ^ W_full) → Fin (2 ^ W_out) :=
  fun x => ⟨x.val % 2 ^ W_out, Nat.mod_lt _ (by positivity)⟩
lemma binTruncProj_map_univUniform (W_full W_out : ℕ) (hW : W_out ≤ W_full) :
    (FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out) =
      FinDist.univUniform := by
  have hprob : ∀ y : Fin (2 ^ W_out),
      ((FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out)).prob y =
      (FinDist.univUniform (α := Fin (2 ^ W_out))).prob y := by
    intro y
    unfold FinDist.map FinDist.univUniform; dsimp only
    have hpow_eq : 2 ^ W_full = 2 ^ W_out * 2 ^ (W_full - W_out) := by
      rw [← pow_add, Nat.add_sub_of_le hW]
    have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ W_full) => binTruncProj W_full W_out x = y)).card =
        2 ^ (W_full - W_out) := by
      have himg : Finset.univ.filter (fun x : Fin (2 ^ W_full) => binTruncProj W_full W_out x = y) =
          Finset.univ.image (fun q : Fin (2 ^ (W_full - W_out)) =>
            ⟨q.val * 2 ^ W_out + y.val, by
              have h1 : q.val + 1 ≤ 2 ^ (W_full - W_out) := q.isLt
              calc q.val * 2 ^ W_out + y.val
                  < q.val * 2 ^ W_out + 2 ^ W_out := Nat.add_lt_add_left y.isLt _
                _ = (q.val + 1) * 2 ^ W_out := by ring
                _ ≤ 2 ^ (W_full - W_out) * 2 ^ W_out := Nat.mul_le_mul_right _ h1
                _ = 2 ^ W_full := by rw [mul_comm, hpow_eq]⟩) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, binTruncProj]
        constructor
        · intro hmod
          have hmv : x.val % 2 ^ W_out = y.val := congrArg Fin.val hmod
          have hqlt : x.val / 2 ^ W_out < 2 ^ (W_full - W_out) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            rw [mul_comm, ← hpow_eq]; exact x.isLt
          refine ⟨⟨x.val / 2 ^ W_out, hqlt⟩, ?_⟩
          apply Fin.ext; dsimp only
          have hdm := Nat.div_add_mod x.val (2 ^ W_out)
          rw [hmv, mul_comm] at hdm; exact hdm
        · rintro ⟨q, rfl⟩
          apply Fin.ext; dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro q₁ q₂ hEq
        have hv : q₁.val * 2 ^ W_out + y.val = q₂.val * 2 ^ W_out + y.val := congrArg Fin.val hEq
        have hpos : 0 < 2 ^ W_out := by positivity
        have hmul : q₁.val * 2 ^ W_out = q₂.val * 2 ^ W_out := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hmul)
    rw [Finset.sum_const, hfilt, nsmul_eq_mul, Fintype.card_fin, Fintype.card_fin, hpow_eq]
    have h1 : ((2 ^ W_out : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 ^ (W_full - W_out) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]
  cases h1 : (FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out)
  cases h2 : (FinDist.univUniform (α := Fin (2 ^ W_out)))
  congr; funext y; have := hprob y; rwa [h1, h2] at this
end BinaryWrappers
end Erdos78CZ16
end
section
namespace Erdos78CZ16
lemma pow_clog_three_le (x : ℕ) (hx : 1 ≤ x) : 3 ^ Nat.clog 3 x ≤ 3 * x := by
  by_cases hx1 : x ≤ 1
  · have h1 : x = 1 := by omega
    subst h1; simp
  · have hpos : 0 < Nat.clog 3 x := Nat.clog_pos (by decide : 1 < 3) (by omega)
    have hlt : 3 ^ (Nat.clog 3 x - 1) < x := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hge
      omega
    have hpow : 3 ^ Nat.clog 3 x = 3 * 3 ^ (Nat.clog 3 x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega
end Erdos78CZ16
end
section
namespace Erdos78CZ16
open Polynomial
variable {F : Type} [Field F]
lemma rem64 (E f : F[X]) :
    AdjoinRoot.mk E (f %ₘ E) = AdjoinRoot.mk E f := by
  have h := congrArg (AdjoinRoot.mk E) (modByMonic_add_div f E)
  simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using h
noncomputable def squares64 (E f : F[X]) : ℕ → F[X]
  | 0 => f %ₘ E
  | n+1 => ((squares64 E f n)^2) %ₘ E
theorem squares64_eq (E f : F[X]) (hE : E.Monic) (n : ℕ) :
    squares64 E f n = (f^(2^n)) %ₘ E := by
  induction n with
  | zero => simp [squares64]
  | succ n ih =>
    rw [squares64,ih,pow_succ 2 n,pow_mul]
    apply modByMonic_eq_of_dvd_sub hE
    rw [← AdjoinRoot.mk_eq_mk,map_pow,map_pow,rem64]
theorem pv64 (E f : F[X]) (hE : E.Monic) (d j : ℕ) :
    pvPoly E (2^d) f j = squares64 E f (d*j) := by
  rw [squares64_eq E f hE,pvPoly,pow_mul]
theorem width64 (k r : ℕ) (f : (BinField k)[X]) :
    (f %ₘ binFieldBinomial k r).natDegree < 3^r := by
  have h := degree_modByMonic_lt f (binFieldBinomial_monic k r)
  by_cases hz : f %ₘ binFieldBinomial k r = 0
  · rw [hz,natDegree_zero]; positivity
  rw [degree_eq_natDegree hz,degree_eq_natDegree (binFieldBinomial_monic k r).ne_zero,
    binFieldBinomial_natDegree] at h
  exact_mod_cast h
theorem eval64 (k r d m : ℕ) (f : (BinField k)[X]) (x : BinField k) (j : Fin m) :
    (pvEval (binFieldBinomial k r) (2^d) m f x).2 j =
    ∑ l ∈ Finset.range (3^r),
      (squares64 (binFieldBinomial k r) f (d*j.val)).coeff l * x^l := by
  simp only [pvEval,pv64 _ _ (binFieldBinomial_monic k r)]
  apply eval_eq_sum_range'
  rw [squares64_eq _ _ (binFieldBinomial_monic k r)]
  exact width64 k r _
end Erdos78CZ16
end
section
namespace Erdos78CZ16
open Polynomial
def slot65 {D : ℕ} (j : Fin D) : Fin D :=
  ⟨if 2*j.val < D then 2*j.val else 2*j.val-D,by split <;> omega⟩
theorem perm65 (D : ℕ) (ho : Odd D) : Function.Bijective (@slot65 D) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  obtain ⟨n,hn⟩ := ho
  have e := congrArg Fin.val h
  simp only [slot65] at e
  apply Fin.ext
  split_ifs at e <;> omega
variable {F : Type} [Field F] [CharP F 2]
noncomputable def scatter65 {D : ℕ} (g : F) (c : Fin D → F) (j : Fin D) :=
  if 2*j.val < D then c j ^ 2 else c j ^ 2 * g
theorem square65 {D : ℕ} (g : F) (c : Fin D → F) (hD : 0 < D) :
    ((∑ j : Fin D, C (c j) * X ^ j.val)^2) %ₘ (X^D-C g) =
    ∑ j : Fin D, C (scatter65 g c j) * X ^ (slot65 j).val := by
  let E := X^D-C g
  let A := AdjoinRoot.mk E
  have hE : E.Monic := monic_X_pow_sub_C g hD.ne'
  have ha : A X ^ D = A (C g) := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_sub]
    exact AdjoinRoot.mk_self
  let q := ∑ j : Fin D, C (scatter65 g c j) * X ^ (slot65 j).val
  have hq : q.degree < E.degree := by
    rw [degree_eq_natDegree hE.ne_zero]
    unfold E
    rw [natDegree_X_pow_sub_C]
    unfold q
    generalize (Finset.univ : Finset (Fin D)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sum_insert h]
      exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast (slot65 j).isLt)) ih)
  have hs : (∑ j : Fin D, C (c j) * X ^ j.val)^2 =
      ∑ j : Fin D, (C (c j) * X ^ j.val)^2 := by
    generalize (Finset.univ : Finset (Fin D)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,add_pow_char,ih]
  rw [hs]
  refine (modByMonic_eq_of_dvd_sub (p₂:=q) hE ?_).trans ((modByMonic_eq_self_iff hE).mpr hq)
  rw [← AdjoinRoot.mk_eq_mk]
  change A _ = A q
  unfold q
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [slot65,scatter65,map_mul,map_pow,mul_pow,← pow_mul]
  split
  · rw [Nat.mul_comm j.val 2,map_pow C,map_pow A]
  · rename_i h
    rw [map_mul,map_mul,map_pow C,map_pow A,Nat.mul_comm j.val 2,
      show 2*j.val = D+(2*j.val-D) by omega,pow_add,ha]
    rw [Nat.add_sub_cancel_left,mul_assoc]
end Erdos78CZ16
end
section
namespace Erdos78CZ16
open Polynomial
noncomputable def slots66 (r : ℕ) : Fin (3^r) ≃ Fin (3^r) :=
  Equiv.ofBijective slot65 (perm65 _ (Odd.pow (by decide : Odd 3)))
noncomputable def array66 (k r : ℕ) (c : Fin (3^r) → BinField k) :
    ℕ → Fin (3^r) → BinField k
  | 0 => c
  | n+1 => fun j => scatter65 (binFieldGen k) (array66 k r c n) ((slots66 r).symm j)
theorem write66 (k r : ℕ) (c : Fin (3^r) → BinField k) (n : ℕ) (j : Fin (3^r)) :
    array66 k r c (n+1) (slot65 j) = scatter65 (binFieldGen k) (array66 k r c n) j := by
  change array66 k r c (n+1) (slots66 r j) = _
  simp only [array66,Equiv.symm_apply_apply]
theorem array66_eq (k r : ℕ) (c : Fin (3^r) → BinField k) (n : ℕ) :
    squares64 (binFieldBinomial k r) (∑ j, C (c j)*X^j.val) n =
      ∑ j, C (array66 k r c n j)*X^j.val := by
  induction n with
  | zero =>
    rw [squares64,array66]
    apply (modByMonic_eq_self_iff (binFieldBinomial_monic k r)).mpr
    rw [degree_eq_natDegree (binFieldBinomial_monic k r).ne_zero,binFieldBinomial_natDegree]
    generalize (Finset.univ : Finset (Fin (3^r))) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,degree_zero]; exact WithBot.bot_lt_coe _
    | @insert j s h ih =>
      rw [Finset.sum_insert h]
      exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast j.isLt)) ih)
  | succ n ih =>
    let : CharP (BinField k) 2 := CharP.of_ringHom_of_ne_zero
      (Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k})) 2 (by decide)
    rw [squares64,ih,binFieldBinomial,square65 _ _ (by positivity)]
    refine Fintype.sum_equiv (slots66 r) _ _ ?_
    intro j
    change _ = C (array66 k r c (n+1) (slot65 j))*X^(slot65 j).val
    rw [write66]
theorem coordinate66 (k r d m : ℕ) (c : Fin (3^r) → BinField k) (x : BinField k) (j : Fin m) :
    (pvEval (binFieldBinomial k r) (2^d) m (∑ l, C (c l)*X^l.val) x).2 j =
      ∑ l, array66 k r c (d*j.val) l * x^l.val := by
  simp only [pvEval,pv64 _ _ (binFieldBinomial_monic k r),array66_eq,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
end Erdos78CZ16
end
section
namespace OMA.LeafB.Majority
open scoped Classical
noncomputable def seedHits {α Seed Ω : Type*} [Fintype Seed]
    (E : α → Seed → Ω) (T : Finset Ω) (x : α) : Nat :=
  (Finset.univ.filter fun y => E x y ∈ T).card
def FlatSeededExtractor {α Seed Ω : Type*} [Fintype Seed] [Fintype Ω]
    (E : α → Seed → Ω) (K : Nat) (ε : ℝ) : Prop :=
  ∀ P : Finset α, K ≤ P.card → ∀ T : Finset Ω,
    |(∑ x ∈ P, (seedHits E T x : ℝ)) * Fintype.card Ω -
      (P.card : ℝ) * Fintype.card Seed * T.card| ≤
        ε * P.card * Fintype.card Seed * Fintype.card Ω
def wrap (w y : ℕ) : Fin (2^w) := ⟨y % 2^w, Nat.mod_lt _ (by positivity)⟩
abbrev seedSize (C w : ℕ) := 2 ^ (C * Nat.clog 2 w)
abbrev Query := ℕ × ℕ × ℕ
namespace Poly
variable (p : ℕ)
abbrev rawSize (C k w : ℕ) := seedSize C w / ((w^p)^2*k)
end Poly
end OMA.LeafB.Majority
end
section
namespace OMA.LeafB.Majority.Poly
open Erdos78CZ16
open scoped Classical
theorem flat_of_strong {β Seed₂ : Type} [Fintype β] [DecidableEq β]
    [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq Seed₂]
    {M K : ℕ} [NeZero M] {ε : ℝ} (Ext : Fin M → β → Seed₂) (pos : 0 < K)
    (strong : ∀ B : Finset β, ∀ hB : B.Nonempty, K ≤ B.card →
      FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε) :
    FlatSeededExtractor (fun x r => Ext r x) K ε := by
  intro B hK Bad₂
  have hB := Finset.card_pos.mp (pos.trans_le hK)
  have hExt := strong B hB hK
  let μB := FinDist.uniform B hB
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_eq : ∑ r : Fin M, μB.event (fun y => Ext r y ∈ Bad₂) =
      (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) := by
    unfold FinDist.event
    have hprob : ∀ r : Fin M,
        ∑ y ∈ Finset.univ.filter (fun y => Ext r y ∈ Bad₂), μB.prob y =
        (M : ℝ) * ∑ s ∈ Bad₂, (strongExtDist μB Ext).prob (r, s) := by
      intro r
      have h1 : ∀ s : Seed₂, (strongExtDist μB Ext).prob (r, s) =
          ((1 : ℝ) / M) * ∑ y ∈ Finset.univ.filter (fun y => Ext r y = s), μB.prob y := by
        intro s
        rw [strongExtDist_prob, Fintype.card_fin]
      simp_rw [h1, ← Finset.mul_sum]
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hy => ⟨Ext r y, hy, rfl⟩, fun ⟨s, hs, hEq⟩ => hEq ▸ hs⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    simp_rw [hprob, ← Finset.mul_sum]
    congr 1
    have hprod : Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) =
        (Finset.univ : Finset (Fin M)) ×ˢ Bad₂ := by
      ext ⟨r, s⟩; simp
    rw [hprod, Finset.sum_product]
  have hunif_ev : (FinDist.univUniform (α := Fin M × Seed₂)).event (fun p => p.2 ∈ Bad₂) =
      (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) := by
    unfold FinDist.event FinDist.univUniform
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hfilt : (Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).card =
        M * Bad₂.card := by
      have hprod : Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) =
          (Finset.univ : Finset (Fin M)) ×ˢ Bad₂ := by
        ext ⟨r, s⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hfilt, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
    have hS_pos : (0 : ℝ) < (Fintype.card Seed₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hM_pos.ne', hS_pos.ne']
  have habs := (FinDist.abs_event_sub_le_tvd (strongExtDist μB Ext) FinDist.univUniform
    (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).trans hExt
  rw [hunif_ev] at habs
  have hc : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hs : (0:ℝ) < Fintype.card Seed₂ := by exact_mod_cast Fintype.card_pos
  have hz : (∑ r : Fin M, μB.event (fun y => Ext r y ∈ Bad₂)) =
      (∑ x ∈ B, (seedHits (fun x r => Ext r x) Bad₂ x : ℝ)) / B.card := by
    simp only [FinDist.event, μB, FinDist.uniform, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_div]
    symm
    apply Finset.sum_congr_of_eq_on_inter
    all_goals simp
    · intro a ha; simp [ha]
    · intro a ha; simp [ha, seedHits, ← Finset.sum_filter, div_eq_mul_inv]
  rw [hz] at hsum_eq
  rw [Fintype.card_fin]
  have he := (div_eq_iff hc.ne').mp hsum_eq
  rw [he]
  have ht := mul_le_mul_of_nonneg_right habs
    (show 0 ≤ (B.card:ℝ) * M * Fintype.card Seed₂ by positivity)
  rw [← abs_of_pos (show 0 < (B.card:ℝ) * M * Fintype.card Seed₂ by positivity),
    ← abs_mul] at ht
  rw [abs_of_pos (show 0 < (B.card:ℝ) * M * Fintype.card Seed₂ by positivity)] at ht
  convert ht using 1 <;> try rfl
  all_goals first | ring1 | (apply congrArg abs; field_simp)
end OMA.LeafB.Majority.Poly
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
variable {X R S W V Z U : Type}
 [Fintype X] [Fintype R] [Fintype S] [Fintype W] [Fintype V] [Fintype Z] [Fintype U]
 [Nonempty R] [Nonempty S] [Nonempty W] [Nonempty V] [Nonempty Z] [Nonempty U]
 [DecidableEq X] [DecidableEq R] [DecidableEq S] [DecidableEq W] [DecidableEq V]
 [DecidableEq Z] [DecidableEq U] {L : ℕ}
abbrev Blocks (W V : Type) (L : ℕ) := (Fin 2 → W) × (Fin L → V)
def doubleOut (condense : R → X → Blocks W V L) (gen : S → V → Z)
    (child : (Fin L → Z) → W → U) (s : R × S) (x : X) :
    (Fin L → Z) × (Fin 2 → U) :=
  let y := condense s.1 x
  let u := fun i => gen s.2 (y.2 i)
  (u,fun j => child u (y.1 j))
theorem double_bound (μ : FinDist X)
    (condense : R → X → Blocks W V L) (gen : S → V → Z)
    (child : (Fin L → Z) → W → U) (ρ : FinDist (R × Blocks W V L))
    {M θ τ δ ε e g : ℝ} (hM : 0 ≤ M) (hθ : 0 < θ) (hτ : 0 < τ) (hδ : 0 < δ)
    (he : 0 ≤ e) (hg : 0 ≤ g)
    (cap : ∀ p, ρ.prob p ≤ M)
    (close : FinDist.tvd
      (((FinDist.univUniform (α := R)).prod μ).map (fun p => (p.1, condense p.1 p.2)))
      ρ ≤ ε)
    (generator : ∀ ν : FinDist V, (∀ x, ν.prob x ≤
      (Fintype.card V : ℝ)^(L-1) * (M / θ / τ) / δ) →
      FinDist.tvd (strongExtDist ν gen) FinDist.univUniform ≤ g)
    (recCall : ∀ ν : FinDist W, (∀ x, ν.prob x ≤
      (Fintype.card W : ℝ) * ((Fintype.card (Fin L → V) : ℝ) * (M / θ)) / δ) →
      FinDist.tvd (strongExtDist ν child) FinDist.univUniform ≤ e) :
    FinDist.tvd (strongExtDist μ (doubleOut condense gen child)) FinDist.univUniform ≤
      2*ε + (Fintype.card R : ℝ)*θ +
        ((Fintype.card (Fin 2 → W) : ℝ)*τ + L*(δ+g) + 2*(δ+e)) := by
  let supply : S → (Fin L → V) → (Fin L → Z) := fun s v i => gen s (v i)
  let stage : S → Blocks W V L → (Fin L → Z) × (Fin 2 → U) :=
    fun s y => (supply s y.2,fun j => child (supply s y.2) (y.1 j))
  refine condenser_compose_strongExt_tvd μ condense stage ρ M θ ε _ hθ
    (by positivity) cap close ?_
  intro ν hν
  have hh := guv_block_amp_step_tvd 2 ν (M/θ) τ δ e (L*(δ+g))
    hτ hδ he (by positivity) (by positivity) hν supply child
    (fun η hη => iterated_seed_reuse_tvd L η (M/θ/τ) δ g hδ hg
      (by positivity) hη gen generator)
    (by simpa using recCall)
  simpa only [Nat.cast_ofNat] using hh
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
open scoped Classical
theorem weighted_list {X F Y : Type} [Fintype X] [Fintype F] [Fintype Y]
    [Nonempty F] [DecidableEq F] [DecidableEq Y]
    (μ : FinDist X) (C : F → X → Y) {K t H : ℕ} {p : ℝ}
    (pos : 1 ≤ K) (room : K ≤ Fintype.card (F × Y))
    (hp : 0 ≤ p) (cap : ∀ x, μ.prob x ≤ p)
    (listBound : ∀ T : Finset (F × Y), T.card < K →
      (Finset.univ.filter fun x => t ≤
        (Finset.univ.filter fun r => (r,C r x) ∈ T).card).card ≤ H) :
    ∃ ρ : FinDist (F × Y), (∀ y, ρ.prob y ≤ 1/(K:ℝ)) ∧
      FinDist.tvd (((FinDist.univUniform (α := F)).prod μ).map
        (fun a => (a.1,C a.1 a.2))) ρ ≤ H*p + (t:ℝ)/Fintype.card F := by
  apply exists_minEntropy_close_of_heavy_bound _ _ _ pos room
  intro T hT
  let hits := fun x => (Finset.univ.filter fun r => (r,C r x) ∈ T).card
  let B := Finset.univ.filter fun x => t ≤ hits x
  have hs : B.card ≤ H := listBound T hT
  have hf : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [FinDist.event_map]
  unfold FinDist.event FinDist.prod FinDist.univUniform
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ x, ((if x ∈ B then p else 0) + (t:ℝ)/Fintype.card F * μ.prob x) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (hits x : ℝ) * (1 / Fintype.card F * μ.prob x) ≤ _
      rw [← mul_assoc, mul_one_div]
      by_cases hx : x ∈ B
      · rw [if_pos hx]
        have h : (hits x : ℝ) / Fintype.card F ≤ 1 :=
          (div_le_one hf).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))
        exact ((mul_le_of_le_one_left (μ.nonneg x) h).trans (cap x)).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (μ.nonneg x)))
      · rw [if_neg hx,zero_add]
        have ht : hits x ≤ t := (lt_of_not_ge fun h =>
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).le
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hf.le) (μ.nonneg x)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_eq_one, mul_one,
        ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hp) le_rfl
variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype X] [Fintype Y] [DecidableEq Y] {n D m h t : ℕ}
noncomputable def pvBlocks (E : Polynomial F) (h : ℕ)
    (pad : X ↪ (Fin n → F)) (split : (Fin m → F) ≃ Y) (r : F) (x : X) : Y :=
  split (pvEval E h m (∑ j, Polynomial.C (pad x j) * Polynomial.X ^ j.val) r).2
theorem weighted_pv (E : Polynomial F) (mon : E.Monic) (irr : Irreducible E)
    (deg : E.natDegree = n) (hD : 0 < D) (hn : D ≤ n) (hh : 0 < h)
    (ht : D + m * (h - 1) * n ≤ t) (room : D*h^m ≤ Fintype.card (F × Y))
    (pad : X ↪ (Fin n → F)) (split : (Fin m → F) ≃ Y)
    (μ : FinDist X) {p : ℝ} (hp : 0 ≤ p) (cap : ∀ x, μ.prob x ≤ p) :
    ∃ ρ : FinDist (F × Y), (∀ y, ρ.prob y ≤ 1/((D*h^m:ℕ):ℝ)) ∧
      FinDist.tvd (((FinDist.univUniform (α := F)).prod μ).map
        (fun a => (a.1,pvBlocks E h pad split a.1 a.2))) ρ ≤
          ((h^m:ℕ):ℝ)*p + (t:ℝ)/Fintype.card F := by
  apply weighted_list μ (pvBlocks E h pad split) (Nat.mul_pos hD (pow_pos hh _)) room hp cap
  intro T hT
  let e := Equiv.prodCongr (Equiv.refl F) split
  let R := T.image e.symm
  have small : R.card < D*h^m := lt_of_le_of_lt Finset.card_image_le hT
  apply le_trans _ (pv_list_size_bound E mon irr deg hD hn hh ht R small)
  rw [← Finset.card_image_of_injective _ pad.injective]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply (Finset.mem_filter.mp hx).2.trans
  apply Finset.card_le_card
  intro r hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨_,(Finset.mem_filter.mp hr).2,?_⟩
  simp [e, pvBlocks, pvEval]
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
open scoped Classical
abbrev Outside (k : ℕ) := BinField k × BinFieldSeed k
abbrev Inside (k : ℕ) := Fin 8 → Fin (3^k) → ZMod 2
lemma exact_width (k : ℕ) :
    Fintype.card (Outside k) = 2^(8*3^k) ∧
    Fintype.card (Inside k) = 2^(8*3^k) := by
  constructor
  · rw [Fintype.card_prod, binField_card, binFieldSeed_card, ← pow_add]
    congr 1; ring
  · simp only [Inside,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
    rw [mul_comm (3^k)]
variable {X W U : Type} [Fintype X] [Fintype W] [Fintype U] [Nonempty W] [Nonempty U]
  [DecidableEq X] [DecidableEq W] [DecidableEq U]
set_option maxHeartbeats 600000 in
theorem pv_double {n D m h t k T : ℕ}
    (E : Polynomial (BinField k)) (mon : E.Monic) (irr : Irreducible E)
    (deg : E.natDegree = n) (hD : 0 < D) (hn : D ≤ n) (hh : 0 < h)
    (ht : D + m * (h - 1) * n ≤ t)
    (room : D*h^m ≤ Fintype.card (BinField k × Blocks W (TowerBlock k T 0) 8))
    (pad : X ↪ (Fin n → BinField k))
    (split : (Fin m → BinField k) ≃ Blocks W (TowerBlock k T 0) 8)
    (μ : FinDist X) {p : ℝ} (hp : 0 ≤ p) (cap : ∀ x, μ.prob x ≤ p)
    (child : Inside k → W → U)
    {θ τ δ e P g : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (hδ : 0 < δ)
    (he : 0 ≤ e) (hg : 0 ≤ g) (hP : 0 < P)
    (small : (Fintype.card (TowerBlock k T 0) : ℝ)^7 *
      (1 / ((D*h^m:ℕ):ℝ) / θ / τ) / δ ≤ P)
    (hash : (1/2:ℝ) * Real.sqrt ((2:ℝ)^(3^k) *
      (P + ((3^T-1 : ℕ) : ℝ) / (2:ℝ)^(2*3^k))) ≤ g)
    (recCall : ∀ ν : FinDist W, (∀ x, ν.prob x ≤
      (Fintype.card W : ℝ) * ((Fintype.card (Fin 8 → TowerBlock k T 0) : ℝ) *
      (1 / ((D*h^m:ℕ):ℝ) / θ)) / δ) →
      FinDist.tvd (strongExtDist ν child) FinDist.univUniform ≤ e) :
    FinDist.tvd (strongExtDist μ
      (doubleOut (pvBlocks E h pad split) (towerBlockExt k T 0) child))
      FinDist.univUniform ≤
        2*(((h^m:ℕ):ℝ)*p + (t:ℝ)/Fintype.card (BinField k)) +
        (Fintype.card (BinField k) : ℝ)*θ +
        ((Fintype.card (Fin 2 → W) : ℝ)*τ + 8*(δ+g) + 2*(δ+e)) := by
  obtain ⟨ρ,hρ,hclose⟩ := weighted_pv E mon irr deg hD hn hh ht room pad split μ hp cap
  have supply : ∀ ν : FinDist (TowerBlock k T 0), (∀ x, ν.prob x ≤
      (Fintype.card (TowerBlock k T 0) : ℝ)^7 * (1 / ((D*h^m:ℕ):ℝ) / θ / τ) / δ) →
      FinDist.tvd (strongExtDist ν (towerBlockExt k T 0)) FinDist.univUniform ≤ g := by
    intro ν hν
    apply (towerBlockExt_tvd k T 0 ν P hP (fun x => (hν x).trans small)).trans
    simpa only [Nat.add_zero,Nat.sub_zero] using hash
  have r := double_bound μ (pvBlocks E h pad split) (towerBlockExt k T 0) child ρ
    (by positivity : 0 ≤ 1 / ((D*h^m:ℕ):ℝ)) hθ hτ hδ he hg hρ hclose supply recCall
  simpa only [Nat.cast_ofNat] using r
noncomputable def reseed (k : ℕ) : Inside k ≃ Outside k :=
  ((finPow2VecEquiv 8 (3^k)).trans (Equiv.arrowCongr (Equiv.refl _) (natToBitsEquiv _))).symm.trans
    ((finPow2Cast (by ring)).trans (binSeedEquiv k k))
noncomputable def splitPV (k T : ℕ) :
    (Fin (24 * 3^T) → BinField k) ≃
      Blocks (Fin 8 → TowerBlock k T 0) (TowerBlock k T 0) 8 :=
  let e := (finPow2VecEquiv 8 (2*3^(k+T))).trans
    (Equiv.arrowCongr (Equiv.refl _) (explicitTowerBlockEquiv k T 0 (Nat.zero_le _)))
  (finPow2BinFieldVecEquiv k (24 * 3^T)).symm.trans
    ((finPow2Cast (by rw [pow_add]; ring)).trans
      ((finPow2ProdEquiv (2*(8*(2*3^(k+T)))) (8*(2*3^(k+T)))).trans
        (Equiv.prodCongr ((finPow2VecEquiv 2 _).trans (Equiv.arrowCongr (Equiv.refl _) e)) e)))
omit [DecidableEq X] in
theorem reindex_seed {S R : Type} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (e : R ≃ S) (μ : FinDist X) (f : S → X → U) :
    FinDist.tvd (strongExtDist μ (fun r x => f (e r) x)) FinDist.univUniform =
      FinDist.tvd (strongExtDist μ f) FinDist.univUniform := by
  unfold FinDist.tvd
  congr 1
  apply Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl U))
  rintro ⟨r,u⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, strongExtDist_prob,
    FinDist.univUniform, Fintype.card_prod, Fintype.card_congr e]
theorem bit_budget {b l d : ℕ} (hl : 0 < l) (hb : 256*l ≤ b) (hd : 9 ≤ d) :
    let entropy := 24*d*(2*b-4*l)
    (46*d*b + 2*b + 6*l + (b+4*l) ≤ entropy) ∧
    (32*d*b + 2*b + 4*l + 12*d*b ≤ entropy) ∧
    (24*(d/9)*(2*b-4*l) + 2*l ≤ 12*d*b) ∧
    (24*(d/9) ≤ 8*d) := by
  dsimp only
  have h : 4*l ≤ 2*b := by omega
  have h1 := Nat.mul_le_mul_left d hb
  have h2 := Nat.mul_le_mul_right b hd
  have h3 := Nat.mul_le_mul_right l hd
  have h4 := Nat.mul_le_mul_right b (Nat.div_mul_le_self d 9)
  rw [Nat.mul_sub]
  have h5 : 24*(d/9)*(2*b-4*l) ≤ 24*(d/9)*(2*b) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h)]
    linarith
  · rw [Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h)]
    linarith
  · linarith
  · omega
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
noncomputable def tiny (n : ℕ) : ℝ := 1 / 2^n
def ent (b l d : ℕ) := 24*d*(2*b-4*l)
def radix (b l : ℕ) := 2^(2*b-4*l)
lemma tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity
lemma tiny_shift {a b c : ℕ} (h : a+c ≤ b) :
    (2:ℝ)^a * tiny b ≤ tiny c := by
  unfold tiny
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h
lemma div_tiny (z : ℝ) (a : ℕ) : z / tiny a = z * 2^a := by
  unfold tiny; field_simp
lemma supplier_budget {b l d : ℕ} (hl : 0 < l) (hb : 256*l ≤ b) (hd : 9 ≤ d) :
    ((2:ℝ)^(2*d*b))^7 * (tiny (ent b l d) / tiny (2*b+2*l) /
      tiny (32*d*b+2*l)) / tiny (2*l) ≤ tiny (b+4*l) := by
  rw [div_tiny, div_tiny, div_tiny, ← pow_mul]
  convert tiny_shift (bit_budget hl hb hd).1 using 1
  unfold ent
  rw [show 46*d*b+2*b+6*l = 2*d*b*7+(2*b+2*l)+(32*d*b+2*l)+2*l by ring]
  simp only [pow_add]
  ring
lemma child_budget {b l d : ℕ} (hl : 0 < l) (hb : 256*l ≤ b) (hd : 9 ≤ d) :
    (2:ℝ)^(16*d*b) * (2^(16*d*b) * (tiny (ent b l d) / tiny (2*b+2*l))) /
      tiny (2*l) ≤ tiny (ent b l (d/9)+2*l) := by
  rw [div_tiny, div_tiny]
  obtain ⟨_,h1,h2,_⟩ := bit_budget hl hb hd
  have h := (Nat.add_le_add_left h2 (32*d*b + 2*b + 4*l)).trans h1
  convert tiny_shift h using 1
  unfold ent
  rw [show 32*d*b+2*b+4*l = 16*d*b+16*d*b+(2*b+2*l)+2*l by ring]
  simp only [pow_add]
  ring
  rfl
lemma hash_budget {b l d : ℕ} (hb : 256*l ≤ b) (hd : d ≤ 2^l) :
    (1/2:ℝ) * Real.sqrt ((2:ℝ)^b *
      (tiny (b+4*l) + ((d-1:ℕ):ℝ) / 2^(2*b))) ≤ tiny (2*l) := by
  have h1 := tiny_shift (le_refl (b+4*l))
  have h2 : (2:ℝ)^b * (((d-1:ℕ):ℝ) / 2^(2*b)) ≤ tiny (4*l) := by
    rw [← mul_div_assoc]
    apply le_trans _ (tiny_shift (a:=b+l) (b:=2*b) (c:=4*l) (by omega))
    unfold tiny
    rw [pow_add, mul_one_div]
    gcongr
    exact_mod_cast (Nat.sub_le d 1).trans hd
  have he : tiny (4*l) = tiny (2*l)^2 := by
    unfold tiny
    rw [div_pow, ← pow_mul, show 2*l*2=4*l by ring, one_pow]
  rw [mul_add, show (1/2:ℝ)*Real.sqrt _ = Real.sqrt _ / 2 by ring, div_le_iff₀ (by norm_num)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (tiny_pos _).le (by norm_num)
  · rw [he] at h1 h2
    nlinarith
def hit (b l d n : ℕ) := 1 + 24*d*(radix b l-1)*n
lemma hit_bound {b l d n : ℕ} (hb : 256*l ≤ b) (hn : 24*d*n+1 ≤ 2^(2*l)) :
    hit b l d n * 2^(2*l) ≤ 2^(2*b) := by
  have hh : 1 ≤ radix b l := Nat.one_le_iff_ne_zero.mpr (by unfold radix; positivity)
  have hi : hit b l d n ≤ radix b l * (24*d*n+1) := by
    unfold hit
    have H := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (24*d) (Nat.sub_le (radix b l) 1))
    linarith
  calc
    _ ≤ (radix b l * 2^(2*l)) * 2^(2*l) :=
      Nat.mul_le_mul_right _ (hi.trans (Nat.mul_le_mul_left _ hn))
    _ = _ := by unfold radix; rw [← pow_add,← pow_add]; congr 1; omega
lemma cancel_tiny (a b : ℕ) : (2:ℝ)^a * tiny (a+b) = tiny b := by
  unfold tiny; rw [pow_add]; field_simp
lemma full_error {b l d n : ℕ} (hb : 256*l ≤ b) (hn : 24*d*n+1 ≤ 2^(2*l)) (e : ℝ) :
    2*((↑(radix b l ^ (24*d) : ℕ):ℝ)*tiny (ent b l d+2*l) +
      (hit b l d n:ℝ)/2^(2*b)) + 2^(2*b)*tiny (2*b+2*l) +
      (2^(32*d*b)*tiny (32*d*b+2*l) + 8*(tiny (2*l)+tiny (2*l)) +
      2*(tiny (2*l)+e)) ≤ 24*tiny (2*l)+2*e := by
  have hh : (hit b l d n:ℝ)/2^(2*b) ≤ tiny (2*l) := by
    unfold tiny
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hit_bound hb hn
  have he : (↑(radix b l ^ (24*d) : ℕ):ℝ) = 2^ent b l d := by
    unfold radix ent; push_cast; rw [← pow_mul, mul_comm (2*b-4*l)]
  rw [he,cancel_tiny,cancel_tiny,cancel_tiny]
  linarith
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
open scoped Classical
abbrev Branch (k T : ℕ) := Fin 8 → TowerBlock k T 0
lemma block_card (k T : ℕ) : Fintype.card (TowerBlock k T 0) = 2^(2*3^T*3^k) := by
  rw [towerBlock_card k T 0 (by omega),pow_add]; congr 1; ring
lemma branch_card (k T : ℕ) : Fintype.card (Branch k T) = 2^(16*3^T*3^k) := by
  rw [Fintype.card_fun,Fintype.card_fin,block_card,← pow_mul]; congr 1; ring
lemma pair_card (k T : ℕ) : Fintype.card (Fin 2 → Branch k T) = 2^(32*3^T*3^k) := by
  rw [Fintype.card_fun,Fintype.card_fin,branch_card,← pow_mul]; congr 1; ring
variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] [Nonempty U]
    {k T r : ℕ}
noncomputable def layer (l : ℕ) (pad : X ↪ (Fin (3^r) → BinField k))
    (child : Outside k → Branch k T → U) :=
  doubleOut (pvBlocks (binFieldBinomial k r) (radix (3^k) l) pad (splitPV k T))
    (towerBlockExt k T 0) (fun z => child (reseed k z))
set_option maxHeartbeats 800000 in
theorem layer_bound {l : ℕ} (hl : 0 < l) (hb : 256*l ≤ 3^k) (hd : 9 ≤ 3^T)
    (hn : 24*3^T*3^r+1 ≤ 2^(2*l)) (hs : 3^T ≤ 2^l)
    (pad : X ↪ (Fin (3^r) → BinField k))
    (child : Outside k → Branch k T → U)
    {e : ℝ} (he : 0 ≤ e)
    (recCall : ∀ ν : FinDist (Branch k T), (∀ x, ν.prob x ≤ tiny (ent (3^k) l (3^T/9)+2*l)) →
      FinDist.tvd (strongExtDist ν child) FinDist.univUniform ≤ e)
    (μ : FinDist X) (cap : ∀ x, μ.prob x ≤ tiny (ent (3^k) l (3^T)+2*l)) :
    FinDist.tvd (strongExtDist μ (layer l pad child)) FinDist.univUniform ≤
      24*tiny (2*l)+2*e := by
  have room : 1 * radix (3^k) l ^ (24*3^T) ≤
      Fintype.card (BinField k × Blocks (Branch k T) (TowerBlock k T 0) 8) := by
    rw [one_mul,Fintype.card_prod,← Fintype.card_congr (splitPV k T),
      Fintype.card_fun,Fintype.card_fin,binField_card]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) _
  have eq : 1 / ((1*radix (3^k) l ^ (24*3^T) : ℕ):ℝ) = tiny (ent (3^k) l (3^T)) := by
    unfold radix ent tiny; push_cast; rw [one_mul, ← pow_mul, mul_comm (2*3^k-4*l)]
  have H := pv_double (binFieldBinomial k r) (binFieldBinomial_monic k r)
    (binFieldBinomial_irreducible k r) (binFieldBinomial_natDegree k r)
    (by decide : 0 < 1) (Nat.one_le_pow _ _ (by decide)) (by unfold radix; positivity)
    (le_refl (hit (3^k) l (3^T) (3^r))) room pad (splitPV k T)
    μ (tiny_pos _).le cap (fun z => child (reseed k z))
    (tiny_pos (2*3^k+2*l)) (tiny_pos (32*3^T*3^k+2*l)) (tiny_pos (2*l))
    he (tiny_pos (2*l)).le (tiny_pos (3^k+4*l))
    (by rw [eq,block_card]; push_cast; exact supplier_budget hl hb hd)
    (hash_budget hb hs)
    (by
      intro ν hν
      rw [show (fun z => child (reseed k z)) = (fun z x => child (reseed k z) x) from rfl,
        reindex_seed]
      apply recCall
      intro x
      apply (hν x).trans
      rw [eq,branch_card]
      push_cast
      exact child_budget hl hb hd)
  apply H.trans
  rw [binField_card,pair_card]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using full_error hb hn e
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16
open scoped Classical
theorem out_equiv {X S Y Z : Type} [Fintype X] [Fintype S] [Fintype Y] [Fintype Z]
    [Nonempty S] [Nonempty Y] [Nonempty Z] [DecidableEq S] [DecidableEq Y] [DecidableEq Z]
    (μ : FinDist X) (f : S → X → Y) (e : Y ≃ Z) :
    FinDist.tvd (strongExtDist μ (fun s x => e (f s x))) FinDist.univUniform =
      FinDist.tvd (strongExtDist μ f) FinDist.univUniform := by
  unfold FinDist.tvd
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl S) e)
  rintro ⟨s,y⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, strongExtDist_prob,
    FinDist.univUniform, Fintype.card_prod, Fintype.card_congr e,e.injective.eq_iff]
noncomputable def branchPad (k T : ℕ) :
    Branch k T ↪ (Fin (3^(T+2)) → BinField k) :=
  let e := (finPow2VecEquiv 8 (2*3^(k+T))).trans
    (Equiv.arrowCongr (Equiv.refl _) (explicitTowerBlockEquiv k T 0 (Nat.zero_le _)))
  e.symm.toEmbedding.trans ((Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 8*(2*3^(k+T)) ≤ 2*3^(k+(T+2)) by
      rw [← Nat.add_assoc,pow_add _ _ 2]; norm_num; omega))).trans
    (binInputEquiv k (T+2)).toEmbedding)
def width (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 8*3^k + 2*width k n
noncomputable def encode (k n : ℕ) :
    (Inside k × (Fin 2 → Fin (2^width k n))) ≃ Fin (2^width k (n+1)) :=
  let e := (finPow2VecEquiv 8 (3^k)).trans
    (Equiv.arrowCongr (Equiv.refl _) (natToBitsEquiv _))
  ((finPow2ProdEquiv (8*3^k) (2*width k n)).trans
    (Equiv.prodCongr e (finPow2VecEquiv 2 _))).symm
noncomputable def tree (k l : ℕ) : (n : ℕ) → {X : Type} → {r : ℕ} →
    (X ↪ (Fin (3^r) → BinField k)) → Outside k → X → Fin (2^width k n)
  | 0, _, _, _, _, _ => ⟨0,by positivity⟩
  | n+1, _, _, pad, s, x =>
    encode k n (layer (T := 2*(n+1)) l pad
      (tree k l n (branchPad k (2*(n+1)))) s x)
theorem base_zero {X S : Type} [Fintype X] [Fintype S] [Nonempty S] [DecidableEq S]
    (μ : FinDist X) (f : S → X → Fin 1) :
    FinDist.tvd (strongExtDist μ f) FinDist.univUniform = 0 := by
  unfold FinDist.tvd
  have h (p : S × Fin 1) : (strongExtDist μ f).prob p = FinDist.univUniform.prob p := by
    obtain ⟨s,i⟩ := p
    rw [strongExtDist_prob]
    have eq : Finset.univ.filter (fun x => f s x = i) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun _ _ => Subsingleton.elim _ _)
    rw [eq,μ.sum_eq_one]
    simp [FinDist.univUniform]
  simp [h]
noncomputable def loss (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 24*tiny (2*l)+2*loss l n
lemma loss_nn (l n : ℕ) : 0 ≤ loss l n := by
  induction n with
  | zero => simp [loss]
  | succ n ih => rw [loss]; have := tiny_pos (2*l); positivity
set_option maxHeartbeats 700000 in
theorem tree_bound {k l : ℕ} (hl : 0 < l) (hb : 256*l ≤ 3^k)
    (n : ℕ) {X : Type} [Fintype X] [DecidableEq X] {r : ℕ}
    (pad : X ↪ (Fin (3^r) → BinField k))
    (hr : 2*n+2 ≤ r)
    (hn : 24*3^(2*n)*3^r+1 ≤ 2^(2*l)) (hs : 3^(2*n) ≤ 2^l)
    (μ : FinDist X) (cap : ∀ x, μ.prob x ≤ tiny (ent (3^k) l (3^(2*n))+2*l)) :
    FinDist.tvd (strongExtDist μ (tree k l n pad)) FinDist.univUniform ≤ loss l n := by
  induction n generalizing X r with
  | zero =>
    change FinDist.tvd (strongExtDist μ (show Outside k → X → Fin 1 from tree k l 0 pad))
      FinDist.univUniform ≤ 0
    exact (base_zero μ _).le
  | succ n ih =>
    have h9 : 9 ≤ 3^(2*(n+1)) := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 2 ≤ 2*(n+1) by omega)
    have step : 3^(2*(n+1))/9 = 3^(2*n) := by
      rw [Nat.mul_succ, pow_add,show (9:ℕ) = 3^2 by rfl, Nat.mul_div_cancel _ (by decide : 0 < 3^2)]
    have hle : (3:ℕ)^(2*n) ≤ 3^(2*(n+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have next : 24*3^(2*n)*3^(2*(n+1)+2)+1 ≤ 2^(2*l) :=
      by apply le_trans _ hn; gcongr
    have go := layer_bound hl hb h9 hn hs pad
      (tree k l n (branchPad k (2*(n+1)))) (loss_nn l n)
      (by
        intro ν hν
        rw [step] at hν
        exact ih _ (by omega) next (hle.trans hs) ν hν) μ cap
    rw [loss]
    change FinDist.tvd (strongExtDist μ (fun s x => encode k n
      (layer (T := 2*(n+1)) l pad (tree k l n (branchPad k (2*(n+1)))) s x)))
        FinDist.univUniform ≤ _
    rw [out_equiv]
    exact go
theorem loss_le (l n : ℕ) :
    loss l n ≤ 24*((2:ℝ)^n-1)*tiny (2*l) := by
  induction n with
  | zero => simp [loss]
  | succ n ih => rw [loss,pow_succ]; linarith
theorem loss_target {l n w : ℕ} (hw : 0 < w) (hl : w ≤ 2^l)
    (h : 24*2^n ≤ w) : loss l n ≤ 1/(w:ℝ) := by
  have h1 : 24*(2:ℝ)^n ≤ w := by exact_mod_cast h
  have h2 : (w:ℝ) ≤ 2^l := by exact_mod_cast hl
  apply (loss_le l n).trans
  unfold tiny
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm 2 l,pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 24*((2:ℝ)^n-1) ≤ w by linarith)
    (Nat.cast_nonneg w)).trans (by rw [← sq]; gcongr)
lemma width_ge (k n : ℕ) : n*3^k ≤ width k n := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [width, Nat.succ_mul]; omega
end OMA.LeafB.Majority.Poly.Recur
end
section
namespace OMA.LeafB.Majority.Poly.Fixed
lemma log_cost (w b r : ℕ) (hw : 2 ≤ w) (bound : b ≤ r * Nat.clog 2 w) :
    2^b ≤ w^(2*r) := by
  have h : 2 ^ Nat.clog 2 w ≤ w^2 := by
    have hp : 0 < Nat.clog 2 w := Nat.clog_pos (by decide) hw
    have hh : 2^(Nat.clog 2 w - 1) < w := by
      by_contra! he
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr he
      omega
    rw [← Nat.sub_add_cancel hp, pow_succ]
    nlinarith
  calc
    _ ≤ 2^(r * Nat.clog 2 w) := Nat.pow_le_pow_right (by decide) bound
    _ = (2^Nat.clog 2 w)^r := by rw [mul_comm, pow_mul]
    _ ≤ (w^2)^r := Nat.pow_le_pow_left h r
    _ = _ := (pow_mul _ _ _).symm
end OMA.LeafB.Majority.Poly.Fixed
end
section
namespace OMA.LeafB.Majority.Poly.Recur
open Erdos78CZ16 Finset Filter
private lemma strongExtDist_transport_trunc_tvd
    {S₁ S₂ X₁ X₂ Z₁ Z₂ : Type*}
    [Fintype S₁] [Nonempty S₁] [DecidableEq S₁]
    [Fintype S₂] [Nonempty S₂] [DecidableEq S₂]
    [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂]
    [Fintype Z₁] [Nonempty Z₁] [DecidableEq Z₁]
    [Fintype Z₂] [Nonempty Z₂] [DecidableEq Z₂]
    (eS : S₂ ≃ S₁) (eX : X₂ ≃ X₁) (proj : Z₁ → Z₂)
    (hproj_unif : (FinDist.univUniform (α := Z₁)).map proj = FinDist.univUniform)
    (B : Finset X₂) (hB : B.Nonempty)
    (ext : S₁ → X₁ → Z₁) :
    let B₁ : Finset X₁ := B.image eX
    have hB₁ : B₁.Nonempty := hB.image eX
    FinDist.tvd
      (strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x))))
      FinDist.univUniform ≤
    FinDist.tvd
      (strongExtDist (FinDist.uniform B₁ hB₁) ext)
      FinDist.univUniform := by
  intro B₁ hB₁
  let f : S₁ × Z₁ → S₂ × Z₂ := fun p => (eS.symm p.1, proj p.2)
  have hreal : (strongExtDist (FinDist.uniform B₁ hB₁) ext).map f =
      strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x))) := by
    have hprob : ∀ q : S₂ × Z₂,
        ((strongExtDist (FinDist.uniform B₁ hB₁) ext).map f).prob q =
        (strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x)))).prob q := by
      rintro ⟨s₂, z₂⟩
      unfold FinDist.map; dsimp only
      rw [strongExtDist_prob]
      have hfilt : Finset.univ.filter (fun p : S₁ × Z₁ => f p = (s₂, z₂)) =
          (Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).image (fun z₁ => (eS s₂, z₁)) := by
        ext ⟨s₁, z₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, hz⟩
          exact ⟨z₁, hz, by rw [← hs, eS.apply_symm_apply], rfl⟩
        · rintro ⟨z₁', hz', rfl, rfl⟩
          exact ⟨eS.symm_apply_apply s₂, hz'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      have hsum : ∑ z₁ ∈ Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂),
          (strongExtDist (FinDist.uniform B₁ hB₁) ext).prob (eS s₂, z₁) =
          (1 / (Fintype.card S₁ : ℝ)) *
            ∑ z₁ ∈ Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂),
              ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ext (eS s₂) x₁ = z₁),
                (FinDist.uniform B₁ hB₁).prob x₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z₁ _ => strongExtDist_prob _ _ _ _)
      rw [hsum, Fintype.card_congr eS]
      congr 1
      rw [← Finset.sum_sigma (s := Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂))
        (t := fun z₁ => Finset.univ.filter (fun x₁ : X₁ => ext (eS s₂) x₁ = z₁))
        (f := fun p => (FinDist.uniform B₁ hB₁).prob p.2)]
      refine Finset.sum_bij (fun p _ => eX.symm p.2) ?_ ?_ ?_ ?_
      · intro ⟨z₁, x₁⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [eX.apply_symm_apply, hp.2, hp.1]
      · intro ⟨z₁, x₁⟩ hp₁ ⟨z₁', x₁'⟩ hp₂ hx
        dsimp only at hx
        have hx' : x₁ = x₁' := eX.symm.injective hx
        subst hx'
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hz' : z₁ = z₁' := hp₁.2.symm.trans hp₂.2
        subst hz'; rfl
      · intro x₂ hx₂
        rw [Finset.mem_filter] at hx₂
        refine ⟨⟨ext (eS s₂) (eX x₂), eX x₂⟩, ?_, eX.symm_apply_apply x₂⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx₂.2, trivial⟩
      · intro ⟨z₁, x₁⟩ _
        unfold FinDist.uniform; dsimp only [B₁]
        rw [Finset.card_image_of_injective _ eX.injective]
        by_cases hx : eX.symm x₁ ∈ B
        · have hx1 : x₁ ∈ B.image eX := Finset.mem_image.mpr ⟨eX.symm x₁, hx, eX.apply_symm_apply x₁⟩
          rw [if_pos hx1, if_pos hx]
        · have hx1 : x₁ ∉ B.image eX := by
            intro hmem
            obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_image.mp hmem
            exact hx (by rw [← hEq, eX.symm_apply_apply]; exact hx₂)
          rw [if_neg hx1, if_neg hx]
    cases h1 : (strongExtDist (FinDist.uniform B₁ hB₁) ext).map f
    cases h2 : strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x)))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  have hunif : (FinDist.univUniform (α := S₁ × Z₁)).map f = FinDist.univUniform := by
    have hprob : ∀ q : S₂ × Z₂,
        ((FinDist.univUniform (α := S₁ × Z₁)).map f).prob q =
        (FinDist.univUniform (α := S₂ × Z₂)).prob q := by
      rintro ⟨s₂, z₂⟩
      unfold FinDist.map FinDist.univUniform; dsimp only
      have hfilt : Finset.univ.filter (fun p : S₁ × Z₁ => f p = (s₂, z₂)) =
          (Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).image (fun z₁ => (eS s₂, z₁)) := by
        ext ⟨s₁, z₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, hz⟩
          exact ⟨z₁, hz, by rw [← hs, eS.apply_symm_apply], rfl⟩
        · rintro ⟨z₁', hz', rfl, rfl⟩
          exact ⟨eS.symm_apply_apply s₂, hz'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.sum_const, nsmul_eq_mul]
      have hfib : ((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
          (1 / (Fintype.card Z₁ : ℝ)) = 1 / (Fintype.card Z₂ : ℝ) := by
        have h := congrArg (fun d => d.prob z₂) hproj_unif
        unfold FinDist.map FinDist.univUniform at h; dsimp only at h
        rw [Finset.sum_const, nsmul_eq_mul] at h
        exact h
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr eS.symm]
      have hcS : (Fintype.card S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcZ1 : (Fintype.card Z₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcZ2 : (Fintype.card Z₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      push_cast
      calc ((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
            (1 / ((Fintype.card S₂ : ℝ) * (Fintype.card Z₁ : ℝ)))
          = (1 / (Fintype.card S₂ : ℝ)) *
              (((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
                (1 / (Fintype.card Z₁ : ℝ))) := by ring
        _ = (1 / (Fintype.card S₂ : ℝ)) * (1 / (Fintype.card Z₂ : ℝ)) := by rw [hfib]
        _ = 1 / ((Fintype.card S₂ : ℝ) * (Fintype.card Z₂ : ℝ)) := by field_simp [hcS, hcZ2]
    cases h1 : (FinDist.univUniform (α := S₁ × Z₁)).map f
    cases h2 : (FinDist.univUniform (α := S₂ × Z₂))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  rw [← hreal, ← hunif]
  exact tvd_map_le _ _ f
def level (w : ℕ) := Nat.clog 3 (256 * Nat.clog 2 w)
def count (w : ℕ) := 2 ^ (2 * 3^level w + 6 * 3^level w)
def depth (C : ℕ) := Nat.clog 2 (C+1)
def exponent (n : ℕ) := 2*(24 * 3^(2*n) * 1536 + 2)
lemma level_bounds (w : ℕ) (hw : 2 ≤ w) :
    256 * Nat.clog 2 w ≤ 3^level w ∧ 3^level w ≤ 768 * Nat.clog 2 w := by
  have hl : 1 ≤ Nat.clog 2 w := Nat.clog_pos (by decide) hw
  exact ⟨Nat.le_pow_clog (by decide : 1 < 3) _,(pow_clog_three_le _
    (by omega : 1 ≤ 256 * Nat.clog 2 w)).trans (by omega)⟩
lemma entropy_fit (w n : ℕ) (hw : 2 ≤ w) :
    2^(ent (3^level w) (Nat.clog 2 w) (3^(2*n)) + 2*Nat.clog 2 w) ≤ w^exponent n := by
  apply Fixed.log_cost w _ (24*3^(2*n)*1536+2) hw
  unfold ent
  have he : 2*3^level w - 4*Nat.clog 2 w ≤ 1536*Nat.clog 2 w := by
    have := (level_bounds w hw).2
    omega
  rw [add_mul,mul_assoc (24*3^(2*n)) 1536]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
lemma width_cover (k n : ℕ) : 2^n*3^k ≤ width k n + 3^k := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [width,pow_succ, mul_right_comm]; omega
noncomputable def padTop (w : ℕ) : Fin (2^w) ↪ (Fin (3^Nat.clog 3 w) → BinField (level w)) :=
  (Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤
     2 * 3^(level w + Nat.clog 3 w) by
       have h := Nat.le_pow_clog (by decide : 1 < 3) w
       have h2 := Nat.pow_le_pow_right (by decide : 0 < 3)
         (Nat.le_add_left (Nat.clog 3 w) (level w))
       omega))).trans (binInputEquiv _ _).toEmbedding
noncomputable def output (C w W : ℕ) (x : Fin (2^w)) (r : Fin (count w)) : Fin (2^W) :=
  binTruncProj (width (level w) (depth C)) W
    (tree (level w) (Nat.clog 2 w) (depth C) (padTop w)
      (binSeedEquiv _ _ r) x)
set_option maxHeartbeats 600000 in
theorem output_flat (C : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ W ≤ C*Nat.clog 2 w,
      FlatSeededExtractor (output C w W) (w^exponent (depth C)) (1/(w:ℝ)) := by
  let n := depth C
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (3^(2*n+2)),
    eventually_ge_atTop (72*3^(2*n)+1),eventually_ge_atTop (24*2^n)]
    with w hw hr0 hcost htail
  intro W hW
  let l := Nat.clog 2 w
  let k := level w
  have hp : 0 < w := by omega
  have hl : 0 < l := Nat.clog_pos (by decide) hw
  have hb : 256*l ≤ 3^k := (level_bounds w hw).1
  have hw2 : w ≤ 2^l := Nat.le_pow_clog (by decide : 1 < 2) _
  have hr : 2*n+2 ≤ Nat.clog 3 w := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    (hr0.trans (Nat.le_pow_clog (by decide) w))
  have hn : 24*3^(2*n)*3^Nat.clog 3 w + 1 ≤ 2^(2*l) := by
    have hi := Nat.mul_le_mul_left (24*3^(2*n)) (pow_clog_three_le w hp)
    have h1 := Nat.mul_le_mul_right w hcost
    rw [mul_comm 2 l,pow_mul 2 l 2]
    apply le_trans _ (Nat.pow_le_pow_left hw2 2)
    linarith
  have hs : 3^(2*n) ≤ 2^l := le_trans (by omega : 3^(2*n) ≤ w) hw2
  have hwidth : W ≤ width k n := by
    have h1 : C+1 ≤ 2^n := Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 := (Nat.mul_le_mul_right (3^k) h1).trans (width_cover k n)
    rw [Nat.succ_mul] at h2
    exact hW.trans ((Nat.mul_le_mul_left C (by omega : l ≤ 3^k)).trans (by omega))
  let inst : NeZero (count w) := ⟨by unfold count; positivity⟩
  apply flat_of_strong (fun s x => output C w W x s) (by positivity)
  intro B hB hc
  have ht := strongExtDist_transport_trunc_tvd (binSeedEquiv k k)
    (Equiv.refl (Fin (2^w))) (binTruncProj _ W) (binTruncProj_map_univUniform _ _ hwidth)
    B hB (tree k l n (padTop w))
  apply ht.trans
  apply le_trans _ (loss_target hp hw2 htail)
  apply tree_bound hl hb n (padTop w) hr hn hs
  intro x
  have hh := (entropy_fit w n hw).trans hc
  simp only [FinDist.uniform, Equiv.coe_refl,Finset.image_id]
  split
  · unfold tiny
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)
  · exact (tiny_pos _).le
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Finset
namespace OMA.LeafB.Majority.Poly
variable {X A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
 {e : X → A}
lemma via {m : X → B} {f : X → D} (hm : Runs e m) (hf : Runs m f) : Runs e f := by
  obtain ⟨g,hg,eg⟩ := hm
  obtain ⟨h,hh,eh⟩ := hf
  exact ⟨_,PT.comp hh hg,fun x => by rw [eg]; exact eh x⟩
lemma pad_power {w : X → ℕ} (hw : Runs e w) (size : ∀ x, w x ≤ len (e x)) (d : ℕ) :
    Runs e (fun x => 2^(w x^d) : X → ℕ) := by
  induction d with
  | zero => simp only [pow_zero]; exact Runs.const _
  | succ d ih =>
    let u : X → ℕ := fun x => 2^(w x ^ d)
    let enc := fun x => (u x,e x)
    have hu : Runs enc u := (Runs.self enc).comp PT.fst
    have he : Runs enc e := (Runs.self enc).comp PT.snd
    apply via (ih.pair (Runs.self e))
    simp only [pow_succ, pow_mul]
    apply hu.pow (via he hw)
    · intro x
      have := size x
      simp only [enc,len_pair]; omega
    · intro x
      apply (Nat.lt_size_self _).le.trans
      apply Nat.pow_le_pow_right (by decide)
      simp only [enc,len_pair,len_nat]; omega
def dim (p : Query) := Nat.log 2 p.1
def rows (p : ℕ) (z : Query) := (dim z ^ p)^2
lemma dim_run : Runs (id : Query → Query) dim := by
  have h : Runs (id : Query → Query) (fun z => z.1) := (Runs.self _).comp PT.fst
  exact (h.comp log2_polyTime).eqv (fun _ => Nat.log2_eq_log_two)
lemma dim_len (x : Query) : dim x ≤ len x := by
  obtain ⟨a,b,c⟩ := x
  simp only [dim,len_pair,len_nat]
  by_cases h : a = 0
  · simp [h]
  have hh := Nat.lt_size.mpr (Nat.pow_log_le_self 2 h)
  omega
lemma clog_size (w : ℕ) : Nat.clog 2 w = (w-1).size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have := Nat.lt_size_self (w-1)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by decide : 1 < 2) w
    have : 0 < 2^Nat.clog 2 w := by positivity
    omega
lemma raw_run (p C k : ℕ) :
    Runs (id : Query → Query) (fun x => rawSize p C k (dim x)) := by
  have h : Runs (id : Query → Query) (fun x => Nat.clog 2 (dim x)) :=
    ((dim_run.sub (Runs.const 1)).size).eqv (fun _ => (clog_size _).symm)
  have pad := pad_power h (fun x => le_trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show dim x < 2^dim x from Nat.lt_two_pow_self).le)
    (dim_len x)) 1
  have ss : Runs (id : Query → Query) (fun x => seedSize C (dim x)) := by
    apply (pad.pow_const C).eqv
    intro x
    unfold seedSize
    rw [pow_one,← pow_mul,mul_comm]
  exact ss.div (((dim_run.pow_const p).pow_const 2).mul (Runs.const k))
namespace Recur
def OutputCost (a k : ℕ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ g : Query → ℕ, IsPolyTime g ∧
    ∀ (z y : ℕ) (r : Fin (count (Nat.log 2 z))),
    let w := Nat.log 2 z
    0 < rawSize (a+1) C k w →
    g (z,y,r.val) = (output C w (Nat.log 2 (rawSize (a+1) C k w)) (wrap w y) r).val
end Recur
end OMA.LeafB.Majority.Poly
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Finset Filter
namespace OMA.LeafB.Majority.Poly.Recur
open scoped Classical
lemma binary_scale_pt : IsPolyTime (fun n : ℕ => 2 ^ Nat.log 2 n : ℕ → ℕ) := by
  have hl : Runs (id : ℕ → ℕ) (Nat.log 2) :=
    ((Runs.self _).comp log2_polyTime).eqv (fun _ => Nat.log2_eq_log_two)
  have size : ∀ n : ℕ, Nat.log 2 n ≤ len (id n) := by
    intro n
    simp only [id,len_nat]
    by_cases h : n = 0
    · simp [h]
    exact (Nat.lt_size.mpr (Nat.pow_log_le_self 2 h)).le
  obtain ⟨g,hg,eg⟩ := pad_power hl size 1
  exact of_eq hg (fun n => by simpa using eg n)
open Erdos78CZ16
noncomputable def full (C w : ℕ) (x : Fin (2^w)) (r : Fin (count w)) :=
  tree (level w) (Nat.clog 2 w) (depth C) (padTop w) (binSeedEquiv _ _ r) x
def TreeCost : Prop := ∀ C : ℕ, 1 ≤ C → ∃ g : Query → ℕ, IsPolyTime g ∧
  ∀ w (x : Fin (2^w)) (r : Fin (count w)), g (2^w,x.val,r.val) = (full C w x r).val
theorem output_of_tree (h : TreeCost) (a k : ℕ) : OutputCost a k := by
  intro C hc
  obtain ⟨g,hg,eg⟩ := h C hc
  have s := ((Runs.self (id : Query → Query)).comp PT.fst).comp binary_scale_pt
  have yr := (Runs.self (id : Query → Query)).comp PT.snd
  have y := (yr.comp PT.fst).mod s
  have v := (s.pair (y.pair (yr.comp PT.snd))).comp hg
  obtain ⟨u,hu,eu⟩ := v.mod ((raw_run (a+1) C k).comp binary_scale_pt)
  refine ⟨u,hu,?_⟩
  intro z y r w _
  refine (eu (z,y,r.val)).trans ?_
  change g (2^w,(wrap w y).val,r.val) % 2^Nat.log 2 (rawSize (a+1) C k w) = _
  rw [eg w (wrap w y) r]
  rfl
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16
namespace OMA.LeafB.Majority.Poly.Recur
def unary (w : ℕ) : ℕ := 2^w
theorem unary_dim : Runs unary id := by
  apply ((Runs.self unary).comp log2_polyTime).eqv
  intro w
  rw [Nat.log2_eq_log_two, unary, Nat.log_pow (by decide : 1 < 2)]
  rfl
theorem scale_run : Runs unary (fun w => 2^(3^level w) : ℕ → ℕ) := by
  let e := fun w => (4 * (unary w)^1024, unary w)
  have pad : Runs unary e := ((Runs.const 4).mul ((Runs.self unary).pow_const 1024)).pair (Runs.self unary)
  apply via pad
  have sz (w : ℕ) : 1024*w+2 ≤ len (e w) := by
    have hh : 2^(1024*w+2) ≤ 4 * (unary w)^1024 := by
      unfold unary
      rw [pow_add,mul_comm 1024, pow_mul, mul_comm,show (2:ℕ)^2 = 4 by decide]
    have := Nat.lt_size.mpr hh
    simp only [e,len_pair,len_nat]; omega
  have wRun := via ((Runs.self e).comp PT.snd) unary_dim
  let N := fun w => 256 * Nat.clog 2 w
  have hn : Runs e N := (Runs.const 256).mul (((wRun.sub (Runs.const 1)).size).eqv
    (fun w => (clog_size w).symm))
  have small (w : ℕ) : N w ≤ 256*w := Nat.mul_le_mul_left _
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le)
  have bound (w : ℕ) : N w ≤ len (e w) := by have := sz w; have := small w; omega
  have hl (w : ℕ) : level w ≤ N w := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  have big {n : ℕ} (h : 2 ≤ n) : 3 ≤ 2^n := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) h)
  have p : Runs (index e N) (fun t => 3^t.2.val : Domain N → ℕ) := by
    apply (Runs.const 3).pow ix
    · intro t; exact t.2.isLt.le.trans ((bound t.1).trans (indlen e N t))
    · intro t; apply big; exact (Nat.le_add_left _ _).trans ((sz t.1).trans (indlen e N t))
  have l : Runs e level := by
    apply Runs.find (g := fun w i => N w < 3^i + 1) hn bound hl
      ((hn.weaken N).lt (p.add (Runs.const 1)))
    intro w i _ hi
    rw [Nat.lt_succ_iff, ← Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    exact ⟨fun h => le_antisymm h hi,fun h => h.le⟩
  have z := (Runs.const 3).pow l (fun w => (hl w).trans (bound w))
    (fun w => big ((Nat.le_add_left _ _).trans (sz w)))
  apply (Runs.const 2).pow z
  · intro w
    have := small w
    have := sz w
    change 3^Nat.clog 3 (N w) ≤ _
    by_cases h : N w = 0
    · simp [h]; omega
    have := pow_clog_three_le (N w) (by omega)
    omega
  · intro w; exact le_trans (by decide : 2 ≤ 3) (big ((Nat.le_add_left _ _).trans (sz w)))
theorem width_run (n : ℕ) : Runs unary (fun w => 2^width (level w) n : ℕ → ℕ) := by
  induction n with
  | zero => simp only [width,pow_zero]; exact Runs.const _
  | succ n ih =>
    apply ((scale_run.pow_const 8).mul (ih.pow_const 2)).eqv
    intro w
    rw [width,pow_add,mul_comm 8,mul_comm 2 (width _ _),pow_mul,pow_mul]
end OMA.LeafB.Majority.Poly.Recur
end
section
open Erdos78CZ16
namespace OMA.LeafB.Majority.Poly.Recur
lemma pair_digits (b : ℕ) (x : Fin 2 → Fin (2^b)) :
    ((finPow2VecEquiv 2 b).symm x).val = (x 1).val * 2^b + (x 0).val := by
  have h : (x 1).val * 2^b + (x 0).val < 2^(2*b) := by
    rw [two_mul,pow_add]
    calc
      _ < ((x 1).val+1)*2^b := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (x 0).isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ (x 1).isLt
  suffices (finPow2VecEquiv 2 b).symm x = ⟨_,h⟩ from congrArg Fin.val this
  apply (Equiv.symm_apply_eq _).mpr
  funext j
  apply Fin.ext
  rw [finPow2VecEquiv_apply]
  simp only [mul_comm (x 1).val]
  fin_cases j
  · change _ = (_ / 2^(0*b)) % 2^b
    rw [zero_mul,pow_zero,Nat.div_one,add_comm,Nat.add_mul_mod_self_left]
    exact (Nat.mod_eq_of_lt (x 0).isLt).symm
  · change _ = (_ / 2^(1*b)) % 2^b
    rw [one_mul,Nat.mul_add_div (show 0 < 2^b by positivity),Nat.div_eq_of_lt (x 0).isLt,add_zero]
    exact (Nat.mod_eq_of_lt (x 1).isLt).symm
noncomputable def seedVal {k : ℕ} (s : Outside k) := ((binSeedEquiv k k).symm s).val
lemma seed_inside {k : ℕ} (u : Inside k) : seedVal (reseed k u) =
    (((finPow2VecEquiv 8 (3^k)).trans (Equiv.arrowCongr (Equiv.refl _) (natToBitsEquiv _))).symm u).val := by
  simp only [seedVal,reseed,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl
lemma pack_val {k n : ℕ} (u : Inside k) (v : Fin 2 → Fin (2^width k n)) :
    (encode k n (u,v)).val = seedVal (reseed k u) * (2^width k n)^2 +
      ((v 1).val * 2^width k n + (v 0).val) := by
  rw [seed_inside,← pair_digits,← pow_mul,mul_comm (width k n) 2]
  rfl
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16
namespace OMA.LeafB.Majority.Poly.Recur
structure Shape where
  X : ℕ → Type
  r : ℕ → ℕ
  pad : ∀ w, X w ↪ (Fin (3^r w) → BinField (level w))
noncomputable def topShape : Shape := ⟨fun w => Fin (2^w),Nat.clog 3,padTop⟩
noncomputable def subShape (n : ℕ) : Shape :=
  ⟨fun w => Branch (level w) (2*(n+1)),fun _ => 2*(n+1)+2,fun w => branchPad (level w) _⟩
abbrev State (D : Shape) := (w : ℕ) × (Outside (level w) × D.X w)
noncomputable def code (D : Shape) (t : State D) : Query :=
  (unary t.1,((binInputEquiv _ _).symm (D.pad t.1 t.2.2)).val,seedVal t.2.1)
noncomputable def node (D : Shape) (n : ℕ) (t : State D) :=
  layer (T := 2*(n+1)) (Nat.clog 2 t.1) (D.pad t.1) (fun _ y => y) t.2.1 t.2.2
noncomputable def next (D : Shape) (n : ℕ) (j : Fin 2) (t : State D) : State (subShape n) :=
  ⟨t.1,reseed _ (node D n t).1,(node D n t).2 j⟩
noncomputable def value (D : Shape) (n : ℕ) (t : State D) :=
  (tree _ (Nat.clog 2 t.1) n (D.pad t.1) t.2.1 t.2.2).val
def StepCost (D : Shape) (n : ℕ) : Prop :=
  ∀ j : Fin 2, Runs (code D) (fun t => code (subShape n) (next D n j t))
lemma compose_step (D : Shape) (n : ℕ) (step : StepCost D n)
    (ih : Runs (code (subShape n)) (value (subShape n) n)) :
    Runs (code D) (value D (n+1)) := by
  have w : Runs (code D) (fun t => unary t.1) := (Runs.self (code D)).comp PT.fst
  obtain ⟨f,hf,ef⟩ := width_run n
  have scale := (w.comp hf).eqv (fun t => ef t.1)
  obtain ⟨g,hg,eg⟩ := ih
  have child (j : Fin 2) := ((step j).comp hg).eqv (fun t => eg (next D n j t))
  have seed := ((step 0).comp PT.snd).comp PT.snd
  apply ((seed.mul (scale.pow_const 2)).add (((child 1).mul scale).add (child 0))).eqv
  intro t
  unfold value
  rw [tree]
  simp only [layer,doubleOut,pack_val]
  rfl
lemma tree_runs (steps : ∀ n, StepCost (subShape (n+1)) n) (n : ℕ) :
    Runs (code (subShape n)) (value (subShape n) n) := by
  induction n with
  | zero => exact (Runs.const 0).eqv (fun t => by simp [value,tree])
  | succ n ih => exact compose_step _ n (steps n) ih
theorem treeCost_of_steps (top : ∀ n, StepCost topShape n)
    (steps : ∀ n, StepCost (subShape (n+1)) n) : TreeCost := by
  intro C _
  have main : Runs (code topShape) (value topShape (depth C)) := by
    cases depth C with
    | zero => exact (Runs.const 0).eqv (fun t => by simp [value,tree])
    | succ n => exact compose_step _ n (top n) (tree_runs steps n)
  obtain ⟨g,hg,eg⟩ := main
  refine ⟨g,hg,?_⟩
  intro w x r
  have h := eg ⟨w,binSeedEquiv _ _ r,x⟩
  refine Eq.trans (congrArg g ?_) h
  have cancel {a b c : ℕ} (e : Fin (2^b) ≃ (Fin (3^c) → BinField (level w)))
      (i : Fin (2^a) ↪ Fin (2^b)) (x : Fin (2^a)) :
      (i x).val = (e.symm (i.trans e.toEmbedding x)).val :=
    congrArg Fin.val (e.symm_apply_apply (i x)).symm
  unfold code
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have hcap : w ≤ 2 * 3^(level w + Nat.clog 3 w) := by
      have := Nat.le_pow_clog (by decide : 1 < 3) w
      have := Nat.pow_le_pow_right (by decide : 0 < 3)
        (Nat.le_add_left (Nat.clog 3 w) (level w))
      omega
    exact cancel (binInputEquiv (level w) (Nat.clog 3 w))
      (Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) hcap)) x
  · exact congrArg Fin.val ((binSeedEquiv (level w) (level w)).symm_apply_apply r).symm
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
noncomputable def packed {k D : ℕ} (c : Fin D → BinField k) :=
  ((finPow2BinFieldVecEquiv k D).symm c).val
lemma packed_lt {k D : ℕ} (c : Fin D → BinField k) : packed c < 2^(D*bfWidth k) :=
  ((finPow2BinFieldVecEquiv k D).symm c).isLt
lemma decode_field (k : ℕ) (x : Fin (2^bfWidth k)) :
    binFieldOfNat k x.val = natToBinFieldEquiv k x := by
  change bitsToBinFieldEquiv k _ = bitsToBinFieldEquiv k (natToBits _ x)
  congr 1
  funext i
  simp only [natToBits,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
lemma digit {k D : ℕ} (c : Fin D → BinField k) (j : Fin D) :
    binFieldOfNat k (packed c / 2^(j.val * bfWidth k) % 2^bfWidth k) = c j := by
  unfold packed
  rw [← finPow2VecEquiv_apply,decode_field]
  exact congrFun ((finPow2BinFieldVecEquiv k D).apply_symm_apply c) j
lemma digit_val {k D : ℕ} (c : Fin D → BinField k) (j : Fin D) :
    natOfBinField k (c j) = packed c / 2^(j.val * bfWidth k) % 2^bfWidth k := by
  rw [← digit c j,natOfBinField_binFieldOfNat,Nat.mod_mod]
lemma expand_digits (x b D : ℕ) :
    ∑ i ∈ range D, (x / 2^(i*b) % 2^b) * 2^(i*b) = x % 2^(D*b) := by
  induction D with
  | zero => simp [Nat.mod_one]
  | succ D ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,pow_add,← Nat.mod_mul_right_div_self,
      mul_comm (_ / _), ← Nat.mod_mul_right_mod x (2^(D*b)) (2^b),Nat.mod_add_div]
lemma packed_sum {k D : ℕ} (c : Fin D → BinField k) :
    (∑ j, natOfBinField k (c j) * 2^(j.val*bfWidth k)) = packed c := by
  simp only [digit_val c]
  rw [Fin.sum_univ_eq_sum_range (fun i => (packed c / 2^(i*bfWidth k) % 2^bfWidth k) * 2^(i*bfWidth k)),
    expand_digits,Nat.mod_eq_of_lt (packed_lt c)]
def termPV (k D x j : ℕ) : ℕ :=
  let u := x / 2^(j*bfWidth k) % 2^bfWidth k
  let v := gf2Mul k u u
  (if 2*j < D then v else gf2MulX k v) * 2^((if 2*j < D then 2*j else 2*j-D)*bfWidth k)
def roundPV (k D x : ℕ) := ∑ j ∈ range D, termPV k D x j
lemma term_eq {k r : ℕ} (c : Fin (3^r) → BinField k) (n : ℕ) (j : Fin (3^r)) :
    termPV k (3^r) (packed (array66 k r c n)) j.val =
      natOfBinField k (array66 k r c (n+1) (slot65 j)) * 2^((slot65 j).val*bfWidth k) := by
  rw [write66]
  unfold termPV
  dsimp only [slot65,scatter65]
  congr 1
  generalize hx : packed (array66 k r c n) / 2^(j.val*bfWidth k) % 2^bfWidth k = x
  have he := digit (array66 k r c n) j
  rw [hx] at he
  rw [← he,pow_two,← binFieldOfNat_gf2Mul]
  split
  · rw [natOfBinField_binFieldOfNat,Nat.mod_eq_of_lt (gf2Mul_lt _ _ _)]
  · unfold binFieldGen
    rw [← binFieldOfNat_gf2MulX,natOfBinField_binFieldOfNat,Nat.mod_eq_of_lt (gf2MulX_lt _ _)]
lemma round_eq {k r : ℕ} (c : Fin (3^r) → BinField k) (n : ℕ) :
    roundPV k (3^r) (packed (array66 k r c n)) = packed (array66 k r c (n+1)) := by
  unfold roundPV
  rw [← Fin.sum_univ_eq_sum_range,← packed_sum (array66 k r c (n+1))]
  exact Fintype.sum_equiv (slots66 r) _ _ (term_eq c n)
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
variable {A X : Type} [BitstringEncoding A] {e : X → A} {k D u : X → ℕ}
lemma pow2_runs {n : X → ℕ} (hn : Runs e n) (h : ∀ x, n x ≤ len (e x))
    (hp : ∀ x, 2 ≤ len (e x)) : Runs e (fun x => 2^n x : X → ℕ) :=
  (Runs.const 2).pow hn h (fun x => le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (hp x)))
lemma round_runs (hk : Runs e k) (hD : Runs e D) (hu : Runs e u)
    (pos : ∀ x, 0 < D x) (fit : ∀ x, D x * bfWidth (k x) ≤ len (e x)) :
    Runs e (fun x => roundPV (k x) (D x) (u x)) := by
  have hl (x : X) := (Nat.le_mul_of_pos_left _ (pos x)).trans (fit x)
  have hd (x : X) := (Nat.le_mul_of_pos_right _ (bfWidth_pos (k x))).trans (fit x)
  have h2 (x : X) : 2 ≤ len (e x) := (Nat.le_mul_of_pos_right 2 (by positivity : 0 < 3^k x)).trans (hl x)
  have hw := runs_bfWidth hk (fun x => (Nat.lt_pow_self (by decide : 1 < 3) (n := k x)).le.trans
    ((bfHalf_lt_bfWidth _).le.trans (hl x))) h2
  apply Runs.sum (g := fun x j => termPV (k x) (D x) (u x) j) hD hd
  · have L (t : Domain D) := (hl t.1).trans (indlen e D t)
    have H (t : Domain D) := (h2 t.1).trans (indlen e D t)
    have off {i : Domain D → ℕ} (hi : Runs (index e D) i) (b : ∀ t, i t < D t.1) :=
      pow2_runs (hi.mul (hw.weaken D)) (fun t => (Nat.mul_le_mul_right _ (b t).le).trans
        ((fit t.1).trans (indlen e D t))) H
    have digitRun := ((hu.weaken D).div (off ix (fun t => t.2.isLt))).mod ((pow2_runs hw hl h2).weaken D)
    have sq := runs_gf2Mul (hk.weaken D) digitRun digitRun L H
    have double : Runs (index e D) (fun t => 2*t.2.val) := (Runs.const 2).mul ix
    have cond := double.lt (hD.weaken D)
    have val := cond.branch sq (runs_gf2MulX (hk.weaken D) sq L H)
    have slot : Runs (index e D) (fun t => (slot65 t.2).val) := by
      apply (cond.branch double (double.sub (hD.weaken D))).eqv
      intro t
      simp only [slot65,decide_eq_true_eq]
    apply (val.mul (off slot (fun t => (slot65 t.2).isLt))).eqv
    intro t
    simp only [termPV,slot65,decide_eq_true_eq]
  · intro x j hj
    let i : Fin (D x) := ⟨j,hj⟩
    let v := u x / 2^(j*bfWidth (k x)) % 2^bfWidth (k x)
    let a := gf2Mul (k x) v v
    have ha : (if 2*j < D x then a else gf2MulX (k x) a) ≤ 2^bfWidth (k x) := by
      split
      · exact (gf2Mul_lt _ _ _).le
      · exact (gf2MulX_lt _ _).le
    apply (Nat.mul_le_mul_right (2^((slot65 i).val*bfWidth (k x))) ha).trans
    rw [← pow_add,add_comm,← Nat.succ_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (slot65 i).isLt).trans (fit x))
lemma array_runs {r N : X → ℕ} (c : ∀ x, Fin (3^r x) → BinField (k x))
    (hk : Runs e k) (hd : Runs e (fun x => 3^r x : X → ℕ)) (hc : Runs e (fun x => packed (c x)))
    (hn : Runs e N) (hN : ∀ x, N x ≤ len (e x))
    (fit : ∀ x, 3^r x * bfWidth (k x) ≤ len (e x)) :
    Runs e (fun x => packed (array66 (k x) (r x) (c x) (N x))) := by
  let f := fun x i => packed (array66 (k x) (r x) (c x) i)
  apply Runs.loop (f := f) hn hN
  · exact hc
  · apply (round_runs (hk.up N f) (hd.up N f) (acc (F := f)) (fun _ => by positivity)
      (fun t => (fit t.1).trans (extlen e N f t))).eqv
    exact fun t => round_eq (c t.1) t.2.val
  · intro x i _
    exact (packed_lt _).trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      ((fit x).trans (by omega : len (e x) ≤ 2*len (e x)))).trans (bound_two _).le)
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
lemma horner_packed {k D : ℕ} (c : Fin D → BinField k) (z : ℕ) (h : 0 < D) :
    gf2PolyEval k (D-1) (packed c) z = natOfBinField k (∑ i, c i * (binFieldOfNat k z)^i.val) := by
  cases D with
  | zero => omega
  | succ d =>
    change gf2PolyEval k d _ _ = _
    have he : binFieldOfNat k (gf2PolyEval k d (packed c) z) = ∑ i, c i * (binFieldOfNat k z)^i.val := by
      rw [binFieldOfNat_gf2PolyEval]
      unfold fieldPolyEval
      exact sum_congr rfl (fun i _ => congrArg (fun a => a * (binFieldOfNat k z)^i.val) (digit c i))
    rw [← he,natOfBinField_binFieldOfNat,Nat.mod_eq_of_lt (gf2PolyEval_lt _ _ _ _)]
noncomputable def coords {k r : ℕ} (d m : ℕ) (c : Fin (3^r) → BinField k) (z : BinField k) :=
  (pvEval (binFieldBinomial k r) (2^d) m (∑ i, Polynomial.C (c i)*Polynomial.X^i.val) z).2
variable {A X : Type} [BitstringEncoding A] {e : X → A} {k r d z : X → ℕ}
lemma pv_runs (m : ℕ) (c : ∀ x, Fin (3^r x) → BinField (k x))
    (hk : Runs e k) (hd : Runs e (fun x => 3^r x : X → ℕ)) (hc : Runs e (fun x => packed (c x)))
    (he : Runs e d) (hz : Runs e z) (hN : ∀ x, d x * m ≤ len (e x))
    (fit : ∀ x, 3^r x * bfWidth (k x) ≤ len (e x)) :
    Runs e (fun x => packed (coords (d x) m (c x) (binFieldOfNat (k x) (z x)))) := by
  have L (x : X) := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^r x)).trans (fit x)
  have h2 (x : X) : 2 ≤ len (e x) := (Nat.le_mul_of_pos_right 2 (by positivity : 0 < 3^k x)).trans (L x)
  have hw := runs_bfWidth hk (fun x => (Nat.lt_pow_self (by decide : 1 < 3) (n := k x)).le.trans
    ((bfHalf_lt_bfWidth _).le.trans (L x))) h2
  let out := fun x => coords (d x) m (c x) (binFieldOfNat (k x) (z x))
  have each (i : Fin m) : Runs e (fun x => natOfBinField (k x) (out x i)) := by
    have arr := array_runs c hk hd hc (he.mul (Runs.const i.val)) (fun x =>
      (Nat.mul_le_mul_left _ i.isLt.le).trans (hN x)) fit
    have ev := runs_gf2PolyEval hk (hd.sub (Runs.const 1)) arr hz (fun x => by
      have hp : 0 < 3^r x := by positivity
      have := (Nat.le_mul_of_pos_right _ (bfWidth_pos (k x))).trans (fit x)
      omega) L (fun x => (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (fit x)) h2
    apply ev.eqv
    intro x
    unfold out coords
    rw [coordinate66,horner_packed _ _ (by positivity)]
  have allDigits (S : Finset (Fin m)) : Runs e (fun x =>
      ∑ i ∈ S, natOfBinField (k x) (out x i) * 2^(i.val*bfWidth (k x))) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Runs.const _
    | @insert i S hi ih =>
      apply (((each i).mul ((pow2_runs hw L h2).pow_const i.val)).add ih).eqv
      intro x
      rw [sum_insert hi,← pow_mul,mul_comm (bfWidth _) i.val]
  exact (allDigits univ).eqv (fun x => packed_sum (out x))
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
def ShapeOK (D : Shape) := Runs unary (fun w => unary (3^D.r w))
lemma sub_ok (n : ℕ) : ShapeOK (subShape n) := Runs.const (unary (3^(2*(n+1)+2)))
lemma top_ok : ShapeOK topShape := by
  let e := fun w => (4 : ℕ) * (unary w)^3
  have he := (Runs.const 4).mul ((Runs.self unary).pow_const 3)
  apply via (show Runs unary (fun w => (e w,unary w)) from he.pair (Runs.self unary))
  let E := fun w => (e w,unary w)
  have sz (w : ℕ) : 3*w+2 ≤ len (E w) := by
    have h : 2^(3*w+2) ≤ e w := by unfold e unary; rw [pow_add,mul_comm 3,pow_mul,mul_comm]; rfl
    have := Nat.lt_size.mpr h
    simp only [E,len_pair,len_nat]; omega
  have wRun : Runs E id := via ((Runs.self E).comp PT.snd) unary_dim
  have le (w : ℕ) : w ≤ len (E w) := by have := sz w; omega
  have two (w : ℕ) : 2 ≤ len (E w) := (Nat.le_add_left _ _).trans (sz w)
  have hc : Runs E (Nat.clog 3) := by
    have p := runs_pow3 (ix (e := E) (N := id)) (fun t => t.2.isLt.le.trans
      ((le t.1).trans (indlen E id t))) (fun t => (two t.1).trans (indlen E id t))
    apply Runs.find (g := fun w i => w < 3^i+1) wRun le _ ((wRun.weaken id).lt (p.add (Runs.const 1)))
    · intro w i _ hi
      rw [Nat.lt_succ_iff,← Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
      exact ⟨fun h => le_antisymm h hi,fun h => h.le⟩
    · intro w
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hd (w : ℕ) : 3^Nat.clog 3 w ≤ len (E w) := by
    cases w with
    | zero => simpa using (le_trans (by decide : 1 ≤ 2) (two 0))
    | succ w => have := pow_clog_three_le (w+1) (by omega); have := sz (w+1); omega
  exact pow2_runs (runs_pow3 hc (fun w => (Nat.lt_pow_self (by decide : 1 < 3)).le.trans (hd w)) two) hd two
variable {A X : Type} [BitstringEncoding A] {e : X → A}
lemma lift_unary {p : X → ℕ} {f : ℕ → ℕ} (hp : Runs e (fun t => unary (p t)))
    (hf : Runs unary f) : Runs e (fun t => f (p t)) := by
  obtain ⟨g,hg,eg⟩ := hf
  exact (hp.comp hg).eqv (fun t => eg (p t))
lemma unary_mul {p q : X → ℕ} (hp : Runs e (fun t => unary (p t)))
    (hq : Runs e (fun t => unary (q t))) : Runs e (fun t => unary (p t*q t)) := by
  let E := fun t => (unary (p t),unary (q t))
  apply via (hp.pair hq)
  have a := (Runs.self E).comp PT.fst
  have b := lift_unary ((Runs.self E).comp PT.snd) unary_dim
  have h (t : X) (n : ℕ) (hn : unary n ≤ unary (p t) ∨ unary n ≤ unary (q t)) : n ≤ len (E t) := by
    simp only [E,len_pair,len_nat]
    rcases hn with h|h <;> have := Nat.lt_size.mpr h <;> omega
  apply (a.pow b (fun t => h t _ (Or.inr le_rfl))
    (fun t => Nat.pow_le_pow_right (by decide) (h t _ (Or.inl le_rfl)))).eqv
  intro t
  exact (pow_mul 2 (p t) (q t)).symm
lemma unary_level : Runs unary level := by
  let E := fun w => (unary (3^level w),unary w)
  apply via (scale_run.pair (Runs.self unary))
  have s := lift_unary ((Runs.self E).comp PT.fst) unary_dim
  have hl (w : ℕ) : 3^level w+1 ≤ len (E w) := by
    have h := Nat.lt_size.mpr (le_refl (unary (3^level w)))
    simp only [E,len_pair,len_nat]; omega
  apply (runs_natLog3 s hl (fun w => (Nat.succ_le_succ (by positivity : 0 < 3^level w)).trans (hl w))).eqv
  intro w
  exact Nat.log_pow (by decide : 1 < 3) (level w)
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
lemma input_code {k r : ℕ} (c : Fin (3^r) → BinField k) :
    ((binInputEquiv k r).symm c).val = packed c := by rfl
lemma high_seed {k : ℕ} (s : Outside k) :
    binFieldOfNat k (seedVal s / (2^3^k)^6) = s.1 := by
  obtain ⟨x,rfl⟩ := (binSeedEquiv k k).surjective s
  unfold seedVal
  rw [Equiv.symm_apply_apply,← pow_mul,mul_comm (3^k) 6]
  exact decode_field k ((finPow2ProdEquiv (2*3^k) (6*3^k) x).1)
def pvDepth (w : ℕ) := bfWidth (level w)-4*Nat.clog 2 w
noncomputable def pvData (D : Shape) (m : ℕ) (t : State D) :=
  coords (pvDepth t.1) m (D.pad t.1 t.2.2) t.2.1.1
set_option maxHeartbeats 800000 in
lemma pv_data_runs {D : Shape} (ok : ShapeOK D) (m : ℕ) :
    Runs (code D) (fun t => packed (pvData D m t)) := by
  let E := code D
  have q := Runs.self E
  have w : Runs E (fun t => unary t.1) := q.comp PT.fst
  have b : Runs E (fun t => unary (3^level t.1)) := lift_unary (p := fun t : State D => t.1) (f := fun w => unary (3^level w)) w scale_run
  have lenB := lift_unary b unary_dim
  have c : Runs E (fun t => packed (D.pad t.1 t.2.2)) :=
    ((q.comp PT.snd).comp PT.fst).eqv (fun t => input_code _)
  have k := lift_unary w unary_level
  have d : Runs E (fun t => pvDepth t.1) := ((Runs.const 2).mul lenB).sub
    ((Runs.const 4).mul ((((lift_unary w unary_dim).sub (Runs.const 1)).size).eqv
      (fun t => (clog_size t.1).symm)))
  have z := ((q.comp PT.snd).comp PT.snd).div (b.pow_const 6)
  have dim : Runs E (fun t => unary (3^D.r t.1)) := lift_unary (p := fun t : State D => t.1) (f := fun w => unary (3^D.r w)) w ok
  have deg := lift_unary dim unary_dim
  have bw : Runs E (fun t => unary (bfWidth (level t.1))) := by
    apply (b.pow_const 2).eqv
    intro t; unfold unary bfWidth; rw [← pow_mul,mul_comm (3^_) 2]
  have data := unary_mul dim bw
  let big := fun t : State D => unary (3^D.r t.1 * bfWidth (level t.1)) * (unary (bfWidth (level t.1)))^m
  let P := fun t => (big t,E t)
  have lift {B : Type} [BitstringEncoding B] {f : State D → B} (h : Runs E f) : Runs P f :=
    via ((Runs.self P).comp PT.snd) h
  have room (t : State D) : 3^D.r t.1 * bfWidth (level t.1) + bfWidth (level t.1)*m ≤ len (P t) := by
    have key : 2^(3^D.r t.1 * bfWidth (level t.1) + bfWidth (level t.1)*m) ≤ big t := by
      unfold big unary; rw [pow_add,pow_mul 2 (bfWidth _) m]
    have := Nat.lt_size.mpr key
    simp only [P,len_pair,len_nat]; omega
  apply via (show Runs E P from (data.mul (bw.pow_const m)).pair q)
  apply (pv_runs (e := P) (k := fun t : State D => level t.1) (d := fun t => pvDepth t.1) m (r := fun t => D.r t.1) (fun t => D.pad t.1 t.2.2) (lift k) (lift deg)
    (lift c) (lift d) (lift z) (fun t => (Nat.mul_le_mul_right m (Nat.sub_le _ _)).trans
      ((Nat.le_add_left _ _).trans (room t))) (fun t => (Nat.le_add_right _ _).trans (room t))).eqv
  intro t
  change packed (coords (pvDepth t.1) m (D.pad t.1 t.2.2)
    (binFieldOfNat _ (seedVal t.2.1 / (2^3^level t.1)^6))) = _
  rw [high_seed]; rfl
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
abbrev chunk (k T : ℕ) := 8*(2*3^(k+T))
noncomputable def branchE (k T : ℕ) : Fin (2^chunk k T) ≃ Branch k T :=
  (finPow2VecEquiv 8 (2*3^(k+T))).trans
    (Equiv.arrowCongr (Equiv.refl _) (explicitTowerBlockEquiv k T 0 (Nat.zero_le _)))
noncomputable def branchVal {k T : ℕ} (v : Branch k T) := ((branchE k T).symm v).val
lemma branch_pad_val {k T : ℕ} (v : Branch k T) :
    ((binInputEquiv k (T+2)).symm (branchPad k T v)).val = branchVal v := by
  have h : chunk k T ≤ 2*3^(k+(T+2)) := by
    unfold chunk; rw [← Nat.add_assoc,pow_add _ _ 2]; norm_num; omega
  exact congrArg Fin.val ((binInputEquiv k (T+2)).symm_apply_apply
    (Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) h) ((branchE k T).symm v)))
lemma pv_low {k T : ℕ} (c : Fin (24*3^T) → BinField k) :
    branchVal ((splitPV k T c).2) = packed c % 2^chunk k T := by
  unfold branchVal
  rw [show (splitPV k T c).2 = branchE k T ⟨packed c % 2^chunk k T,Nat.mod_lt _ (by positivity)⟩ from rfl,
    Equiv.symm_apply_apply]
lemma pv_high {k T : ℕ} (c : Fin (24*3^T) → BinField k) (j : Fin 2) :
    branchVal ((splitPV k T c).1 j) = packed c / 2^chunk k T / (2^chunk k T)^j.val % 2^chunk k T := by
  let y := (finPow2ProdEquiv (2*chunk k T) (chunk k T)
    (finPow2Cast (by unfold chunk; rw [pow_add]; ring) ((finPow2BinFieldVecEquiv k (24*3^T)).symm c))).1
  change ((branchE k T).symm (branchE k T (finPow2VecEquiv 2 (chunk k T) y j))).val = _
  rw [Equiv.symm_apply_apply,finPow2VecEquiv_apply,mul_comm j.val,pow_mul 2 (chunk k T) j.val]
  rfl
lemma block_val {k T : ℕ} (v : Branch k T) (j : Fin 8) :
    packed (k := k) (D := 3^T) (v j) = branchVal v / (2^(2*3^(k+T)))^j.val % 2^(2*3^(k+T)) := by
  obtain ⟨x,rfl⟩ := (branchE k T).surjective v
  unfold branchVal
  rw [Equiv.symm_apply_apply,← pow_mul,mul_comm _ j.val,← finPow2VecEquiv_apply]
  let u := finPow2VecEquiv 8 (2*3^(k+T)) x j
  exact congrArg Fin.val ((explicitTowerBlockEquiv k T 0 (Nat.zero_le _)).symm_apply_apply u)
abbrev blocksN (T : ℕ) := 24*3^T
noncomputable def chunks (D : Shape) (T : ℕ) (t : State D) :=
  splitPV (level t.1) T (pvData D (blocksN T) t)
lemma base_runs (D : Shape) : Runs (code D) (fun t => 2^3^level t.1 : State D → ℕ) :=
  lift_unary (p := fun t : State D => t.1) (f := fun w => unary (3^level w))
    ((Runs.self (code D)).comp PT.fst) scale_run
lemma block_base_runs (D : Shape) (T : ℕ) : Runs (code D) (fun t => 2^(2*3^(level t.1+T)) : State D → ℕ) := by
  apply ((base_runs D).pow_const (2*3^T)).eqv
  intro t; rw [← pow_mul,pow_add 3]; congr 1; ring
lemma chunk_runs (D : Shape) (T : ℕ) : Runs (code D) (fun t => 2^chunk (level t.1) T : State D → ℕ) := by
  apply ((block_base_runs D T).pow_const 8).eqv
  intro t; unfold chunk; rw [← pow_mul,mul_comm _ 8]
set_option maxRecDepth 2000 in
lemma child_runs {D : Shape} (ok : ShapeOK D) (n : ℕ) (j : Fin 2) :
    Runs (code D) (fun t => (code (subShape n) (next D n j t)).2.1) := by
  let T := 2*(n+1)
  have b := chunk_runs D T
  apply ((((pv_data_runs ok (blocksN T)).div b).div (b.pow_const j.val)).mod b).eqv
  intro t
  exact (pv_high (k := level t.1) (T := T) (pvData D (blocksN T) t) j).symm.trans
    (branch_pad_val ((chunks D T t).1 j)).symm
lemma block_runs {D : Shape} (ok : ShapeOK D) (T : ℕ) (j : Fin 8) :
    Runs (code D) (fun t => packed (k := level t.1) (D := 3^T) ((chunks D T t).2 j)) := by
  have b := block_base_runs D T
  have v : Runs (code D) (fun t => branchVal ((chunks D T t).2)) :=
    ((pv_data_runs ok (blocksN T)).mod (chunk_runs D T)).eqv (fun t => (pv_low _).symm)
  exact ((v.div (b.pow_const j.val)).mod b).eqv (fun t => (block_val _ j).symm)
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset
namespace OMA.LeafB.Majority.Poly.Recur
lemma bits_val {b : ℕ} (x : Fin (2^b)) : natOfBits (natToBitsEquiv b x) = x.val := by
  have h := expand_digits x.val 1 b
  simp only [mul_one,pow_one,Nat.mod_eq_of_lt x.isLt] at h
  unfold natOfBits
  refine Eq.trans ?_ h
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change (if x.val / 2^i.val % 2 = 1 then (1 : ZMod 2) else 0).val * _ = _
  split
  · simp_all only [ZMod.val_one]
  · rw [ZMod.val_zero]; congr 1; omega
lemma seed_sum {k : ℕ} (u : Inside k) :
    (∑ i, natOfBits (u i) * (2^3^k)^i.val) = seedVal (reseed k u) := by
  let e := (finPow2VecEquiv 8 (3^k)).trans (Equiv.arrowCongr (Equiv.refl _) (natToBitsEquiv _))
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [seed_inside]
  change _ = (e.symm (e x)).val
  rw [Equiv.symm_apply_apply]
  have h := expand_digits x.val (3^k) 8
  rw [Nat.mod_eq_of_lt x.isLt,← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  change natOfBits (natToBitsEquiv _ (finPow2VecEquiv 8 (3^k) x i)) * _ = _
  rw [bits_val,finPow2VecEquiv_apply,← pow_mul,mul_comm (3^k) i.val]
lemma low_seed {k : ℕ} (s : Outside k) :
    let l := 2^bfWidth k
    let u := seedVal s % 2^(6*3^k)
    (binFieldOfNat k (u / (l*l)),binFieldOfNat k (u % (l*l) / l),binFieldOfNat k (u % (l*l) % l)) = s.2 := by
  obtain ⟨x,rfl⟩ := (binSeedEquiv k k).surjective s
  dsimp only [seedVal]
  rw [Equiv.symm_apply_apply,← pow_add]
  let y := (finPow2ProdEquiv (bfWidth k) (6*3^k) x).2
  let t := finPow2Cast (show 6*3^k = bfWidth k + (bfWidth k + bfWidth k) by unfold bfWidth; ring) y
  let p := finPow2ProdEquiv (bfWidth k) (bfWidth k + bfWidth k) t
  let q := finPow2ProdEquiv (bfWidth k) (bfWidth k) p.2
  exact Prod.ext (decode_field k p.1) (Prod.ext (decode_field k q.1) (decode_field k q.2))
lemma block_hash {k T : ℕ} (s : Outside k) (x : TowerBlock k T 0) :
    let l := 2^bfWidth k
    let u := seedVal s % 2^(6*3^k)
    gf2TruncExt k (3^T-1) (3^k) (u/(l*l)) (u%(l*l)/l) (u%(l*l)%l) (packed (k := k) (D := 3^T) x) =
      natOfBits (towerBlockExt k T 0 s.2 x) := by
  dsimp only
  rw [gf2TruncExt_eq_natOfBits _ _ _ (bfHalf_lt_bfWidth k).le,low_seed s]
  unfold towerBlockExt
  congr 2
  funext i
  exact digit (k := k) (D := 3^T) x ⟨i.val,by
    have hi := i.isLt
    have hp : 0 < 3^T := by positivity
    omega⟩
end OMA.LeafB.Majority.Poly.Recur
end
section
open ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA Finset Filter
namespace OMA.LeafB.Majority.Poly.Recur
lemma hash_runs {D : Shape} (ok : ShapeOK D) (T : ℕ) (i : Fin 8) :
    Runs (code D) (fun t => natOfBits (towerBlockExt (level t.1) T 0 t.2.1.2 ((chunks D T t).2 i))) := by
  let E := code D
  have w : Runs E (fun t => unary t.1) := (Runs.self E).comp PT.fst
  have k := lift_unary w unary_level
  have b := base_runs D
  have h := lift_unary (p := fun t : State D => 3^level t.1) b unary_dim
  have l : Runs E (fun t => 2^bfWidth (level t.1) : State D → ℕ) := by
    apply (b.pow_const 2).eqv
    intro t; unfold bfWidth; rw [← pow_mul,mul_comm (3^_) 2]
  have u := (((Runs.self E).comp PT.snd).comp PT.snd).mod (b.pow_const 6)
  have ll := l.mul l
  let P := fun t : State D => (2^(2*3^(level t.1+T)),E t)
  have lift {f : State D → ℕ} (hf : Runs E f) : Runs P f := via ((Runs.self P).comp PT.snd) hf
  have fit (t : State D) : 3^T * bfWidth (level t.1) ≤ len (P t) := by
    have hh := Nat.lt_size.mpr (le_refl ((2:ℕ)^(2*3^(level t.1+T))))
    rw [show 3^T * bfWidth (level t.1) = 2*3^(level t.1+T) by unfold bfWidth; rw [pow_add]; ring]
    simp only [P,len_pair,len_nat]; omega
  have L (t : State D) := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^T)).trans (fit t)
  apply via (show Runs E P from (block_base_runs D T).pair (Runs.self E))
  apply (runs_gf2TruncExt (lift k) (Runs.const (3^T-1)) (lift h) (lift (u.div ll))
    (lift ((u.mod ll).div l)) (lift ((u.mod ll).mod l)) (lift (block_runs ok T i))
    (fun t => by
      have := (Nat.le_mul_of_pos_right _ (bfWidth_pos (level t.1))).trans (fit t)
      have : 0 < 3^T := by positivity
      omega) L (fun t => (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (fit t))
    (fun t => (bfHalf_lt_bfWidth _).le.trans (L t))
    (fun t => (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^level t.1)).trans (L t))).eqv
  intro t
  rw [← block_hash]
  dsimp only [E,code,id]
  rw [← pow_mul 2 _ 6,mul_comm _ 6]
lemma step_runs {D : Shape} (ok : ShapeOK D) (n : ℕ) : StepCost D n := by
  let T := 2*(n+1)
  have sums (S : Finset (Fin 8)) : Runs (code D) (fun t =>
      ∑ i ∈ S, natOfBits ((node D n t).1 i) * (2^3^level t.1)^i.val) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Runs.const _
    | @insert i S hi ih =>
      apply (((hash_runs ok T i).mul ((base_runs D).pow_const i.val)).add ih).eqv
      intro t; rw [sum_insert hi]; rfl
  have seed := (sums univ).eqv (fun t => seed_sum (node D n t).1)
  intro j
  exact (((Runs.self (code D)).comp PT.fst).pair ((child_runs ok n j).pair seed))
theorem tree_cost : TreeCost := treeCost_of_steps (step_runs top_ok) (fun n => step_runs (sub_ok _) n)
theorem output_cost (a k : ℕ) : OutputCost a k := output_of_tree tree_cost a k
end OMA.LeafB.Majority.Poly.Recur
end
section
open Filter Finset ComplexityTheory
namespace OMA.LeafB.Majority.Poly.Recur
private theorem flat_bound {n k q d : ℕ} {E : Fin n → Fin k → Fin q} {eps : ℝ}
    (h : FlatSeededExtractor E d eps) (S : Finset (Fin n)) (hs : d ≤ S.card) (T : Finset (Fin q)) :
    |(∑ x ∈ S, ((univ.filter fun i => E x i ∈ T).card:ℝ))*q-(S.card:ℝ)*k*T.card| ≤ eps*S.card*k*q := by
  have hit (x : Fin n) : seedHits E T x = (univ.filter fun i => E x i ∈ T).card := by
    unfold seedHits
    congr 1
    ext i
    simp only [mem_filter]
  simpa only [Fintype.card_fin,hit] using h S hs T
set_option maxHeartbeats 800000 in
theorem flat_pt : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro _ a k C hc
  refine ⟨exponent (depth C),fun w => output C w (Nat.log 2 (rawSize (a+1) C k w)),?_,?_⟩
  · obtain ⟨g,hg,eg⟩ := output_cost a k C hc
    exact ⟨g,hg,fun z y i => eg z y i⟩
  filter_upwards [output_flat C] with w he
  have h : rawSize (a+1) C k w ≤ 2^(C*Nat.clog 2 w) := Nat.div_le_self _ _
  have flat := he _ ((Nat.log_mono_right h).trans (by rw [Nat.log_pow (by decide : 1 < 2)]))
  intro S hS T
  exact flat_bound flat S hS T
end OMA.LeafB.Majority.Poly.Recur
theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := OMA.LeafB.Majority.Poly.Recur.flat_pt
end
end Leaf14
end

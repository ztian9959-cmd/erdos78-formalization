module

public import Mod2y15_Strong

@[expose] public section


namespace Erdos78CZ16
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty B]

theorem joint_seed_prob (μ : FinDist X) (ν : FinDist Y) (g : X → Y → A) (y : Y) (a : A) :
    ((μ.prod ν).map (fun z => (z.2,g z.1 z.2))).prob (y,a) =
      ν.prob y * (μ.map (fun x => g x y)).prob a := by
  simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single y]
  · by_cases h : g x y = a <;> simp [h,mul_comm]
  · intro z _ hz
    simp [hz]
  · simp

theorem joint_gap_average (μ : FinDist X) (ν : FinDist Y) (g : X → Y → A × B) :
    gapToUniform (μ.prod ν) (fun z => ((z.2,(g z.1 z.2).1),(g z.1 z.2).2)) =
    ∑ y, ν.prob y * gapToUniform μ (fun x => g x y) := by
  let real := (μ.prod ν).map (fun z => ((z.2,(g z.1 z.2).1),(g z.1 z.2).2))
  have hr (y : Y) (a : A) (b : B) : real.prob ((y,a),b) =
      ν.prob y * (μ.map (fun x => g x y)).prob (a,b) := by
    rw [← joint_seed_prob]
    simp only [real, FinDist.map, Finset.sum_filter, Prod.mk.injEq, and_assoc]
    apply Finset.sum_congr rfl
    intro z _
    cases hh : g z.1 z.2
    simp
  unfold gapToUniform FinDist.tvd
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold real at hr
  have hs := joint_seed_prob μ ν (fun x y => (g x y).1) y a
  simp only [FinDist.prod] at hr hs ⊢
  rw [hr, hs, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (ν.nonneg y)]

theorem seed_bad_density [Nonempty Y] (μ : FinDist X) (g : X → Y → A × B)
    (ε τ : ℝ) (ht : 0 < τ)
    (h : gapToUniform (μ.prod FinDist.univUniform)
      (fun z => ((z.2,(g z.1 z.2).1),(g z.1 z.2).2)) ≤ ε) :
    ((Finset.univ.filter (fun y => τ < gapToUniform μ (fun x => g x y))).card : ℝ) /
      Fintype.card Y ≤ ε / τ := by
  rw [joint_gap_average] at h
  apply markov_bad_seed_density_le _ _ _ (fun y => FinDist.tvd_nonneg _ _) ht
  rw [Finset.mul_sum]
  exact h

/-- The same good seeds work for every allowed local choice, since
a tampering function may choose its alternative separately at each seed. -/
theorem simultaneous_seed_density [Nonempty Y] {I : Type}
    (μ : FinDist X) (g : I → X → Y → A × B) (ok : Y → I → Prop)
    (possible : ∀ y, ∃ i, ok y i) (ε τ : ℝ) (ht : 0 < τ)
    (h : ∀ f : Y → I, (∀ y, ok y (f y)) →
      gapToUniform (μ.prod FinDist.univUniform)
        (fun z => ((z.2,(g (f z.2) z.1 z.2).1),(g (f z.2) z.1 z.2).2)) ≤ ε) :
    ∃ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / τ ∧
      ∀ y, y ∉ Bad → ∀ i, ok y i → gapToUniform μ (fun x => g i x y) ≤ τ := by
  classical
  let err := fun y i => gapToUniform μ (fun x => g i x y)
  have sel : ∀ y, ∃ i, ok y i ∧ (∀ j, ok y j → τ < err y j → τ < err y i) := by
    intro y
    by_cases he : ∃ i, ok y i ∧ τ < err y i
    · obtain ⟨i,hi,he⟩ := he
      exact ⟨i,hi,fun _ _ _ => he⟩
    obtain ⟨i,hi⟩ := possible y
    exact ⟨i,hi,fun j hj hj' => False.elim (he ⟨j,hj,hj'⟩)⟩
  choose f hf hm using sel
  refine ⟨_,seed_bad_density μ (fun x y => g (f y) x y) ε τ ht (h f hf),?_⟩
  intro y hy i hi
  exact le_of_not_gt fun he => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm y i hi he⟩)

end Erdos78CZ16

end

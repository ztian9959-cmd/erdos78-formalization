module

public import Mod2y9_Reserve

@[expose] public section


namespace Erdos78CZ16

variable {Ω H A B : Type} [Fintype Ω] [Fintype H] [DecidableEq H]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B]

noncomputable def branchDist (μ : FinDist Ω) (T : Ω → H) (h : H) : FinDist Ω :=
  if hp : 0 < marginalProb μ T h then condDist μ T h hp else μ

theorem map_branch_sum (μ : FinDist Ω) (T : Ω → H) (f : Ω → A) (a : A) :
    (μ.map f).prob a = ∑ h, marginalProb μ T h * ((branchDist μ T h).map f).prob a := by
  change μ.event (fun x => f x = a) = _
  rw [law_of_total_prob μ T]
  apply Finset.sum_congr rfl
  intro h _
  unfold branchDist
  split_ifs with hp
  · rfl
  · rw [le_antisymm (le_of_not_gt hp) (marginalProb_nonneg μ T h), zero_mul]

noncomputable def gapToUniform (μ : FinDist Ω) (f : Ω → A × B) : ℝ :=
  (μ.map f).tvd ((μ.map (fun x => (f x).1)).prod FinDist.univUniform)

theorem gap_branch_le (μ : FinDist Ω) (T : Ω → H) (f : Ω → A × B) :
    gapToUniform μ f ≤ ∑ h, marginalProb μ T h * gapToUniform (branchDist μ T h) f := by
  let u := FinDist.univUniform (α := B)
  let D := fun (ν : FinDist Ω) (p : A × B) =>
    (ν.map f).prob p - (ν.map (fun x => (f x).1)).prob p.1 * u.prob p.2
  change (1/2:ℝ) * ∑ p, |D μ p| ≤
    ∑ h, marginalProb μ T h * ((1/2:ℝ) * ∑ p, |D (branchDist μ T h) p|)
  calc
    _ ≤ (1/2:ℝ) * ∑ p, ∑ h, marginalProb μ T h * |D (branchDist μ T h) p| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro p _
      have he : D μ p = ∑ h, marginalProb μ T h * D (branchDist μ T h) p := by
        unfold D
        rw [map_branch_sum μ T f, map_branch_sum μ T (fun x => (f x).1), Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ => by ring
      rw [he]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      exact Finset.sum_le_sum fun h _ => by rw [abs_mul, abs_of_nonneg (marginalProb_nonneg μ T h)]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum]; ring

/-- Bad histories are charged once, after all iterations. -/
theorem gap_good_bad (μ : FinDist Ω) (T : Ω → H) (f : Ω → A × B)
    (Bad : H → Prop) [DecidablePred Bad] (ε : ℝ) (he : 0 ≤ ε)
    (good : ∀ h, ∀ hp : 0 < marginalProb μ T h, ¬ Bad h →
      gapToUniform (condDist μ T h hp) f ≤ ε) :
    gapToUniform μ f ≤ ε + (μ.map T).event Bad := by
  refine (gap_branch_le μ T f).trans ?_
  calc
    _ ≤ ∑ h, (marginalProb μ T h * ε + if Bad h then marginalProb μ T h else 0) := by
      apply Finset.sum_le_sum
      intro h _
      have nn := marginalProb_nonneg μ T h
      by_cases hb : Bad h
      · rw [if_pos hb]
        have ht : gapToUniform (branchDist μ T h) f ≤ 1 := tvd_le_one _ _
        nlinarith [mul_le_mul_of_nonneg_left ht nn, mul_nonneg nn he]
      rw [if_neg hb, add_zero]
      by_cases hp : 0 < marginalProb μ T h
      · unfold branchDist
        rw [dif_pos hp]
        exact mul_le_mul_of_nonneg_left (good h hp hb) nn
      rw [le_antisymm (le_of_not_gt hp) nn, zero_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_marginalProb, one_mul,
        FinDist.event, Finset.sum_filter]
      rfl

theorem iter_bad_outside (μ : FinDist Ω) (T : Ω → H) (f : Ω → A × B)
    (Bad : H → Prop) [DecidablePred Bad] (j : ℕ) (p δ : ℝ)
    (hb : (μ.map T).event Bad ≤ δ)
    (good : ∀ h, ∀ hp : 0 < marginalProb μ T h, ¬ Bad h →
      ∃ η Δ : ℝ, η ≤ (2:ℝ)^(-p) ∧ Δ ≤ 7*(2:ℝ)^(-p) ∧
        gapToUniform (condDist μ T h hp) f ≤ 3^j * (η + Δ)) :
    gapToUniform μ f ≤ (2:ℝ)^(-(p-3-2*j)) + δ := by
  refine le_trans (gap_good_bad μ T f Bad _ (by positivity : 0 ≤ (2:ℝ)^(-(p-3-2*j))) ?_)
    (add_le_add le_rfl hb)
  intro h hp hn
  obtain ⟨η,Δ,hη,hΔ,hd⟩ := good h hp hn
  exact hd.trans (iter_bits j p η Δ hη hΔ)

omit [Fintype H] in
/-- High-mass rectangular histories preserve both source entropy bounds. -/
theorem rect_entropy_branch {X Y : Type} [Fintype X] [Fintype Y]
    (μ : FinDist X) (ν : FinDist Y) (T : X × Y → H) (hr : IsRectMap T)
    (K L K' L' τ : ℝ) (hx : μ.HasMinEntropy K) (hy : ν.HasMinEntropy L)
    (ht : 0 < τ) (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-K')) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-L'))
    (h : H) (hp : τ ≤ marginalProb (μ.prod ν) T h) :
    ∃ ρ : FinDist X, ∃ σ : FinDist Y, ρ.HasMinEntropy K' ∧ σ.HasMinEntropy L' ∧
      condDist (μ.prod ν) T h (ht.trans_le hp) = ρ.prod σ := by
  classical
  obtain ⟨P,Q,hpq⟩ := hr
  rw [marginalProb_rectMap μ ν T P Q hpq h] at hp
  have h1 := hp.trans (mul_le_of_le_one_right (μ.event_nonneg _) (ν.event_le_one _))
  have h2 := hp.trans (mul_le_of_le_one_left (ν.event_nonneg _) (μ.event_le_one _))
  refine ⟨_,_,condPredDist_minEntropy μ _ (ht.trans_le h1) K K' τ hx h1 ht hdx,
    condPredDist_minEntropy ν _ (ht.trans_le h2) L L' τ hy h2 ht hdy,?_⟩
  exact condDist_rectMap_prod μ ν T P Q hpq h _

theorem bad_or_rare (μ : FinDist Ω) (T : Ω → H)
    (Bad : H → Prop) [DecidablePred Bad] (τ : ℝ) (ht : 0 < τ) :
    (μ.map T).event (fun h => Bad h ∨ marginalProb μ T h < τ) ≤
      (μ.map T).event Bad + Fintype.card H * τ := by
  classical
  unfold FinDist.event
  simp only [Finset.sum_filter]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  change (if Bad h ∨ marginalProb μ T h < τ then marginalProb μ T h else 0) ≤
    (if Bad h then marginalProb μ T h else 0) + τ
  by_cases hb : Bad h
  · simp [hb,ht.le]
  by_cases hl : marginalProb μ T h < τ
  · simp [hb,hl,hl.le]
  simp [hb,hl,ht.le]

theorem iter_rect_bound {X Y : Type} [Fintype X] [Fintype Y]
    (μ : FinDist X) (ν : FinDist Y) (T : X × Y → H) (hr : IsRectMap T)
    (f : X × Y → A × B) (Bad : H → Prop) [DecidablePred Bad]
    (K L K' L' τ : ℝ) (hx : μ.HasMinEntropy K) (hy : ν.HasMinEntropy L)
    (ht : 0 < τ) (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-K')) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-L'))
    (j : ℕ) (p : ℝ)
    (good : ∀ h, ∀ hp : 0 < marginalProb (μ.prod ν) T h, ¬ Bad h →
      ∀ ρ : FinDist X, ∀ σ : FinDist Y, ρ.HasMinEntropy K' → σ.HasMinEntropy L' →
      condDist (μ.prod ν) T h hp = ρ.prod σ →
      ∃ η Δ : ℝ, η ≤ (2:ℝ)^(-p) ∧ Δ ≤ 7*(2:ℝ)^(-p) ∧
        gapToUniform (ρ.prod σ) f ≤ 3^j * (η + Δ)) :
    gapToUniform (μ.prod ν) f ≤ (2:ℝ)^(-(p-3-2*j)) +
      (((μ.prod ν).map T).event Bad + Fintype.card H * τ) := by
  refine iter_bad_outside _ _ _ _ j p _ (bad_or_rare (μ.prod ν) T Bad τ ht) ?_
  intro h hp hn
  obtain ⟨hb,hh⟩ := not_or.mp hn
  obtain ⟨ρ,σ,hρ,hσ,eq⟩ :=
    rect_entropy_branch μ ν T hr K L K' L' τ hx hy ht hdx hdy h (le_of_not_gt hh)
  rw [eq]
  exact good h hp hb ρ σ hρ hσ eq

end Erdos78CZ16

end

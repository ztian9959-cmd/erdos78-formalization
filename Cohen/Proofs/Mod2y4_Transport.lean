module

public import Mod2y3_TrevisanBinField
public import Mod2x_CGL_Security

@[expose] public section


namespace Erdos78CZ16

theorem strong_relabel {S X Y A B C : Type}
    [Fintype S] [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
    [Nonempty S] [Nonempty Y] [Nonempty A] [Nonempty C]
    [DecidableEq S] [DecidableEq Y] [DecidableEq A] [DecidableEq C]
    (s : A ≃ S) (x : B ≃ X) (y : Y ≃ C)
    {E : S → X → Y} {k ε : ℝ} (h : IsStrongSeededExt E k ε) :
    IsStrongSeededExt (fun a b => y (E (s a) (x b))) k ε := by
  intro μ hk
  let ν : FinDist X := ⟨fun i => μ.prob (x.symm i), fun i => μ.nonneg _,
    (Equiv.sum_comp x.symm μ.prob).trans μ.sum_eq_one⟩
  refine le_trans (le_of_eq ?_) (h ν (fun i => hk (x.symm i)))
  unfold FinDist.tvd
  congr 1
  let e := Equiv.prodCongr s y.symm
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨a,c⟩
  change _ = |(strongExtDist ν E).prob (s a, y.symm c) - _|
  rw [strongExtDist_prob, strongExtDist_prob]
  simp only [FinDist.univUniform, Fintype.card_congr e, Fintype.card_congr s,
    Finset.sum_filter]
  have he : (∑ b : B, if y (E (s a) (x b)) = c then μ.prob b else 0) =
      ∑ i : X, if E (s a) i = y.symm c then ν.prob i else 0 := by
    refine Fintype.sum_equiv x _ _ ?_
    intro b
    simp [ν, Equiv.eq_symm_apply]
  rw [he]

/-- Necessary separation for the Trevisan W1 certificate, not a lower
bound on the actual statistical distance. F is the source field size. -/
theorem w1_field_separation {F d γ ε B : ℝ}
    (hf : 0 < F) (hd : 1 ≤ d) (hg : 0 < γ) (hb : 1 ≤ B)
    (hcode : d / F ≤ γ ^ 4 / 32)
    (he : γ ≤ ε) (hbudget : (3 + B) * ε < 1) :
    32 * B ^ 4 < F := by
  have hsmall : B * γ < 1 := lt_of_le_of_lt
    (mul_le_mul (by linarith : B ≤ 3+B) he hg.le (by linarith)) hbudget
  have hp : (B * γ) ^ 4 < 1 := pow_lt_one₀ (by positivity) hsmall (by decide)
  rw [mul_pow] at hp
  have hc := (div_le_div_iff₀ hf (by norm_num : (0:ℝ) < 32)).mp hcode
  calc
    32 * B ^ 4 ≤ (γ ^ 4 * F) * B ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B ^ 4 * γ ^ 4 * F := by ring
    _ < F := mul_lt_of_lt_one_left hf hp

theorem cgl_w1_budget (s q u r t H : ℕ)
    {dt dl dq w x z y : ℝ} (ht : 0 ≤ dt) (hl : 0 ≤ dl) (hq : 0 ≤ dq)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (h : cglRoundDelta s q u r t H dt dl dq w x z y < 1) :
    (3 + (u : ℝ) ^ t) * w < 1 := by
  unfold cglRoundDelta at h
  dsimp only at h
  apply lt_of_le_of_lt _ h
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ hz
  apply le_add_of_le_of_nonneg _ hx
  exact le_add_of_nonneg_left (by positivity)

/-- Seed cardinality for the design in trevisanBinField_strong. -/
theorem w1_seed_dominates_field (k kd : ℕ) :
    2 ^ (2 * 3 ^ k) ≤
      Fintype.card (Fin (2 * (2 * 3 ^ k) * 2 ^ (2 * 3 ^ kd)) → ZMod 2) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 2 * 3 ^ k ≤ 2 * (2 * 3 ^ k))
    (Nat.le_mul_of_pos_right _ (by positivity))

end Erdos78CZ16

end

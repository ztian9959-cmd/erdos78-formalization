module

public import Mod2y8_BitBounds
public import Mod2m_ConcreteFlipFlop
public import Mod2i_ConcreteTnmExt

@[expose] public section


namespace Erdos78CZ16

/-- The history can use X and the non-reserved part of the seed. -/
theorem reserve_rect {X Z Q H : Type} {T : X × Z → H} (ht : IsRectMap T) :
    IsRectMap (fun p : X × (Z × Q) => T (p.1,p.2.1)) := by
  obtain ⟨A,B,h⟩ := ht
  exact ⟨A, fun τ z => B τ z.1, fun x z τ => h x z.1 τ⟩

theorem reserve_exact {X Z Q H : Type}
    [Fintype X] [Fintype Z] [Fintype Q] [Fintype H] [Nonempty Q]
    [DecidableEq X] [DecidableEq Z] [DecidableEq Q] [DecidableEq H]
    (μ : FinDist X) (ν : FinDist Z) (T : X × Z → H) :
    let ρ := μ.prod (ν.prod (FinDist.univUniform (α := Q)))
    let U := fun p : X × (Z × Q) => T (p.1,p.2.1)
    FinDist.tvd (ρ.map (fun p => (U p,p.2.2)))
      ((ρ.map U).prod FinDist.univUniform) = 0 := by
  intro ρ U
  let σ := FinDist.univUniform (α := Q)
  have h : ρ.map (fun p => (U p,p.2.2)) = ((μ.prod ν).map T).prod σ := by
    rw [← map_prod_fst, ← map_reassoc_prod, finDist_map_comp]
    rfl
  have hm : ρ.map U = (μ.prod ν).map T := by
    have aux : ∀ (dist : FinDist H), (dist.prod σ).map Prod.fst = dist := by
      intro dist
      have he : ((dist.prod σ).map Prod.fst).prob = dist.prob := by
        funext i
        simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
        simp [← Finset.mul_sum, σ.sum_eq_one]
      generalize (dist.prod σ).map Prod.fst = τ at *
      cases τ; cases dist; congr
    rw [← aux ((μ.prod ν).map T), ← h, finDist_map_comp]
    rfl
  rw [h, hm]
  simp [FinDist.tvd, σ]

/-- A public deterministic label can separate at most one seed per label
from every different seed. -/
theorem public_advice_limit {S : Type} [Fintype S] (a : ℕ)
    (adv : S → Fin a → Bool) (G : Finset S)
    (h : ∀ s ∈ G, ∀ z, z ≠ s → adv z ≠ adv s) : G.card ≤ 2^a := by
  classical
  have hi : Set.InjOn adv (G : Set S) := by
    intro s hs z hz he
    exact Classical.byContradiction fun hn => h z hz s hn he
  rw [← Finset.card_image_of_injOn hi]
  simpa using Finset.card_le_univ (G.image adv)

/-- An independently sampled evaluation point, against fixed alternatives. -/
theorem advice_field_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d t : ℕ} (x : Fin (d+1) → F) (y : Fin t → Fin (d+1) → F)
    (hne : ∀ i, y i ≠ x) (μ : FinDist F) (δ : ℝ)
    (hμ : μ.tvd FinDist.univUniform ≤ δ) :
    μ.event (fun r : F => ∃ i, fieldPolyEval (y i) r = fieldPolyEval x r) ≤ ((t*d : ℕ):ℝ) / Fintype.card F + δ := by
  classical
  let Bad := fun r : F => ∃ i, fieldPolyEval (y i) r = fieldPolyEval x r
  let S := fun i => Finset.univ.filter (fun r => fieldPolyEval (y i) r = fieldPolyEval x r)
  have hc : (Finset.univ.filter Bad).card ≤ t*d := by
    calc
      _ ≤ (Finset.univ.biUnion S).card := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      _ ≤ ∑ i, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, d := Finset.sum_le_sum fun i _ =>
        fieldPolyEval_collision_card_le _ _ (hne i)
      _ = _ := by simp
  have hu : (FinDist.univUniform (α := F)).event Bad ≤ ((t*d : ℕ):ℝ) / Fintype.card F := by
    simp only [FinDist.event, FinDist.univUniform, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hd := (le_abs_self _).trans ((μ.abs_event_sub_le_tvd FinDist.univUniform Bad).trans hμ)
  linarith

end Erdos78CZ16

end

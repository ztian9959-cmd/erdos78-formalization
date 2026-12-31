module

public import Mod2y17_GoodBits

@[expose] public section


namespace Erdos78CZ16

variable {X Y : Type} [Fintype X] [Nontrivial Y] {M t : ℕ}

theorem good_rows_restrict (μ : FinDist X) (row : X → Y → Bool)
    (s : Fin M → Y) (G : Finset (Fin M)) (hs : Set.InjOn s (G : Set (Fin M)))
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hg : ∀ j ∈ G, ∀ v : Fin t → Y, (∀ i, v i ≠ s j) →
      gapToUniform μ (fun x => (fun i => row x (v i),row x (s j))) ≤ τ)
    (I : Finset (Fin M)) (hI : I ⊆ G) (ht : I.card ≤ t+1) :
    ((μ.map (fun x j => row x (s j))).restrict I).tvd FinDist.univUniform ≤
      ((t+1:ℕ):ℝ)*τ := by
  let e : Fin I.card ≃ I := I.equivFin.symm
  let seq := fun i => s (e i).val
  have hi : Function.Injective seq := by
    intro a b he
    exact e.injective (Subtype.ext (hs (hI (e a).property) (hI (e b).property) he))
  have h := distinct_rows μ row seq hi ht τ
    (fun j => hg _ (hI (e j).property))
  let E : (I → Bool) ≃ (Fin I.card → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  rw [← tvd_map_equiv E, map_univUniform_equiv]
  unfold FinDist.restrict
  rw [finDist_map_comp, finDist_map_comp]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hτ)

theorem public_to_rows [Fintype Y] [DecidableEq Y]
    {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (μ : FinDist X) (out : X → Y → R) (bit : R → Bool)
    (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (ε τ : ℝ) (ht : 0 < τ)
    (hs : ∀ f : Fin t → Y → Y, (∀ i y, f i y ≠ y) →
      gapToUniform (μ.prod FinDist.univUniform)
        (fun z => ((z.2, fun i => out z.1 (f i z.2)),out z.1 z.2)) ≤ ε) :
    ∃ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / τ ∧
      ∀ (s : Fin M → Y) (G : Finset (Fin M)), Set.InjOn s (G : Set (Fin M)) →
      (∀ j ∈ G, s j ∉ Bad) →
      ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t+1 →
      ((μ.map (fun x j => bit (out x (s j)))).restrict I).tvd FinDist.univUniform ≤
        ((t+1:ℕ):ℝ)*τ := by
  obtain ⟨Bad,hb,hg⟩ := good_seed_bits μ out bit hbit t ε τ ht hs
  refine ⟨Bad,hb,?_⟩
  intro s G hinj havoid
  exact good_rows_restrict μ (fun x y => bit (out x y)) s G hinj τ ht.le
    (fun j hj => hg _ (havoid j hj))

end Erdos78CZ16

end

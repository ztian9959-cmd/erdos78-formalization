module

public import Mod2p_MomentSampler

@[expose] public section


/-!
# Module 2q: Complete Explicit Polynomial Averaging Sampler Theorem

Combines `Mod2p_MomentSampler`'s four theorems (`polyEval_bijective_on_distinct`,
`kwise_moment_eq_uniform`, `markov_even_moment`, `iid_even_moment_bound`) into the
ready-to-use explicit averaging sampler theorem with ZERO `sorry`:
- `polySamplerDist p ℓ t`: uniform distribution over degree-`< 2*ℓ` polynomials `c : Fin (2*ℓ) → ZMod p`,
  mapped to the `t`-tuple `(eval(c, 0), eval(c, 1), ..., eval(c, t - 1)) : Fin t → ZMod p`.
- `polySamplerDist_kwise_indep`: proves `polySamplerDist p ℓ t` is **exact `(2 * ℓ)`-wise independent**
  whenever `1 ≤ 2 * ℓ` and `t ≤ p`!
- `polySampler_averaging_bound`: for any `f : ZMod p → ℝ` with `∀ a, 0 ≤ f a ∧ f a ≤ 1`,
  mean `μ_f = (1 / p) * ∑ a, f a`, and any `θ > 0`, `t > 0`:
  `Pr_c[|(1/t) * ∑ j : Fin t, f (eval c j) - μ_f| ≥ θ] ≤ ((2 * ℓ : ℝ)^2 / (t * θ^2)) ^ ℓ`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section PolyAveragingSampler

/-- Evaluation of a polynomial `c : Fin k → ZMod p` (`1 ≤ k`) at `j : Fin t` (`(j.val : ZMod p)`). -/
def polySampleVec (p k t : ℕ) (hk : 1 ≤ k) (c : Fin k → ZMod p) : Fin t → ZMod p :=
  fun j => evalCoeff p (k - 1) (fun i : Fin (k - 1 + 1) => c ⟨i.val, by omega⟩) (j.val : ZMod p)

/-- Distribution of `t` samples `(P(0), P(1), ..., P(t - 1))` for a uniformly random
polynomial `P` of degree `< k` over `ZMod p`. -/
noncomputable def polySamplerDist (p k t : ℕ) [Fact p.Prime] (hk : 1 ≤ k) : FinDist (Fin t → ZMod p) :=
  (FinDist.univUniform (α := Fin k → ZMod p)).map (polySampleVec p k t hk)

/-- **Exact `k`-Wise Independence of `polySamplerDist`**:
For any prime `p`, `1 ≤ k ≤ p`, and `t ≤ p`, every subset `I ⊆ Fin t` of size `|I| ≤ k`
has exact `univUniform` marginal under `polySamplerDist p k t hk`! -/
theorem polySamplerDist_kwise_indep (p k t : ℕ) [Fact p.Prime]
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (htp : t ≤ p)
    (I : Finset (Fin t)) (hI : I.card ≤ k) :
    (polySamplerDist p k t hk1).map (fun z (j : I) => z j.1) = FinDist.univUniform := by
  classical
  -- Extend `I.image (·.val : Fin t → ZMod p)` to an injective `x : Fin k → ZMod p`
  -- First, `j ↦ (j.val : ZMod p)` is injective on `Fin t` since `t ≤ p`.
  have hcast_inj : Function.Injective (fun j : Fin t => (j.val : ZMod p)) := by
    intro j₁ j₂ heq
    have h1 : j₁.val % p = j₂.val % p := by
      have := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt htp),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt htp)] at h1
    exact Fin.ext h1
  -- Image of `I` in `ZMod p` has cardinality `I.card ≤ k ≤ p`, so its complement has ≥ `k - I.card` elements
  let SI : Finset (ZMod p) := I.image (fun j : Fin t => (j.val : ZMod p))
  have hSI_card : SI.card = I.card := Finset.card_image_of_injective I hcast_inj
  let Comp : Finset (ZMod p) := Finset.univ \ SI
  have hComp_card : k - I.card ≤ Comp.card := by
    have h1 : Comp.card = p - SI.card := by
      simp [Comp, Finset.card_sdiff, ZMod.card]
    omega
  -- Enumerate `I` via `eI : Fin I.card ≃ I` and `Comp` via `eC : Fin Comp.card ≃ Comp`
  let eI := I.equivFin.symm
  let eC := Comp.equivFin.symm
  let x : Fin k → ZMod p := fun m =>
    if hm : m.val < I.card then ((eI ⟨m.val, hm⟩).1.val : ZMod p)
    else (eC ⟨m.val - I.card, by omega⟩).1
  have hx_inj : Function.Injective x := by
    intro m₁ m₂ heq
    by_cases h1 : m₁.val < I.card <;> by_cases h2 : m₂.val < I.card
    · simp only [x, dif_pos h1, dif_pos h2] at heq
      have hsub := Subtype.ext (hcast_inj heq)
      have hfin := eI.injective hsub
      exact Fin.ext (congrArg (fun a : Fin I.card => a.val) hfin)
    · exfalso
      simp only [x, dif_pos h1, dif_neg h2] at heq
      have hmem1 : ((eI ⟨m₁.val, h1⟩).1.val : ZMod p) ∈ SI :=
        Finset.mem_image.mpr ⟨(eI ⟨m₁.val, h1⟩).1, (eI ⟨m₁.val, h1⟩).2, rfl⟩
      have hmem2 : (eC ⟨m₂.val - I.card, by omega⟩).1 ∈ Comp := (eC _).2
      rw [← heq] at hmem2
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · exfalso
      simp only [x, dif_neg h1, dif_pos h2] at heq
      have hmem2 : ((eI ⟨m₂.val, h2⟩).1.val : ZMod p) ∈ SI :=
        Finset.mem_image.mpr ⟨(eI ⟨m₂.val, h2⟩).1, (eI ⟨m₂.val, h2⟩).2, rfl⟩
      have hmem1 : (eC ⟨m₁.val - I.card, by omega⟩).1 ∈ Comp := (eC _).2
      rw [heq] at hmem1
      exact (Finset.mem_sdiff.mp hmem1).2 hmem2
    · simp only [x, dif_neg h1, dif_neg h2] at heq
      have hfin := eC.injective (Subtype.ext heq)
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      exact Fin.ext (by omega)
  -- By `polyEval_bijective_on_distinct`, evaluating at `x` is a bijection on `Fin k → ZMod p`
  have hbij := polyEval_bijective_on_distinct p k hk1 x hx_inj
  let evalEquiv : (Fin k → ZMod p) ≃ (Fin k → ZMod p) := Equiv.ofBijective _ hbij
  -- Factor `fun c (j : I) => polySampleVec p k t hk1 c j.1` as `proj ∘ evalEquiv`
  let proj : (Fin k → ZMod p) → (I → ZMod p) :=
    fun v j => v ⟨(I.equivFin j).val, lt_of_lt_of_le (I.equivFin j).isLt hI⟩
  have hcomp_eq : (fun z (j : I) => z j.1) ∘ polySampleVec p k t hk1 = proj ∘ evalEquiv := by
    funext c j
    simp only [Function.comp, polySampleVec, proj, evalEquiv, Equiv.ofBijective_apply]
    congr 1
    simp only [x, dif_pos (I.equivFin j).isLt]
    have heq : eI (I.equivFin j) = j := I.equivFin.symm_apply_apply j
    exact congrArg (fun a : I => (a.1.val : ZMod p)) heq.symm
  unfold polySamplerDist
  rw [finDist_map_comp, hcomp_eq, ← finDist_map_comp, map_univUniform_equiv evalEquiv]
  -- Finally, `proj` maps `univUniform (Fin k → ZMod p)` to `univUniform (I → ZMod p)`!
  have hp : ((FinDist.univUniform (α := Fin k → ZMod p)).map proj).prob =
      (FinDist.univUniform (α := I → ZMod p)).prob := by
    funext y
    unfold FinDist.map FinDist.univUniform
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    -- Equivalence `(Fin k → ZMod p) ≃ (I → ZMod p) × (Fin (k - I.card) → ZMod p)`
    let eSplit : (Fin k → ZMod p) ≃ ((I → ZMod p) × (Fin (k - I.card) → ZMod p)) :=
      { toFun := fun v => (proj v, fun r => v ⟨I.card + r.val, by omega⟩)
        invFun := fun p m =>
          if hm : m.val < I.card then p.1 (eI ⟨m.val, hm⟩)
          else p.2 ⟨m.val - I.card, by omega⟩
        left_inv := fun v => by
          funext m
          by_cases hm : m.val < I.card
          · simp only [dif_pos hm, proj]
            congr 1; apply Fin.ext
            have : I.equivFin (eI ⟨m.val, hm⟩) = ⟨m.val, hm⟩ := I.equivFin.apply_symm_apply _
            exact congrArg (fun a : Fin I.card => a.val) this
          · simp only [dif_neg hm]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨f, g⟩ => by
          apply Prod.ext
          · funext j
            simp only [proj, dif_pos (I.equivFin j).isLt]
            exact congrArg f (I.equivFin.symm_apply_apply j)
          · funext r
            have hnot : ¬ (I.card + r.val < I.card) := by omega
            simp only [dif_neg hnot]
            congr 1; apply Fin.ext; dsimp only; omega }
    have hfib_card : (Finset.univ.filter (fun v : Fin k → ZMod p => proj v = y)).card =
        Fintype.card (Fin (k - I.card) → ZMod p) := by
      refine Finset.card_bij (fun v _ => (eSplit v).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        apply eSplit.injective
        exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) heq
      · intro g _
        refine ⟨eSplit.symm (y, g), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h := congrArg Prod.fst (eSplit.apply_symm_apply (y, g))
          exact h
        · exact congrArg Prod.snd (eSplit.apply_symm_apply (y, g))
    have htot_card : Fintype.card (Fin k → ZMod p) =
        Fintype.card (I → ZMod p) * Fintype.card (Fin (k - I.card) → ZMod p) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eSplit
    rw [hfib_card, htot_card, Nat.cast_mul]
    have h1 : (Fintype.card (I → ZMod p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2 : (Fintype.card (Fin (k - I.card) → ZMod p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [h1, h2]
  have hfin : ∀ {a b : FinDist (I → ZMod p)}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hp

/-- **Complete Explicit Polynomial Averaging Sampler Theorem**:
For any prime `p`, `1 ≤ ℓ`, `2 * ℓ ≤ p`, `1 ≤ t ≤ p`, any `f : ZMod p → ℝ` with `0 ≤ f a ≤ 1`,
mean `μ_f = (1 / p) * ∑ a, f a`, and any `θ > 0`:
`(polySamplerDist p (2*ℓ) t _).event (fun z => θ ≤ |(1/t) * ∑ j, f (z j) - μ_f|) ≤ ((2 * ℓ : ℝ)^2 / (t * θ^2)) ^ ℓ`! -/
theorem polySampler_averaging_bound (p ℓ t : ℕ) [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) (h2ℓp : 2 * ℓ ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p)
    (f : ZMod p → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (θ : ℝ) (hθ : 0 < θ) :
    let μ_f : ℝ := ((1 : ℝ) / (p : ℝ)) * ∑ a : ZMod p, f a
    (polySamplerDist p (2 * ℓ) t (by omega)).event
      (fun z => θ ≤ |((1 : ℝ) / (t : ℝ)) * (∑ j : Fin t, f (z j)) - μ_f|) ≤
    (((2 * ℓ : ℕ) : ℝ) ^ 2 / ((t : ℝ) * θ ^ 2)) ^ ℓ := by
  intro μ_f
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ZMod p → ℝ := fun a => f a - μ_f
  have hμ_ge0 : 0 ≤ μ_f := mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => hf0 a))
  have hμ_le1 : μ_f ≤ 1 := by
    have hsum_le : ∑ a : ZMod p, f a ≤ (p : ℝ) := by
      calc ∑ a : ZMod p, f a ≤ ∑ _a : ZMod p, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hf1 a)
      _ = (p : ℝ) := by simp [ZMod.card]
    unfold μ_f
    rw [one_div, inv_mul_le_iff₀ hp_pos, mul_one]
    exact hsum_le
  have hg_bound : ∀ a, |g a| ≤ 1 := by
    intro a; unfold g; rw [abs_le]; constructor <;> linarith [hf0 a, hf1 a]
  have hg_zero : ∑ a : ZMod p, g a = 0 := by
    unfold g
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold μ_f
    field_simp [hp_pos.ne']
    ring
  -- Rewrite event in terms of `|∑ j : Fin t, g (z j)| ≥ t * θ`
  have hev_eq : (polySamplerDist p (2 * ℓ) t (by omega)).event
        (fun z => θ ≤ |((1 : ℝ) / (t : ℝ)) * (∑ j : Fin t, f (z j)) - μ_f|) =
      (polySamplerDist p (2 * ℓ) t (by omega)).event
        (fun z => (t : ℝ) * θ ≤ |∑ j : Fin t, g (z j)|) := by
    unfold FinDist.event
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_g : ∑ j : Fin t, g (z j) = (∑ j : Fin t, f (z j)) - (t : ℝ) * μ_f := by
      unfold g; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hscale : ((1 : ℝ) / (t : ℝ)) * (∑ j : Fin t, f (z j)) - μ_f =
        (1 / (t : ℝ)) * (∑ j : Fin t, g (z j)) := by
      rw [hsum_g]; field_simp [ht_pos.ne']
    rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (t : ℝ)), one_div_mul_eq_div,
      le_div_iff₀' ht_pos]
  rw [hev_eq]
  have hmark := markov_even_moment (polySamplerDist p (2 * ℓ) t (by omega))
    (fun z => ∑ j : Fin t, g (z j)) ℓ ((t : ℝ) * θ) (mul_pos ht_pos hθ)
  have hmom_eq := kwise_moment_eq_uniform (polySamplerDist p (2 * ℓ) t (by omega)) g
    (fun I hI => polySamplerDist_kwise_indep p (2 * ℓ) t (by omega) h2ℓp htp I hI)
  have hiid := iid_even_moment_bound (t := t) (ℓ := ℓ) g hg_bound hg_zero
  calc
    (polySamplerDist p (2 * ℓ) t (by omega)).event (fun z => (t : ℝ) * θ ≤ |∑ j : Fin t, g (z j)|)
      ≤ (polySamplerDist p (2 * ℓ) t (by omega)).expect (fun z => (∑ j : Fin t, g (z j)) ^ (2 * ℓ)) /
          ((t : ℝ) * θ) ^ (2 * ℓ) := hmark
    _ = (FinDist.univUniform (α := Fin t → ZMod p)).expect (fun z => (∑ j : Fin t, g (z j)) ^ (2 * ℓ)) /
          ((t : ℝ) * θ) ^ (2 * ℓ) := by rw [hmom_eq]
    _ ≤ (((2 * ℓ : ℕ) : ℝ) ^ (2 * ℓ) * (t : ℝ) ^ ℓ) / ((t : ℝ) * θ) ^ (2 * ℓ) :=
          div_le_div_of_nonneg_right hiid (by positivity)
    _ = (((2 * ℓ : ℕ) : ℝ) ^ 2 / ((t : ℝ) * θ ^ 2)) ^ ℓ := by
          rw [div_pow, ← pow_mul, mul_pow, mul_pow, ← pow_mul,
            show ((t : ℝ) ^ (2 * ℓ)) = (t : ℝ) ^ ℓ * (t : ℝ) ^ ℓ by
              rw [show 2 * ℓ = ℓ + ℓ by ring, pow_add]]
          have htℓ : (t : ℝ) ^ ℓ ≠ 0 := by positivity
          have hθℓ : θ ^ (2 * ℓ) ≠ 0 := by positivity
          field_simp [htℓ, hθℓ]

end PolyAveragingSampler

end Erdos78CZ16

end

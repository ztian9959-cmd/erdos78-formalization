module

public import Mod2r_ShannonMinEntropy

@[expose] public section


/-!
# Module 2s: Field-Generic Truncated Polynomial-Affine Extractor & Deficient-Seed Lemma

Proves the clean, field-generic strong seeded extractor over ANY finite field `F` (such as our
explicit binary extension field `Polynomial (ZMod 2) ⧸ Ideal.span {explicitIrredPoly 2 k}` from
`Mod2j_ExplicitIrred`!) and the 2-line deficient-seed strong extractor lemma with ZERO `sorry`:
1. `fieldPolyEval`: polynomial evaluation `∑ i : Fin (d + 1), x i * r ^ i.val` over any field `F`.
2. `fieldPolyEval_collision_le`: for `x ≠ y`, `Pr_r[fieldPolyEval x r = fieldPolyEval y r] ≤ d / |F|`.
3. `fieldAffineTrunc_isUniversal`: for any balanced projection `proj : F → Y` (all fibers of
   equal size `|F| / |Y|`), `(a, b), u ↦ proj (a * u + b)` is **EXACTLY 2-universal**!
4. `fieldTruncPolyAffineExt_strongExt`: `tvd ≤ (1/2) * √(|Y| * (2^(-k) + d / |F|))`!
5. `strongExt_deficient_seed_tvd`: if seed `μ_S` has `∀ s, μ_S.prob s ≤ C_def / |S|`, then
   `tvd ((μ_S × μ_X) ↦ (s, Ext s x)) (μ_S × U_Y) ≤ C_def * tvd (strongExtDist μ_X Ext) U_{S×Y}`!
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section FieldTruncPolyAffine

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- Polynomial evaluation of coefficients `x : Fin (d + 1) → F` at `r : F`. -/
def fieldPolyEval {d : ℕ} (x : Fin (d + 1) → F) (r : F) : F :=
  ∑ i : Fin (d + 1), x i * r ^ i.val

/-- Convert `x : Fin (d + 1) → F` to a `Polynomial F` of degree `≤ d`. -/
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

/-- **Field-Generic Polynomial Collision Bound**:
For any `x ≠ y : Fin (d + 1) → F`, at most `d` elements `r : F` satisfy
`fieldPolyEval x r = fieldPolyEval y r`. -/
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

/-- **Balanced-Projection Affine Hash is Exactly 2-Universal**:
If `proj : F → Y` has every fiber of equal size `m` (`|F| = m * |Y|`), then
`h (a, b) u := proj (a * u + b)` is **EXACTLY** 2-universal (`IsUniversalHash`)! -/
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
  -- Map `(a, b) ↦ (a * u₁ + b, a * u₂ + b)` is a bijection `F × F ≃ F × F` since `u₁ ≠ u₂`!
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
  -- Count colliding pairs `(a, b)` via `e`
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
    -- Partition `{(z₁, z₂) | proj z₁ = proj z₂}` by `y = proj z₁`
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
  -- Evaluate probability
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

/-- **Field-Generic Truncated Polynomial-Affine Hash**:
`fieldTruncPolyAffineExt proj (r, (a, b)) x = proj (a * fieldPolyEval x r + b)`. -/
def fieldTruncPolyAffineExt {d : ℕ} (proj : F → Y)
    (s : F × (F × F)) (x : Fin (d + 1) → F) : Y :=
  proj (s.2.1 * fieldPolyEval x s.1 + s.2.2)

/-- `fieldTruncPolyAffineExt` is `(d / |F|)`-almost 2-universal! -/
theorem fieldTruncPolyAffineExt_isAlmostUniversal {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsAlmostUniversalHash (fieldTruncPolyAffineExt (d := d) proj)
      ((d : ℝ) / (Fintype.card F : ℝ)) := by
  have huniv := fieldAffineTrunc_isUniversal proj m hfib
  intro x₁ x₂ hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite cardinality ratio as a sum over `(r, ab) : F × (F × F)`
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

/-- **Field-Generic Truncated Polynomial-Affine Strong Seeded Extractor Bound**:
`tvd (strongExtDist μ (fieldTruncPolyAffineExt proj)) univUniform ≤ (1/2) * √(|Y| * (2^(-k) + d / |F|))`! -/
theorem fieldTruncPolyAffineExt_strongExt {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m)
    (μ : FinDist (Fin (d + 1) → F)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (fieldTruncPolyAffineExt (d := d) proj)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (Fintype.card F : ℝ))) :=
  almost_universal_lhl μ (fieldTruncPolyAffineExt proj) k ((d : ℝ) / (Fintype.card F : ℝ))
    (by positivity) (fieldTruncPolyAffineExt_isAlmostUniversal proj m hfib) hk

end FieldTruncPolyAffine

section DeficientSeedStrongExt

/-- **2-Line Deficient-Seed Strong Extractor Lemma**:
If `Ext : S → X → Y` is a strong seeded extractor on `μ_X` with error `ε` under a uniform seed
`U_S`, and `μ_S : FinDist S` has min-entropy deficit at most `log₂ C_def`
(i.e. `∀ s, μ_S.prob s ≤ C_def / |S|`), then running `Ext` with the deficient seed `μ_S` gives:
`tvd ((μ_S × μ_X) ↦ (s, Ext s x)) (μ_S × U_Y) ≤ C_def * ε`! -/
theorem strongExt_deficient_seed_tvd {S X Y : Type*}
    [Fintype S] [Fintype X] [Fintype Y] [Nonempty S] [Nonempty Y]
    [DecidableEq S] [DecidableEq Y]
    (μ_S : FinDist S) (μ_X : FinDist X) (Ext : S → X → Y) (C_def : ℝ)
    (hdef : ∀ s : S, μ_S.prob s ≤ C_def / (Fintype.card S : ℝ)) :
    FinDist.tvd ((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2)))
      (μ_S.prod (FinDist.univUniform (α := Y))) ≤
    C_def * FinDist.tvd (strongExtDist μ_X Ext) FinDist.univUniform := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Compute exact pointwise probability of `(μ_S × μ_X) ↦ (s, Ext s x)` and `strongExtDist μ_X Ext`
  have hpt_gen : ∀ (ν : FinDist S) (s : S) (y : Y),
      ((ν.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) =
      ν.prob s * (μ_X.map (Ext s)).prob y := by
    intro ν s y
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : Ext s x = y <;> simp [h]
    · intro s' _ hs'
      refine Finset.sum_eq_zero (fun x _ => by simp [hs'])
    · intro hm; exact absurd (Finset.mem_univ s) hm
  have hpt_def := hpt_gen μ_S
  have hpt_unif : ∀ (s : S) (y : Y),
      (strongExtDist μ_X Ext).prob (s, y) =
      ((1 : ℝ) / (Fintype.card S : ℝ)) * (μ_X.map (Ext s)).prob y := by
    intro s y
    have h := hpt_gen (FinDist.univUniform (α := S)) s y
    unfold strongExtDist
    simpa only [FinDist.univUniform] using h
  -- Compare TVD term by term!
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum_le :
      (∑ s : S, ∑ y : Y, |((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)|) ≤
      C_def * (∑ s : S, ∑ y : Y, |(strongExtDist μ_X Ext).prob (s, y) -
        (FinDist.univUniform (α := S × Y)).prob (s, y)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [hpt_def s y, hpt_unif s y]
    have hL : |μ_S.prob s * (μ_X.map (Ext s)).prob y -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)| =
        μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (μ_S.nonneg s)]
    have hR : |(1 : ℝ) / (Fintype.card S : ℝ) * (μ_X.map (Ext s)).prob y -
        (FinDist.univUniform (α := S × Y)).prob (s, y)| =
        ((1 : ℝ) / (Fintype.card S : ℝ)) * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.univUniform
      dsimp only
      rw [Fintype.card_prod, Nat.cast_mul, show (1 : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Y : ℝ)) =
        (1 : ℝ) / (Fintype.card S : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) by ring,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [hL, hR]
    have hC : μ_S.prob s ≤ C_def * ((1 : ℝ) / (Fintype.card S : ℝ)) := by
      have := hdef s
      rwa [div_eq_mul_one_div] at this
    calc
      μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|
        ≤ (C_def * ((1 : ℝ) / (Fintype.card S : ℝ))) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| :=
          mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      _ = C_def * (((1 : ℝ) / (Fintype.card S : ℝ)) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|) := by ring
  linarith

end DeficientSeedStrongExt

end Erdos78CZ16

end

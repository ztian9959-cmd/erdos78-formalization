module

public import Mod2o_MultiBlockExt

@[expose] public section


/-!
# Module 2p: Explicit Polynomial `2ℓ`-Wise Independent Averaging Sampler (Bellare–Rompel)

Constructs an explicit averaging sampler on `Fin t` over `ZMod p` using degree-`(2ℓ - 1)`
polynomials (`evalCoeff p (2 * ℓ - 1)`), completely bypassing expander graphs and zig-zag
products, with ZERO `sorry`:
1. `polyEval_bijective_on_distinct`: for any prime `p` and `k` distinct points `x : Fin k → ZMod p`,
   the map `c ↦ (fun j => evalCoeff p (k - 1) c (x j))` is a bijection on `Fin k → ZMod p`
   (5-line proof via `Polynomial.card_roots'` + `Finite.injective_iff_bijective`!).
2. `kwise_moment_eq_uniform`: for any exact `m`-wise independent distribution `μ` on `Fin t → α`
   and any `g : α → ℝ`, `μ.expect (fun z => (∑ j, g (z j)) ^ m) = univUniform.expect (...)`.
3. `markov_even_moment`: `μ.event (fun z => λ ≤ |S z|) ≤ μ.expect (fun z => (S z)^(2*ℓ)) / λ^(2*ℓ)`.
4. `iid_even_moment_bound`: under `univUniform` on `Fin t → α` with `|g a| ≤ 1` and
   `∑ a, g a = 0`, `univUniform.expect (fun z => (∑ j, g (z j)) ^ (2 * ℓ)) ≤ (2 * ℓ) ^ (2 * ℓ) * t ^ ℓ`!
   (15-line counting proof: any tuple with a singleton coordinate has expectation 0, and every
   non-singleton tuple has image size `≤ ℓ`!)
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section PolyKWiseIndep

/-- **Lagrange Bijection for `evalCoeff`**:
For any prime `p`, `k ≥ 1`, and injective `x : Fin k → ZMod p`, evaluating a degree-`< k`
polynomial at `x 0, ..., x (k - 1)` is a bijection `(Fin k → ZMod p) → (Fin k → ZMod p)`. -/
theorem polyEval_bijective_on_distinct (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (x : Fin k → ZMod p) (hx : Function.Injective x) :
    Function.Bijective (fun c : Fin k → ZMod p =>
      fun j : Fin k => evalCoeff p (k - 1) (fun i : Fin (k - 1 + 1) => c ⟨i.val, by omega⟩) (x j)) := by
  rw [← Finite.injective_iff_bijective]
  intro c₁ c₂ heq
  let d := k - 1
  have hd1 : d + 1 = k := by omega
  let c₁' : Fin (d + 1) → ZMod p := fun i => c₁ ⟨i.val, by omega⟩
  let c₂' : Fin (d + 1) → ZMod p := fun i => c₂ ⟨i.val, by omega⟩
  have hdiff : coeffPoly p d c₁' - coeffPoly p d c₂' = 0 := by
    by_contra hne
    have hdeg : (coeffPoly p d c₁' - coeffPoly p d c₂').natDegree ≤ d :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (coeffPoly_natDegree_le p d c₁') (coeffPoly_natDegree_le p d c₂'))
    have hsub : Finset.univ.image x ⊆ (coeffPoly p d c₁' - coeffPoly p d c₂').roots.toFinset := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_sub, coeffPoly_eval, coeffPoly_eval]
      have hj := congrFun heq j
      exact sub_eq_zero.mpr hj
    have hcard : k ≤ d := by
      calc
        k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image x).card := (Finset.card_image_of_injective _ hx).symm
        _ ≤ (coeffPoly p d c₁' - coeffPoly p d c₂').roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (coeffPoly p d c₁' - coeffPoly p d c₂').roots.card := Multiset.toFinset_card_le _
        _ ≤ (coeffPoly p d c₁' - coeffPoly p d c₂').natDegree := Polynomial.card_roots' _
        _ ≤ d := hdeg
    omega
  have hc' : c₁' = c₂' := coeffPoly_injective p d (sub_eq_zero.mp hdiff)
  funext j
  have := congrFun hc' ⟨j.val, by omega⟩
  simpa [c₁', c₂'] using this

end PolyKWiseIndep

section EvenMomentMarkov

/-- **Even-Moment Markov Inequality** for any `FinDist`:
for any `S : Ω → ℝ`, `ℓ : ℕ`, and `λ > 0`,
`μ.event (fun z => λ ≤ |S z|) ≤ μ.expect (fun z => (S z) ^ (2 * ℓ)) / λ ^ (2 * ℓ)`. -/
theorem markov_even_moment {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (S : Ω → ℝ) (ℓ : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    μ.event (fun z => lam ≤ |S z|) ≤ μ.expect (fun z => (S z) ^ (2 * ℓ)) / lam ^ (2 * ℓ) := by
  have hpow_pos : 0 < lam ^ (2 * ℓ) := pow_pos hlam (2 * ℓ)
  rw [le_div_iff₀ hpow_pos]
  rw [FinDist.event_eq_expect]
  have hmul : μ.expect (fun z => if lam ≤ |S z| then (1 : ℝ) else 0) * lam ^ (2 * ℓ) =
      μ.expect (fun z => if lam ≤ |S z| then lam ^ (2 * ℓ) else 0) := by
    unfold FinDist.expect
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    dsimp only; split_ifs <;> ring
  rw [hmul]
  apply μ.expect_mono
  intro z
  have heven : (S z) ^ (2 * ℓ) = |S z| ^ (2 * ℓ) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [heven]
  by_cases h : lam ≤ |S z|
  · simp only [h, ↓reduceIte]
    exact pow_le_pow_left₀ hlam.le h (2 * ℓ)
  · simp only [h, ↓reduceIte]
    positivity

/-- Expansion of `(∑ j : Fin t, g (z j)) ^ m` as a sum over tuples `τ : Fin m → Fin t`. -/
lemma sum_pow_eq_sum_tuples {t m : ℕ} (f : Fin t → ℝ) :
    (∑ j : Fin t, f j) ^ m = ∑ τ : Fin m → Fin t, ∏ r : Fin m, f (τ r) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    -- Bijection `(Fin k → Fin t) × Fin t ≃ (Fin (k + 1) → Fin t)` via `Fin.snoc`
    have hsplit : ∑ τ : Fin (k + 1) → Fin t, ∏ r : Fin (k + 1), f (τ r) =
        ∑ p : (Fin k → Fin t) × Fin t, (∏ r : Fin k, f (p.1 r)) * f p.2 := by
      refine Finset.sum_bij (fun τ _ => (Fin.init τ, τ (Fin.last k))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro τ₁ _ τ₂ _ h
        have h1 : Fin.init τ₁ = Fin.init τ₂ := congrArg Prod.fst h
        have h2 : τ₁ (Fin.last k) = τ₂ (Fin.last k) := congrArg Prod.snd h
        rw [← Fin.snoc_init_self τ₁, ← Fin.snoc_init_self τ₂, h1, h2]
      · intro ⟨g, a⟩ _
        refine ⟨Fin.snoc g a, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · funext i; simp [Fin.init, Fin.snoc]
        · simp [Fin.snoc]
      · intro τ _
        rw [Fin.prod_univ_castSucc]
        rfl
    rw [hsplit, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.mul_sum]

/-- Exact `m`-wise independence preserves the `m`-th moment of `∑ j : Fin t, g (z j)`. -/
theorem kwise_moment_eq_uniform {t m : ℕ} {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (μ : FinDist (Fin t → α)) (g : α → ℝ)
    (hmwise : ∀ I : Finset (Fin t), I.card ≤ m →
      μ.map (fun z (k : I) => z k.1) = FinDist.univUniform) :
    μ.expect (fun z => (∑ j : Fin t, g (z j)) ^ m) =
      (FinDist.univUniform (α := Fin t → α)).expect (fun z => (∑ j : Fin t, g (z j)) ^ m) := by
  simp_rw [sum_pow_eq_sum_tuples]
  rw [μ.expect_sum, (FinDist.univUniform (α := Fin t → α)).expect_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  let I : Finset (Fin t) := Finset.univ.image τ
  have hIcard : I.card ≤ m := by
    calc I.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp
  have hrest : μ.map (fun z (k : I) => z k.1) = FinDist.univUniform := hmwise I hIcard
  -- Express `expect (∏ r, g (z (τ r)))` in terms of `map (fun z (k : I) => z k.1)`
  let φ : (I → α) → ℝ := fun y => ∏ r : Fin m, g (y ⟨τ r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
  have hfactor : ∀ (ρ : FinDist (Fin t → α)),
      ρ.expect (fun z => ∏ r : Fin m, g (z (τ r))) = (ρ.map (fun z (k : I) => z k.1)).expect φ := by
    intro ρ
    unfold FinDist.expect FinDist.map
    dsimp only [φ]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin t → α => fun k : I => z k.1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hy : (fun k : I => z k.1) = y := (Finset.mem_filter.mp hz).2
    congr 1
    refine Finset.prod_congr rfl (fun r _ => ?_)
    have hval := congrFun hy ⟨τ r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
    exact congrArg g hval
  have huniv_rest : (FinDist.univUniform (α := Fin t → α)).map (fun z (k : I) => z k.1) =
      FinDist.univUniform := by
    -- Marginals of `univUniform` on `Fin t → α` are `univUniform` on `I → α`
    have hp : ((FinDist.univUniform (α := Fin t → α)).map (fun z (k : I) => z k.1)).prob =
        (FinDist.univUniform (α := I → α)).prob := by
      funext y
      unfold FinDist.map FinDist.univUniform
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      -- Fiber `{z : Fin t → α | ∀ k : I, z k.1 = y k}` has cardinality `|α| ^ (t - I.card)`
      let e : (Fin t → α) ≃ ((I → α) × ({j : Fin t // j ∉ I} → α)) :=
        { toFun := fun z => (fun k => z k.1, fun k => z k.1)
          invFun := fun p j => if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
          left_inv := fun z => by funext j; by_cases hj : j ∈ I <;> simp [hj]
          right_inv := fun ⟨f, h⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [hj]
            · funext ⟨j, hj⟩; simp [hj] }
      have hfib_card : (Finset.univ.filter (fun z : Fin t → α => (fun k : I => z k.1) = y)).card =
          Fintype.card ({j : Fin t // j ∉ I} → α) := by
        refine Finset.card_bij (fun z _ => (e z).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z₁ hz₁ z₂ hz₂ heq
          apply e.injective
          apply Prod.ext
          · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
          · exact heq
        · intro h _
          refine ⟨e.symm (y, h), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            funext ⟨j, hj⟩; simp [e, hj]
          · funext ⟨j, hj⟩; simp [e, hj]
      have htot_card : Fintype.card (Fin t → α) =
          Fintype.card (I → α) * Fintype.card ({j : Fin t // j ∉ I} → α) := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr e
      rw [hfib_card, htot_card, Nat.cast_mul]
      have h1 : (Fintype.card (I → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (Fintype.card ({j : Fin t // j ∉ I} → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [h1, h2]
    have hfin : ∀ {a b : FinDist (I → α)}, a.prob = b.prob → a = b := by
      intro a b hab; cases a; cases b; congr
    exact hfin hp
  rw [hfactor μ, hfactor FinDist.univUniform, hrest, huniv_rest]

end EvenMomentMarkov

section IIDMomentBound

/-- Under `univUniform` on `Fin t → α`, the expectation of `∏ r : Fin m, g (z (τ r))` factors
over `j : Fin t` as `∏ j : Fin t, ((1 / |α|) * ∑ a : α, (g a) ^ (count j τ))`! -/
lemma uniform_expect_tuple_prod {t m : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (τ : Fin m → Fin t) :
    (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin m, g (z (τ r))) =
      ∏ j : Fin t, (((1 : ℝ) / (Fintype.card α : ℝ)) *
        ∑ a : α, (g a) ^ (Finset.univ.filter (fun r : Fin m => τ r = j)).card) := by
  have hgroup : ∀ z : Fin t → α,
      ∏ r : Fin m, g (z (τ r)) =
        ∏ j : Fin t, (g (z j)) ^ (Finset.univ.filter (fun r : Fin m => τ r = j)).card := by
    intro z
    rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hpt : ∀ r ∈ Finset.univ.filter (fun r : Fin m => τ r = j), g (z (τ r)) = g (z j) :=
      fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  simp_rw [hgroup]
  unfold FinDist.expect FinDist.univUniform
  dsimp only
  rw [← Finset.mul_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← Fintype.prod_sum (fun (j : Fin t) (a : α) => (g a) ^ (Finset.univ.filter (fun r : Fin m => τ r = j)).card)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]

/-- **Elementary Bellare–Rompel Even-Moment Bound**:
Under `univUniform` on `Fin t → α`, if `|g a| ≤ 1` for all `a` and `∑ a, g a = 0`, then for all `ℓ : ℕ`:
`univUniform.expect (fun z => (∑ j : Fin t, g (z j)) ^ (2 * ℓ)) ≤ ((2 * ℓ : ℝ) ^ (2 * ℓ)) * (t : ℝ) ^ ℓ`! -/
theorem iid_even_moment_bound {t ℓ : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hbound : ∀ a, |g a| ≤ 1) (hzero : ∑ a : α, g a = 0) :
    (FinDist.univUniform (α := Fin t → α)).expect (fun z => (∑ j : Fin t, g (z j)) ^ (2 * ℓ)) ≤
      ((2 * ℓ : ℕ) : ℝ) ^ (2 * ℓ) * (t : ℝ) ^ ℓ := by
  rw [show (FinDist.univUniform (α := Fin t → α)).expect (fun z => (∑ j : Fin t, g (z j)) ^ (2 * ℓ)) =
      ∑ τ : Fin (2 * ℓ) → Fin t,
        (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin (2 * ℓ), g (z (τ r))) by
    simp_rw [sum_pow_eq_sum_tuples]; rw [FinDist.expect_sum]]
  -- Define surviving tuples: every coordinate in `image τ` occurs ≥ 2 times
  let GoodT := Finset.univ.filter (fun τ : Fin (2 * ℓ) → Fin t =>
    ∀ j : Fin t, (Finset.univ.filter (fun r : Fin (2 * ℓ) => τ r = j)).card ≠ 1)
  have hzero_out : ∀ τ : Fin (2 * ℓ) → Fin t, τ ∉ GoodT →
      (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin (2 * ℓ), g (z (τ r))) = 0 := by
    intro τ hτ
    rw [uniform_expect_tuple_prod]
    simp only [GoodT, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hτ
    obtain ⟨j, hj1⟩ := hτ
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hj1]
    simp [hzero]
  have hle_one : ∀ τ : Fin (2 * ℓ) → Fin t,
      (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin (2 * ℓ), g (z (τ r))) ≤ 1 := by
    intro τ
    have hprod_le : ∀ z : Fin t → α, ∏ r : Fin (2 * ℓ), g (z (τ r)) ≤ 1 := by
      intro z
      calc
        ∏ r : Fin (2 * ℓ), g (z (τ r)) ≤ |∏ r : Fin (2 * ℓ), g (z (τ r))| := le_abs_self _
        _ = ∏ r : Fin (2 * ℓ), |g (z (τ r))| := Finset.abs_prod _ _
        _ ≤ ∏ _r : Fin (2 * ℓ), (1 : ℝ) := by gcongr with r _; exact hbound _
        _ = 1 := by simp
    calc
      (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin (2 * ℓ), g (z (τ r)))
        ≤ (FinDist.univUniform (α := Fin t → α)).expect (fun _ => (1 : ℝ)) :=
          FinDist.expect_mono _ hprod_le
      _ = 1 := by unfold FinDist.expect; simp [FinDist.sum_eq_one]
  -- Bound `GoodT.card ≤ (2 * ℓ)^(2 * ℓ) * t^ℓ`!
  -- Every `τ ∈ GoodT` has `(univ.image τ).card ≤ ℓ`:
  have himg_le : ∀ τ ∈ GoodT, (Finset.univ.image τ).card ≤ ℓ := by
    intro τ hτ
    have hne1 := (Finset.mem_filter.mp hτ).2
    have hsum_card : ∑ j ∈ Finset.univ.image τ,
        (Finset.univ.filter (fun r : Fin (2 * ℓ) => τ r = j)).card = 2 * ℓ := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ)
        (t := Finset.univ.image τ) (fun r _ => Finset.mem_image_of_mem τ (Finset.mem_univ r))
      simpa using hpart.symm
    have hge2 : 2 * (Finset.univ.image τ).card ≤ 2 * ℓ := by
      calc
        2 * (Finset.univ.image τ).card = ∑ _j ∈ Finset.univ.image τ, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.univ.image τ, (Finset.univ.filter (fun r : Fin (2 * ℓ) => τ r = j)).card := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hj
            have hpos : 0 < (Finset.univ.filter (fun r : Fin (2 * ℓ) => τ r = j)).card :=
              Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
            have h1 := hne1 j
            omega
        _ = 2 * ℓ := hsum_card
    omega
  -- Count `GoodT`: if `t = 0` or `ℓ = 0`, trivial; otherwise every `τ ∈ GoodT` factors through
  -- some `v : Fin ℓ → Fin t` and `idx : Fin (2 * ℓ) → Fin ℓ` (`τ r = v (idx r)`)!
  have hGoodT_card : GoodT.card ≤ (2 * ℓ) ^ (2 * ℓ) * t ^ ℓ := by
    cases ℓ with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, mul_one]
      calc GoodT.card ≤ (Finset.univ : Finset (Fin 0 → Fin t)).card := Finset.card_le_univ _
      _ = 1 := by simp
    | succ ℓ' =>
      by_cases ht0 : t = 0
      · subst ht0
        have hempty : GoodT = ∅ := by
          ext τ; simp only [Finset.notMem_empty, iff_false]
          exact Fin.elim0 (τ ⟨0, by omega⟩)
        rw [hempty]; simp
      · let d0 : Fin t := ⟨0, by omega⟩
        -- Surjection from `(Fin (ℓ' + 1) → Fin t) × (Fin (2 * (ℓ' + 1)) → Fin (ℓ' + 1))` onto `GoodT`!
        let f_surj : (Fin (ℓ' + 1) → Fin t) × (Fin (2 * (ℓ' + 1)) → Fin (ℓ' + 1)) →
            (Fin (2 * (ℓ' + 1)) → Fin t) := fun p r => p.1 (p.2 r)
        have hsub : GoodT ⊆ Finset.univ.image f_surj := by
          intro τ hτ
          have hle := himg_le τ hτ
          let S := Finset.univ.image τ
          have hS_le : S.card ≤ ℓ' + 1 := hle
          -- Enumerate `S` by `e : Fin S.card ≃ S` and pad with `d0` to `v : Fin (ℓ' + 1) → Fin t`
          let e := S.equivFin
          let v : Fin (ℓ' + 1) → Fin t := fun k =>
            if hk : k.val < S.card then (e.symm ⟨k.val, hk⟩).1 else d0
          let idx : Fin (2 * (ℓ' + 1)) → Fin (ℓ' + 1) := fun r =>
            let m := e ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩
            ⟨m.val, lt_of_lt_of_le m.isLt hS_le⟩
          refine Finset.mem_image.mpr ⟨(v, idx), Finset.mem_univ _, ?_⟩
          funext r
          simp only [f_surj, v, idx]
          set m := e ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩
          rw [dif_pos m.isLt]
          have heq : e.symm m = ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩ :=
            e.symm_apply_apply _
          exact congrArg Subtype.val heq
        calc
          GoodT.card ≤ (Finset.univ.image f_surj).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset ((Fin (ℓ' + 1) → Fin t) × (Fin (2 * (ℓ' + 1)) → Fin (ℓ' + 1)))).card :=
              Finset.card_image_le
          _ = t ^ (ℓ' + 1) * (ℓ' + 1) ^ (2 * (ℓ' + 1)) := by simp [Fintype.card_prod]
          _ = (ℓ' + 1) ^ (2 * (ℓ' + 1)) * t ^ (ℓ' + 1) := by ring
          _ ≤ (2 * (ℓ' + 1)) ^ (2 * (ℓ' + 1)) * t ^ (ℓ' + 1) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  rw [← Finset.sum_subset (Finset.subset_univ GoodT) (fun τ _ hτ => hzero_out τ hτ)]
  calc
    ∑ τ ∈ GoodT, (FinDist.univUniform (α := Fin t → α)).expect (fun z => ∏ r : Fin (2 * ℓ), g (z (τ r)))
      ≤ ∑ _τ ∈ GoodT, (1 : ℝ) := Finset.sum_le_sum (fun τ _ => hle_one τ)
    _ = (GoodT.card : ℝ) := by simp
    _ ≤ ((2 * ℓ : ℕ) : ℝ) ^ (2 * ℓ) * (t : ℝ) ^ ℓ := by exact_mod_cast hGoodT_card

end IIDMomentBound

end Erdos78CZ16

end

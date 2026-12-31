module

public import Mod3d_Depth3Resilient
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-!
# Module 2h: GUV Parvaresh–Vardy Lossless Condenser (Self-Contained Algebraic Proof)

Proves the Guruswami–Umans–Vadhan (2009) Parvaresh–Vardy list-size / lossless condenser bound
over any finite field `F` and irreducible polynomial `E : Polynomial F`, with ZERO `sorry`:
1. `baseH_lt` & `baseH_injective`: base-`h` encoding of `Fin m → Fin h` into `{0, ..., h^m - 1}`.
2. `pv_exists_interpolating_poly`: 5-line pigeonhole existence of a nonzero polynomial
   `c : Fin D × (Fin m → Fin h) → F` vanishing on any set `S` of size `< D * h^m`.
3. `pv_list_size_bound`: if `S.card < D * h^m`, `D ≤ E.natDegree`, and
   `D + m * (h - 1) * E.natDegree ≤ t_hit`, then at most `h^m` polynomials `f` of degree
   `< E.natDegree` satisfy `pvEval F E h m f r ∈ S` for at least `t_hit` seeds `r ∈ F`.
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section BaseHEncoding

/-- Base-`h` integer value of a digit vector `e : Fin m → Fin h`. -/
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

/-- The `i`-th Parvaresh–Vardy polynomial `f^(h^i) mod E`. -/
noncomputable def pvPoly (E : Polynomial F) (h : ℕ) (f : Polynomial F) (i : ℕ) : Polynomial F :=
  (f ^ (h ^ i)) %ₘ E

/-- Parvaresh–Vardy condenser map: evaluates `(r, f_0(r), f_1(r), ..., f_{m-1}(r))`. -/
noncomputable def pvEval (E : Polynomial F) (h m : ℕ) (f : Polynomial F) (r : F) :
    F × (Fin m → F) :=
  (r, fun i => (pvPoly E h f i.val).eval r)

/-- Evaluate a coefficient table `c : Fin D × (Fin m → Fin h) → F` at a point `(r, y)`. -/
def evalInterpPoly {D m h : ℕ} (c : Fin D × (Fin m → Fin h) → F) (pt : F × (Fin m → F)) : F :=
  ∑ e : Fin m → Fin h, (∑ d : Fin D, c (d, e) * pt.1 ^ d.val) * ∏ i : Fin m, (pt.2 i) ^ (e i).val

/-- **Step 1 (Pigeonhole Linear Interpolation)**:
If `S.card < D * h^m`, there exists a nonzero coefficient table `c : Fin D × (Fin m → Fin h) → F`
such that `evalInterpPoly c pt = 0` for every `pt ∈ S`. -/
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

/-- Univariate polynomial `R_f(T) = Q(T, f_0(T), ..., f_{m-1}(T))` associated to `c` and `f`. -/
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

/-- **Step 2 & 3 (GUV Parvaresh–Vardy List-Size Bound)**:
For any monic irreducible `E : Polynomial F` of degree `n₀`, `D > 0`, `D ≤ n₀`, `h > 0`,
and any set `S : Finset (F × (Fin m → F))` with `S.card < D * h^m`:
if `D + m * (h - 1) * n₀ ≤ t_hit`, then the set of polynomials `f` of degree `< n₀`
(encoded as `coeff : Fin n₀ → F`) that hit `S` on at least `t_hit` seeds `r ∈ F`
has cardinality **at most `h^m`**! -/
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
  -- Step 1: get nonzero interpolating polynomial `c`
  obtain ⟨c, hc_ne, hc_vanish⟩ := pv_exists_interpolating_poly S hS
  -- Work in the quotient field `K = Polynomial F ⧸ Ideal.span {E}`
  let I : Ideal (Polynomial F) := Ideal.span {E}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hE_irred
  let _instFieldK : Field (Polynomial F ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial F →+* (Polynomial F ⧸ I) := Ideal.Quotient.mk I
  -- Build univariate polynomial `Qtilde : Polynomial (Polynomial F ⧸ I)`
  let A : (Fin m → Fin h) → Polynomial F :=
    fun e => ∑ d : Fin D, Polynomial.C (c (d, e)) * Polynomial.X ^ d.val
  let Qtilde : Polynomial (Polynomial F ⧸ I) :=
    ∑ e : Fin m → Fin h, Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)
  -- Show `Qtilde ≠ 0`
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
  -- Show `Qtilde.natDegree ≤ h ^ m`
  have hQ_deg : Qtilde.natDegree ≤ h ^ m := by
    unfold Qtilde
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e _ => ?_)
    calc
      (Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)).natDegree
        ≤ (Polynomial.C (mk (A e))).natDegree + (Polynomial.X ^ (baseH h e)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ baseH h e := by simp
      _ ≤ h ^ m := (baseH_lt e).le
  -- Every good `coeff` gives a root `mk f` of `Qtilde`, and `coeff ↦ mk f` is injective!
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
  -- Every good `coeff` has `mk (toPoly coeff) ∈ Qtilde.roots.toFinset`
  let GoodCoeff := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card)
  have hmap_sub : GoodCoeff.image (fun coeff => mk (toPoly coeff)) ⊆ Qtilde.roots.toFinset := by
    intro z hz
    obtain ⟨coeff, hcoeff, rfl⟩ := Finset.mem_image.mp hz
    have hhit : t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card :=
      (Finset.mem_filter.mp hcoeff).2
    -- Step 2: `pvComposedPoly E c (toPoly coeff) = 0`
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
      -- Bound `natDegree` using `hE_monic`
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
    -- Step 3: reduce `pvComposedPoly E c (toPoly coeff) = 0` modulo `E`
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
  -- Conclude card bound via injectivity + `Polynomial.card_roots'`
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

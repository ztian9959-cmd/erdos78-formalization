module

public import Mod2m_ConcreteFlipFlop

@[expose] public section


/-!
# Module 2n: PV List-Size Bound → `FinDist` Lossless Condenser TVD Theorem (GUV Lemma 2.5)

Upgrades `Mod2h_PV_Condenser.pv_list_size_bound` into the exact `FinDist` lossless condenser
theorem (Guruswami–Umans–Vadhan 2009) with ZERO `sorry`:
1. `pv_small_set_event_le`: for any `B : Finset (Fin n₀ → F)` and any target set
   `S : Finset (F × (Fin m → F))` with `S.card < D * h^m`, the PV condenser output satisfies
   `ρ.event (· ∈ S) ≤ h^m / B.card + t_hit / |F|`.
2. `exists_minEntropy_close_of_heavy_bound`: **GUV Lemma 2.5** (15-line elementary proof!) —
   if a distribution `ρ` on `Ω` satisfies `ρ.event (· ∈ S) ≤ ε` for every `S` of size `< K`
   (with `1 ≤ K ≤ |Ω|`), then there exists `ρ' : FinDist Ω` with `∀ ω, ρ'.prob ω ≤ 1 / K`
   and `FinDist.tvd ρ ρ' ≤ ε`!
3. `pv_lossless_condenser_tvd`: combines (1) and (2) directly to prove that `pvEval` is an
   explicit `(k_in → log₂(D * h^m), h^m / |B| + t_hit / |F|)` lossless condenser in `FinDist`!
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section HeavySetMinEntropy

/-- **GUV Lemma 2.5 (Heavy-Set Bound → Close to High Min-Entropy)**:
If `ρ : FinDist Ω` satisfies `ρ.event (· ∈ S) ≤ ε` for every `S : Finset Ω` with `S.card < K`
(where `1 ≤ K ≤ Fintype.card Ω`), then there exists a distribution `ρ' : FinDist Ω` such that:
1. `∀ ω, ρ'.prob ω ≤ (1 : ℝ) / (K : ℝ)` (min-entropy `≥ log₂ K`), and
2. `FinDist.tvd ρ ρ' ≤ ε`! -/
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
  -- Show `Heavy.card < K`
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
  -- Excess mass `Δ = ∑_{ω ∈ Heavy} (ρ.prob ω - cap)`
  let Δ : ℝ := ∑ ω ∈ Heavy, (ρ.prob ω - cap)
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg (fun ω hω => by linarith [(Finset.mem_filter.mp hω).2])
  have hΔ_le_heavy : Δ ≤ ρ.event (fun ω => ω ∈ Heavy) := by
    unfold Δ FinDist.event
    have hfilt : Finset.univ.filter (fun ω => ω ∈ Heavy) = Heavy := by ext ω; simp
    rw [hfilt]
    refine Finset.sum_le_sum (fun ω _ => by linarith)
  have hΔ_le_eps : Δ ≤ ε := hΔ_le_heavy.trans (hsmall Heavy hHeavy_lt)
  -- Available slack on `Light`: `Slack = ∑_{ω ∈ Light} (cap - ρ.prob ω) ≥ Δ`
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
    -- Compute `FinDist.tvd ρ ρ' = Δ`!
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

section PVLosslessCondenser

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **PV Condenser Small-Set Event Bound**:
For any `B : Finset (Fin n₀ → F)` (`hB : B.Nonempty`) and any target `S` with `S.card < D * h^m`,
under `(r, y) ~ U_F × uniform B`,
`Pr[pvEval E h m (toPoly y) r ∈ S] ≤ h^m / |B| + t_hit / |F|`! -/
theorem pv_small_set_event_le {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (B : Finset (Fin n₀ → F)) (hB : B.Nonempty)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m) :
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let ρ : FinDist (F × (Fin m → F)) :=
      ((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
        (fun p => pvEval E h m (toPoly p.2) p.1)
    ρ.event (fun pt => pt ∈ S) ≤
      ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
  intro toPoly ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite `ρ.event (· ∈ S)` as average over `y ∈ B` of `|{r | pvEval ... ∈ S}| / |F|`
  have hev_eq : ρ.event (fun pt => pt ∈ S) =
      ((1 : ℝ) / (B.card : ℝ)) *
        ∑ y ∈ B, ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) /
          (Fintype.card F : ℝ) := by
    unfold ρ
    rw [FinDist.event_map]
    unfold FinDist.event FinDist.prod FinDist.univUniform FinDist.uniform
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.mul_sum]
    have hzero : ∀ y : Fin n₀ → F, y ∉ B →
        (∑ r : F, if pvEval E h m (toPoly y) r ∈ S then
          (1 : ℝ) / (Fintype.card F : ℝ) * (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) = 0 := by
      intro y hy; refine Finset.sum_eq_zero (fun r _ => by simp [hy])
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun y _ hy => hzero y hy)]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hpt : ∀ r : F,
        (if pvEval E h m (toPoly y) r ∈ S then
          (1 : ℝ) / (Fintype.card F : ℝ) * (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) =
        ((1 : ℝ) / (B.card : ℝ)) * ((1 : ℝ) / (Fintype.card F : ℝ)) *
          (if pvEval E h m (toPoly y) r ∈ S then (1 : ℝ) else 0) := by
      intro r; by_cases hmem : pvEval E h m (toPoly y) r ∈ S <;> simp [hy, hmem]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_boole]
    ring
  rw [hev_eq]
  -- Split `B` into `BadY` (≥ `t_hit` hits) and `GoodY` (< `t_hit` hits)
  let BadY := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card)
  have hBad_card : BadY.card ≤ h ^ m :=
    pv_list_size_bound E hE_monic hE_irred hE_deg hD hDn hh ht S hS
  have hterm_le : ∀ y ∈ B,
      ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ) ≤
      (if y ∈ BadY then (1 : ℝ) else (0 : ℝ)) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
    intro y _
    by_cases hbad : y ∈ BadY
    · simp only [hbad, ↓reduceIte]
      have h1 : ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
        rw [div_le_one hF_pos]
        exact_mod_cast (Finset.card_le_univ _)
      have hnn : 0 ≤ (t_hit : ℝ) / (Fintype.card F : ℝ) := by positivity
      linarith
    · simp only [hbad, ↓reduceIte, zero_add]
      have hlt : (Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card < t_hit := by
        simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbad
        exact hbad
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hF_pos.le
  calc
    ((1 : ℝ) / (B.card : ℝ)) *
        ∑ y ∈ B, ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ)
      ≤ ((1 : ℝ) / (B.card : ℝ)) *
          ∑ y ∈ B, ((if y ∈ BadY then (1 : ℝ) else (0 : ℝ)) + (t_hit : ℝ) / (Fintype.card F : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((1 : ℝ) / (B.card : ℝ)) *
          (((B.filter (fun y => y ∈ BadY)).card : ℝ) + (B.card : ℝ) * ((t_hit : ℝ) / (Fintype.card F : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((1 : ℝ) / (B.card : ℝ)) *
          (((h ^ m : ℕ) : ℝ) + (B.card : ℝ) * ((t_hit : ℝ) / (Fintype.card F : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle : (B.filter (fun y => y ∈ BadY)).card ≤ h ^ m :=
          (Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2)).trans hBad_card
        linarith [show ((B.filter (fun y => y ∈ BadY)).card : ℝ) ≤ ((h ^ m : ℕ) : ℝ) by exact_mod_cast hle]
    _ = ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
        field_simp [hB_pos.ne']

/-- **GUV Parvaresh–Vardy Lossless Condenser TVD Theorem**:
Combines `pv_small_set_event_le` and `exists_minEntropy_close_of_heavy_bound` to show that
`pvEval` maps `(U_F × uniform B)` to a distribution within TVD `h^m / |B| + t_hit / |F|` of a
distribution with min-entropy `≥ log₂ (D * h^m)`! -/
theorem pv_lossless_condenser_tvd {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (hK_card : D * h ^ m ≤ Fintype.card (F × (Fin m → F)))
    (B : Finset (Fin n₀ → F)) (hB : B.Nonempty) :
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let ρ : FinDist (F × (Fin m → F)) :=
      ((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
        (fun p => pvEval E h m (toPoly p.2) p.1)
    ∃ ρ' : FinDist (F × (Fin m → F)),
      (∀ pt, ρ'.prob pt ≤ (1 : ℝ) / ((D * h ^ m : ℕ) : ℝ)) ∧
      FinDist.tvd ρ ρ' ≤
        ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
  intro toPoly ρ
  have hK1 : 1 ≤ D * h ^ m := Nat.mul_pos hD (Nat.pow_pos hh)
  exact exists_minEntropy_close_of_heavy_bound ρ (D * h ^ m)
    (((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ))
    hK1 hK_card
    (fun S hS => pv_small_set_event_le E hE_monic hE_irred hE_deg hD hDn hh ht B hB S hS)

end PVLosslessCondenser

end Erdos78CZ16

end

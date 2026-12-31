module

public import Mod2q_PolySamplerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-!
# Module 2r: Shannon Entropy, Fano Small-Set Bound & High-Rate Min-Entropy Bridge

Proves the elementary 5-step Shannon-to-MinEntropy bridge (Vadhan 2004 / GUV §5.2) using only
`Real.log_le_sub_one_of_pos` and our already-proved GUV Lemma 2.5 (`Mod2n`), with ZERO `sorry`:
1. `shannonEntropy μ`: binary Shannon entropy `H(μ) = - ∑ ω, p(ω) log₂ p(ω)`.
2. `shannonEntropy_ge_minEntropy`: `μ.HasMinEntropy k → k ≤ shannonEntropy μ`.
3. `kl_nonneg_of_sum_le`: elementary Gibbs inequality `∑ x ∈ S, p x * logb 2 (p x / q x) ≥ 0`
   whenever `∑ p = ∑ q`.
4. `fano_small_set_bound`: for any `S : Finset Ω` with `0 < S.card`,
   `shannonEntropy μ ≤ 1 + μ.event (· ∈ S) * logb 2 |S| + (1 - μ.event (· ∈ S)) * logb 2 |Ω|`.
5. `shannon_close_to_minEntropy`: combines `fano_small_set_bound` with `Mod2n`'s
   `exists_minEntropy_close_of_heavy_bound` to prove that any distribution on `Fin t → Bool`
   with `shannonEntropy μ ≥ (1 - ε) * t` is `((ε + 1/t) / γ)`-close in TVD to having
   min-entropy `≥ (1 - γ) * t`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ShannonEntropyCore

/-- Binary Shannon entropy `H(μ) = - ∑ ω, p(ω) * log₂(p(ω))` (with `0 * log₂ 0 := 0`). -/
noncomputable def shannonEntropy {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : ℝ :=
  - ∑ ω : Ω, if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)

/-- Min-entropy lower-bounds Shannon entropy: `HasMinEntropy μ k → k ≤ shannonEntropy μ`. -/
theorem shannonEntropy_ge_minEntropy {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (k : ℝ) (hk : μ.HasMinEntropy k) :
    k ≤ shannonEntropy μ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ ω : Ω, μ.prob ω * (-k) ≥
      (if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)) := by
    intro ω
    by_cases h0 : μ.prob ω = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < μ.prob ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm h0)
      have hle : Real.logb 2 (μ.prob ω) ≤ -k := by
        have h1 := hk ω
        calc
          Real.logb 2 (μ.prob ω) ≤ Real.logb 2 ((2 : ℝ) ^ (-k)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos h1
          _ = -k := Real.logb_rpow (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_left hle hpos.le
  have hsum : ∑ ω : Ω, (if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)) ≤
      ∑ ω : Ω, μ.prob ω * (-k) := Finset.sum_le_sum (fun ω _ => hterm ω)
  have hrhs : ∑ ω : Ω, μ.prob ω * (-k) = -k := by
    rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  unfold shannonEntropy
  linarith

/-- Elementary log-sum bound on any finset `S` (`Real.log_le_sub_one_of_pos`):
if `∀ x ∈ S, 0 ≤ p x`, `∑ x ∈ S, p x = P`, and `0 < S.card`, then
`- ∑ x ∈ S, (if p x = 0 then 0 else p x * logb 2 (p x)) ≤ P * logb 2 |S| - (if P = 0 then 0 else P * logb 2 P)`. -/
lemma entropy_subset_le {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ) (P : ℝ)
    (hp_nn : ∀ x ∈ S, 0 ≤ p x) (hsum : ∑ x ∈ S, p x = P) (hS : 0 < S.card) :
    - ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.logb 2 (p x)) ≤
      P * Real.logb 2 (S.card : ℝ) - (if P = 0 then 0 else P * Real.logb 2 P) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  by_cases hP0 : P = 0
  · -- Every `p x = 0` for `x ∈ S`
    have hall0 : ∀ x ∈ S, p x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < p x := lt_of_le_of_ne (hp_nn x hx) (Ne.symm hne)
      have hle : p x ≤ ∑ y ∈ S, p y := Finset.single_le_sum hp_nn hx
      linarith
    have hL : ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.logb 2 (p x)) = 0 :=
      Finset.sum_eq_zero (fun x hx => by simp [hall0 x hx])
    simp [hL, hP0]
  · have hP_nn : 0 ≤ P := by rw [← hsum]; exact Finset.sum_nonneg hp_nn
    have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
    simp only [hP0, ↓reduceIte]
    -- Use `log(q / p) ≤ q / p - 1` with `q = P / |S|` for each `x ∈ S` with `p x > 0`
    let q : ℝ := P / (S.card : ℝ)
    have hq_pos : 0 < q := div_pos hP_pos hScard_pos
    have hpt : ∀ x ∈ S,
        (if p x = 0 then 0 else p x * Real.log (q / p x)) ≤ q - p x := by
      intro x hx
      by_cases hx0 : p x = 0
      · simp [hx0, hq_pos.le]
      · simp only [hx0, ↓reduceIte]
        have hx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x hx) (Ne.symm hx0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hx_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
        have hcancel : p x * (q / p x - 1) = q - p x := by field_simp [hx_pos.ne']
        linarith
    have hsum_le : ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (q / p x)) ≤ 0 := by
      calc
        ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (q / p x))
          ≤ ∑ x ∈ S, (q - p x) := Finset.sum_le_sum hpt
        _ = (S.card : ℝ) * q - ∑ x ∈ S, p x := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = P - P := by
            have : (S.card : ℝ) * q = P := mul_div_cancel₀ P hScard_pos.ne'
            rw [this, hsum]
        _ = 0 := sub_self P
    -- Expand `log(q / p x) = log P - log |S| - log (p x)`
    have hexpand : ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (q / p x)) =
        P * (Real.log P - Real.log (S.card : ℝ)) -
          ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (p x)) := by
      have hterm : ∀ x ∈ S, (if p x = 0 then 0 else p x * Real.log (q / p x)) =
          p x * (Real.log P - Real.log (S.card : ℝ)) -
            (if p x = 0 then 0 else p x * Real.log (p x)) := by
        intro x hx
        by_cases hx0 : p x = 0
        · simp [hx0]
        · simp only [hx0, ↓reduceIte]
          have hx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x hx) (Ne.symm hx0)
          rw [Real.log_div hq_pos.ne' hx_pos.ne', Real.log_div hP_pos.ne' hScard_pos.ne']
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    rw [hexpand] at hsum_le
    -- Divide by `Real.log 2 > 0`
    have hdiv : (- ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (p x))) / Real.log 2 ≤
        (P * Real.log (S.card : ℝ) - P * Real.log P) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    have hL_eq : (- ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.log (p x))) / Real.log 2 =
        - ∑ x ∈ S, (if p x = 0 then 0 else p x * Real.logb 2 (p x)) := by
      rw [neg_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx0 : p x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte, Real.logb]; ring
    have hR_eq : (P * Real.log (S.card : ℝ) - P * Real.log P) / Real.log 2 =
        P * Real.logb 2 (S.card : ℝ) - P * Real.logb 2 P := by
      simp only [Real.logb]; ring
    rw [hL_eq, hR_eq] at hdiv
    exact hdiv

/-- Binary entropy is at most `1`: for `0 ≤ p ≤ 1`,
`-(if p = 0 then 0 else p * log₂ p) - (if 1 - p = 0 then 0 else (1 - p) * log₂ (1 - p)) ≤ 1`. -/
lemma binary_entropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(if p = 0 then 0 else p * Real.logb 2 p) -
      (if 1 - p = 0 then 0 else (1 - p) * Real.logb 2 (1 - p)) ≤ 1 := by
  let f : Bool → ℝ := fun b => if b then p else 1 - p
  have hf_nn : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ f b := by
    intro b _; cases b <;> simp [f] <;> linarith
  have hf_sum : ∑ b ∈ (Finset.univ : Finset Bool), f b = 1 := by
    simp [f]
  have h := entropy_subset_le (Finset.univ : Finset Bool) f 1 hf_nn hf_sum (by decide)
  have hcard : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by simp
  rw [hcard, Real.logb_self_eq_one (by norm_num), mul_one] at h
  simp only [one_ne_zero, ↓reduceIte, Real.logb_one, mul_zero, sub_zero] at h
  have hL : - ∑ b ∈ (Finset.univ : Finset Bool), (if f b = 0 then 0 else f b * Real.logb 2 (f b)) =
      -(if p = 0 then 0 else p * Real.logb 2 p) -
        (if 1 - p = 0 then 0 else (1 - p) * Real.logb 2 (1 - p)) := by
    simp [f]; ring
  linarith

/-- **Fano / Log-Sum Small-Set Entropy Bound**:
For any `μ : FinDist Ω` and any nonempty `S : Finset Ω`,
`shannonEntropy μ ≤ 1 + μ.event (· ∈ S) * log₂ |S| + (1 - μ.event (· ∈ S)) * log₂ |Ω|`. -/
theorem fano_small_set_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (S : Finset Ω) (hS : 0 < S.card) :
    shannonEntropy μ ≤
      1 + μ.event (fun ω => ω ∈ S) * Real.logb 2 (S.card : ℝ) +
        (1 - μ.event (fun ω => ω ∈ S)) * Real.logb 2 (Fintype.card Ω : ℝ) := by
  let pS : ℝ := μ.event (fun ω => ω ∈ S)
  let Sc : Finset Ω := Finset.univ \ S
  have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
  have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hsumS : ∑ ω ∈ S, μ.prob ω = pS := by
    unfold pS FinDist.event
    have hfilt : Finset.univ.filter (fun ω => ω ∈ S) = S := by ext ω; simp
    rw [hfilt]
  have hsumSc : ∑ ω ∈ Sc, μ.prob ω = 1 - pS := by
    have htot : (∑ ω ∈ S, μ.prob ω) + (∑ ω ∈ Sc, μ.prob ω) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, μ.sum_eq_one]
    linarith
  have hpS0 : 0 ≤ pS := by rw [← hsumS]; exact Finset.sum_nonneg (fun ω _ => μ.nonneg ω)
  have hpS1 : pS ≤ 1 := by
    have hnn : 0 ≤ ∑ ω ∈ Sc, μ.prob ω := Finset.sum_nonneg (fun ω _ => μ.nonneg ω)
    linarith
  have hsplit : shannonEntropy μ =
      (- ∑ ω ∈ S, if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)) +
      (- ∑ ω ∈ Sc, if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)) := by
    unfold shannonEntropy
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have h1 := entropy_subset_le S μ.prob pS (fun ω _ => μ.nonneg ω) hsumS hS
  have h2 : (- ∑ ω ∈ Sc, if μ.prob ω = 0 then 0 else μ.prob ω * Real.logb 2 (μ.prob ω)) ≤
      (1 - pS) * Real.logb 2 (Fintype.card Ω : ℝ) -
        (if 1 - pS = 0 then 0 else (1 - pS) * Real.logb 2 (1 - pS)) := by
    by_cases hSc : Sc.card = 0
    · have hSc_emp : Sc = ∅ := Finset.card_eq_zero.mp hSc
      rw [hSc_emp] at hsumSc ⊢
      have hp1 : 1 - pS = 0 := by simpa using hsumSc.symm
      simp [hp1]
    · have hSc_pos : 0 < Sc.card := by omega
      have hle := entropy_subset_le Sc μ.prob (1 - pS) (fun ω _ => μ.nonneg ω) hsumSc hSc_pos
      have hlog_le : Real.logb 2 (Sc.card : ℝ) ≤ Real.logb 2 (Fintype.card Ω : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hSc_pos)
          (by exact_mod_cast (Finset.card_le_univ Sc))
      have hmul : (1 - pS) * Real.logb 2 (Sc.card : ℝ) ≤ (1 - pS) * Real.logb 2 (Fintype.card Ω : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith)
      linarith
  have hbin := binary_entropy_le_one hpS0 hpS1
  linarith

/-- **High-Rate Shannon Entropy → Close to High Min-Entropy**:
If `μ : FinDist (Fin t → Bool)` (`0 < t`) has `shannonEntropy μ ≥ (1 - ε) * t`, then for any
`γ > 0` and `1 ≤ K ≤ 2 ^ t` with `log₂ K ≤ (1 - γ) * t`, there exists `ρ' : FinDist (Fin t → Bool)`
with `∀ z, ρ'.prob z ≤ 1 / K` and `FinDist.tvd μ ρ' ≤ (ε + 1 / t) / γ`! -/
theorem shannon_close_to_minEntropy {t : ℕ} (ht : 0 < t)
    (μ : FinDist (Fin t → Bool)) (ε γ : ℝ) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hH : (1 - ε) * (t : ℝ) ≤ shannonEntropy μ)
    (K : ℕ) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ t)
    (hKlog : Real.logb 2 (K : ℝ) ≤ (1 - γ) * (t : ℝ)) :
    ∃ ρ' : FinDist (Fin t → Bool),
      (∀ z, ρ'.prob z ≤ (1 : ℝ) / (K : ℝ)) ∧
      FinDist.tvd μ ρ' ≤ (ε + 1 / (t : ℝ)) / γ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hK_card : K ≤ Fintype.card (Fin t → Bool) := by simpa [Fintype.card_fun] using hK2
  apply exists_minEntropy_close_of_heavy_bound μ K ((ε + 1 / (t : ℝ)) / γ) hK1 hK_card
  intro S hS_lt
  by_cases hS0 : S.card = 0
  · have hemp : S = ∅ := Finset.card_eq_zero.mp hS0
    rw [hemp]
    have h0 : μ.event (fun ω => ω ∈ (∅ : Finset (Fin t → Bool))) = 0 := by unfold FinDist.event; simp
    rw [h0]
    positivity
  · have hS_pos : 0 < S.card := by omega
    have hfano := fano_small_set_bound μ S hS_pos
    have hcard_log : Real.logb 2 (Fintype.card (Fin t → Bool) : ℝ) = (t : ℝ) := by
      have hc : (Fintype.card (Fin t → Bool) : ℝ) = (2 : ℝ) ^ t := by simp
      rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hS_log : Real.logb 2 (S.card : ℝ) ≤ (1 - γ) * (t : ℝ) :=
      (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hS_pos)
        (by exact_mod_cast hS_lt.le)).trans hKlog
    have hpS_nn : 0 ≤ μ.event (fun ω => ω ∈ S) := by
      unfold FinDist.event; exact Finset.sum_nonneg (fun _ _ => μ.nonneg _)
    rw [hcard_log] at hfano
    have hmul : μ.event (fun ω => ω ∈ S) * Real.logb 2 (S.card : ℝ) ≤
        μ.event (fun ω => ω ∈ S) * ((1 - γ) * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hS_log hpS_nn
    have hineq : μ.event (fun ω => ω ∈ S) * (γ * (t : ℝ)) ≤ ε * (t : ℝ) + 1 := by
      nlinarith
    rw [le_div_iff₀ hγ]
    have hcancel : (ε + 1 / (t : ℝ)) * (t : ℝ) = ε * (t : ℝ) + 1 := by field_simp [ht_pos.ne']
    nlinarith

end ShannonEntropyCore

end Erdos78CZ16

end

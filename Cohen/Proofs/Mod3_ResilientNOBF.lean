module

public import Mod3_TribesFooling

@[expose] public section


/-!
# Module 3 (Part 3): Full NOBF Resilience Bounds for Monotone Tribes

Proves the complete NOBF upper/lower bounds for any monotone Tribes function `C : Fin B → Finset (Fin M)`
of width `≤ w` on any `(q, t, ε)`-NOBF source `μ` with good coordinate set `G`:
- `tribes_subset_fooled_on_good`: Bonferroni fooling on any sub-family `S` of clauses lying inside `G`.
- `tribes_nobf_lower`: lower bound via `fixZero G` and `GoodClauses`.
- `tribes_nobf_upper`: upper bound via `fixOne G`, `GoodClauses`, and Union Bound on `TouchedClauses`.
- `tribes_hits_both_on_nobf`: if `0 < μ.event (tribesProp C) < 1`, then `μ`'s support hits both
  `true` and `false`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section SubsetFooling

variable {M B : ℕ}

/-- Restricted Bonferroni fooling: if every clause in `S ⊆ Fin B` lies inside `G` and has width
`≤ w`, and `μ` is `(t, ε)`-almost `t`-wise independent on `G` with `(s₀ + 1) * w ≤ t` (even `s₀`),
then `μ` and `univUniform` agree on `∃ i ∈ S, clauseTrue C i` up to the Bonferroni tail plus
`ε * ∑_{j=1}^{s₀+1} C(|S|, j)`. -/
theorem tribes_subset_fooled_on_good (μ : FinDist (Fin M → Bool))
    (C : Fin B → Finset (Fin M)) (S : Finset (Fin B)) (G : Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hsub : ∀ i ∈ S, C i ⊆ G)
    (hwidth : ∀ i ∈ S, (C i).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (μ.restrict I) FinDist.univUniform ≤ ε) :
    |μ.event (fun z => ∃ i ∈ S, clauseTrue C i z) -
      (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ S, clauseTrue C i z)| ≤
      (∑ T ∈ S.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose S.card j : ℝ) := by
  let ν : FinDist (Fin M → Bool) := FinDist.univUniform
  let E : Fin B → (Fin M → Bool) → Prop := fun i z => clauseTrue C i z
  have hodd : Odd (s₀ + 1) := Even.add_one heven
  have hdiff_T : ∀ j ∈ Finset.Icc 1 (s₀ + 1), ∀ T ∈ S.powersetCard j,
      |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| ≤ ε := by
    intro j hj T hT
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hTj : T.card = j := (Finset.mem_powersetCard.mp hT).2
    have hjle : j ≤ s₀ + 1 := (Finset.mem_Icc.mp hj).2
    have hIG : T.biUnion C ⊆ G := by
      intro x hx
      obtain ⟨i, hiT, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hsub i (hTS hiT) hxi
    have hIcard : (T.biUnion C).card ≤ t := by
      calc
        (T.biUnion C).card ≤ ∑ i ∈ T, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ T, w := Finset.sum_le_sum (fun i hi => hwidth i (hTS hi))
        _ = T.card * w := by simp
        _ = j * w := by rw [hTj]
        _ ≤ (s₀ + 1) * w := Nat.mul_le_mul_right w hjle
        _ ≤ t := ht
    exact abs_clause_inter_sub_le μ C T t ε hIcard (htwise (T.biUnion C) hIG hIcard)
  have hsum_diff : ∀ r : ℕ, r ≤ s₀ + 1 →
      |∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ S.powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
        ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ S.powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z))| ≤
      ε * ∑ j ∈ Finset.Icc 1 r, (Nat.choose S.card j : ℝ) := by
    intro r hr
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.Icc 1 r, (((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ S.powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
        ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ S.powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)))|
        ≤ ∑ j ∈ Finset.Icc 1 r, |((-1 : ℝ) ^ (j - 1)) *
            (∑ T ∈ S.powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
          ((-1 : ℝ) ^ (j - 1)) *
            (∑ T ∈ S.powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 r, ε * (Nat.choose S.card j : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj' : j ∈ Finset.Icc 1 (s₀ + 1) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hr⟩
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            ← Finset.sum_sub_distrib]
          calc
            |∑ T ∈ S.powersetCard j,
                (μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z))|
              ≤ ∑ T ∈ S.powersetCard j,
                  |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _T ∈ S.powersetCard j, ε :=
                Finset.sum_le_sum (fun T hT => hdiff_T j hj' T hT)
            _ = ε * (Nat.choose S.card j : ℝ) := by
                simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
                ring
      _ = ε * ∑ j ∈ Finset.Icc 1 r, (Nat.choose S.card j : ℝ) := by rw [Finset.mul_sum]
  have hIcc_split : ∀ (g : ℕ → ℝ),
      ∑ j ∈ Finset.Icc 1 (s₀ + 1), g j = (∑ j ∈ Finset.Icc 1 s₀, g j) + g (s₀ + 1) := by
    intro g
    have hdisj : Disjoint (Finset.Icc 1 s₀) {s₀ + 1} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have hunion : Finset.Icc 1 (s₀ + 1) = Finset.Icc 1 s₀ ∪ {s₀ + 1} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hsign : ((-1 : ℝ) ^ (s₀ + 1 - 1)) = 1 := by
    simp only [Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, pow_mul]; norm_num
  have hμ_lo := bonferroni_lower μ S E s₀ heven
  have hμ_hi := bonferroni_upper μ S E (s₀ + 1) hodd
  have hν_lo := bonferroni_lower ν S E s₀ heven
  have hν_hi := bonferroni_upper ν S E (s₀ + 1) hodd
  have hsd0 := abs_le.mp (hsum_diff s₀ (Nat.le_succ s₀))
  have htail_diff :
      |(∑ T ∈ S.powersetCard (s₀ + 1), μ.event (fun z => ∀ i ∈ T, E i z)) -
        (∑ T ∈ S.powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z))| ≤
      ε * (Nat.choose S.card (s₀ + 1) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ T ∈ S.powersetCard (s₀ + 1),
          (μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z))|
        ≤ ∑ T ∈ S.powersetCard (s₀ + 1),
            |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S.powersetCard (s₀ + 1), ε :=
          Finset.sum_le_sum (fun T hT => hdiff_T (s₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) T hT)
      _ = ε * (Nat.choose S.card (s₀ + 1) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  have htd := abs_le.mp htail_diff
  rw [hIcc_split] at hμ_hi hν_hi
  rw [hsign, one_mul] at hμ_hi hν_hi
  have heps_split : ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose S.card j : ℝ) =
      ε * ∑ j ∈ Finset.Icc 1 s₀, (Nat.choose S.card j : ℝ) + ε * (Nat.choose S.card (s₀ + 1) : ℝ) := by
    rw [hIcc_split, mul_add]
  have hnn_eps : 0 ≤ ε * (Nat.choose S.card (s₀ + 1) : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
  have htail_eq : ∑ T ∈ S.powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z) =
      ∑ T ∈ S.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card := by
    refine Finset.sum_congr rfl (fun T _ => ?_)
    exact clause_inter_prob_uniform C T
  have hEqInst : ∀ (ρ : FinDist (Fin M → Bool)) (T : Finset (Fin B))
      (inst1 inst2 : DecidablePred (fun z => ∀ i ∈ T, E i z)),
      @FinDist.event _ _ ρ _ inst1 = @FinDist.event _ _ ρ _ inst2 := fun _ _ _ _ => by congr 1
  have hEqEx : ∀ (ρ : FinDist (Fin M → Bool))
      (inst1 inst2 : DecidablePred (fun z => ∃ i ∈ S, E i z)),
      @FinDist.event _ _ ρ _ inst1 = @FinDist.event _ _ ρ _ inst2 := fun _ _ _ => by congr 1
  rw [← htail_eq]
  change |μ.event (fun z => ∃ i ∈ S, E i z) - ν.event (fun z => ∃ i ∈ S, E i z)| ≤
      (∑ T ∈ S.powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z)) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose S.card j : ℝ)
  rw [abs_le, heps_split]
  constructor
  · have h1 : (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ S.powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) ≤
        μ.event (fun z => ∃ i ∈ S, E i z) := by
      convert hμ_lo using 1
      · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
      · exact hEqEx _ _ _
    have h2 : ν.event (fun z => ∃ i ∈ S, E i z) ≤
        (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
          ∑ T ∈ S.powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) +
          ∑ T ∈ S.powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z) := by
      convert hν_hi using 1
      · exact hEqEx _ _ _
      · congr 1
        · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
        · exact Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _
    linarith [h1, h2, hsd0.1, hnn_eps]
  · have h1 : μ.event (fun z => ∃ i ∈ S, E i z) ≤
        (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
          ∑ T ∈ S.powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) +
          ∑ T ∈ S.powersetCard (s₀ + 1), μ.event (fun z => ∀ i ∈ T, E i z) := by
      convert hμ_hi using 1
      · exact hEqEx _ _ _
      · congr 1
        · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
        · exact Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _
    have h2 : (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
        ∑ T ∈ S.powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) ≤
        ν.event (fun z => ∃ i ∈ S, E i z) := by
      convert hν_lo using 1
      · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
      · exact hEqEx _ _ _
    linarith [h1, h2, hsd0.2, htd.2]

end SubsetFooling

section NOBFResilience

variable {M B : ℕ}

/-- Boolean version of `tribesProp C`. -/
def tribesBool (C : Fin B → Finset (Fin M)) (z : Fin M → Bool) : Bool :=
  decide (tribesProp C z)

lemma tribesBool_monotone (C : Fin B → Finset (Fin M)) : Monotone (tribesBool C) := by
  intro z₁ z₂ hle
  unfold tribesBool
  by_cases h1 : tribesProp C z₁
  · have h2 : tribesProp C z₂ := by
      obtain ⟨i, hi⟩ := h1
      refine ⟨i, fun j hj => ?_⟩
      have hjle := hle j
      rw [Bool.le_iff_imp] at hjle
      exact hjle (hi j hj)
    simp [h1, h2]
  · simp [h1]

/-- For a single subset `I ⊆ G` of size `≤ t`, `μ(∀ j ∈ I, z j = true) ≤ 2^(-|I|) + ε`. -/
lemma prob_allTrue_le_on_good (μ : FinDist (Fin M → Bool))
    (G I : Finset (Fin M)) (t : ℕ) (ε : ℝ)
    (hIG : I ⊆ G) (hIcard : I.card ≤ t)
    (htwise : ∀ J : Finset (Fin M), J ⊆ G → J.card ≤ t →
      FinDist.tvd (μ.restrict J) FinDist.univUniform ≤ ε) :
    μ.event (fun z => ∀ j ∈ I, z j = true) ≤ (1 : ℝ) / (2 : ℝ) ^ I.card + ε := by
  let E_I : (I → Bool) → Prop := fun y => ∀ j : I, y j = true
  have hμ : μ.event (fun z => ∀ j ∈ I, z j = true) = (μ.restrict I).event E_I := by
    unfold FinDist.restrict
    rw [FinDist.event_map, FinDist.event_eq_expect, FinDist.event_eq_expect]
    unfold FinDist.expect
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hiff : (∀ j ∈ I, z j = true) ↔ E_I (fun k : I => z k.1) := by
      simp [E_I]
    simp only [hiff]
  have hν : (FinDist.univUniform (α := I → Bool)).event E_I = (1 : ℝ) / (2 : ℝ) ^ I.card := by
    unfold FinDist.event FinDist.univUniform
    have hsing : Finset.univ.filter E_I = {fun _ : I => true} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, E_I]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    rw [hsing, Finset.sum_singleton]
    dsimp only [FinDist.univUniform]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    push_cast
    rfl
  have habs := (FinDist.abs_event_sub_le_tvd (μ.restrict I) FinDist.univUniform E_I).trans
    (htwise I hIG hIcard)
  rw [← hμ, hν, abs_le] at habs
  linarith [habs.2]

/-- Complete NOBF lower bound for Tribes: restricted to clean clauses `GoodClauses = {i | C i ⊆ G}`. -/
theorem tribes_nobf_lower (μ : FinDist (Fin M → Bool))
    (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ i : Fin B, (C i).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (μ.restrict I) FinDist.univUniform ≤ ε) :
    let Good := Finset.univ.filter (fun i : Fin B => C i ⊆ G)
    (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ Good, clauseTrue C i z) -
      (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card) -
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ) ≤
    μ.event (tribesProp C) := by
  intro Good
  have hmono : μ.event (fun z => ∃ i ∈ Good, clauseTrue C i z) ≤ μ.event (tribesProp C) := by
    apply μ.event_mono
    intro z ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hfool := tribes_subset_fooled_on_good μ C Good G w s₀ t ε hε heven
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i _ => hwidth i) ht htwise
  rw [abs_le] at hfool
  linarith [hmono, hfool.1]

/-- Complete NOBF upper bound for Tribes: clean clauses via Bonferroni + touched clauses via
Union Bound on their shrunk good parts `C i ∩ G`. -/
theorem tribes_nobf_upper (μ : FinDist (Fin M → Bool))
    (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ i : Fin B, (C i).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (μ.restrict I) FinDist.univUniform ≤ ε) :
    let Good := Finset.univ.filter (fun i : Fin B => C i ⊆ G)
    let Touched := Finset.univ.filter (fun i : Fin B => ¬ (C i ⊆ G))
    μ.event (tribesProp C) ≤
      (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ Good, clauseTrue C i z) +
      (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ) +
      ∑ i ∈ Touched, ((1 : ℝ) / (2 : ℝ) ^ (C i ∩ G).card + ε) := by
  intro Good Touched
  -- Split `tribesProp C z` into Good clauses or Touched clauses restricted to G
  have hsplit : μ.event (tribesProp C) ≤
      μ.event (fun z => ∃ i ∈ Good, clauseTrue C i z) +
      μ.event (fun z => ∃ i ∈ Touched, ∀ j ∈ C i ∩ G, z j = true) := by
    rw [FinDist.event_eq_expect, FinDist.event_eq_expect, FinDist.event_eq_expect, ← FinDist.expect_add]
    apply μ.expect_mono
    intro z
    by_cases h : tribesProp C z
    · obtain ⟨i, hi⟩ := h
      by_cases hG : C i ⊆ G
      · have hgood : ∃ i ∈ Good, clauseTrue C i z := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, hi⟩
        simp only [hgood, ↓reduceIte]
        have htr : tribesProp C z := ⟨i, hi⟩
        simp only [htr, ↓reduceIte]
        split_ifs <;> norm_num
      · have htouch : ∃ i ∈ Touched, ∀ j ∈ C i ∩ G, z j = true :=
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, fun j hj => hi j (Finset.mem_inter.mp hj).1⟩
        have htr : tribesProp C z := ⟨i, hi⟩
        simp only [htr, htouch, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  have hfool := tribes_subset_fooled_on_good μ C Good G w s₀ t ε hε heven
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i _ => hwidth i) ht htwise
  rw [abs_le] at hfool
  have htouch_ub : μ.event (fun z => ∃ i ∈ Touched, ∀ j ∈ C i ∩ G, z j = true) ≤
      ∑ i ∈ Touched, ((1 : ℝ) / (2 : ℝ) ^ (C i ∩ G).card + ε) := by
    calc
      μ.event (fun z => ∃ i ∈ Touched, ∀ j ∈ C i ∩ G, z j = true)
        ≤ ∑ i ∈ Touched, μ.event (fun z => ∀ j ∈ C i ∩ G, z j = true) := by
          convert μ.event_exists_le Touched (fun i z => ∀ j ∈ C i ∩ G, z j = true) using 1
          congr 1
      _ ≤ ∑ i ∈ Touched, ((1 : ℝ) / (2 : ℝ) ^ (C i ∩ G).card + ε) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hcard : (C i ∩ G).card ≤ t := by
            calc
              (C i ∩ G).card ≤ (C i).card := Finset.card_le_card Finset.inter_subset_left
              _ ≤ w := hwidth i
              _ ≤ (s₀ + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos s₀)
              _ ≤ t := ht
          exact prob_allTrue_le_on_good μ G (C i ∩ G) t ε Finset.inter_subset_right hcard htwise
  linarith [hsplit, hfool.2, htouch_ub]

/-- If `0 < μ.event (tribesProp C) < 1`, then `μ`'s support contains points evaluating to both
`true` and `false` (the exact disperser property needed for Ramsey graphs). -/
theorem support_hits_both_of_strict_prob {α : Type*} [Fintype α]
    (μ : FinDist α) (P : α → Prop) [DecidablePred P]
    (hpos : 0 < μ.event P) (hlt : μ.event P < 1) :
    (∃ z, 0 < μ.prob z ∧ P z) ∧ (∃ z, 0 < μ.prob z ∧ ¬ P z) := by
  constructor
  · by_contra hall
    push Not at hall
    have hzero : μ.event P = 0 := by
      unfold FinDist.event
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hPz : P z := (Finset.mem_filter.mp hz).2
      by_contra hne
      exact hall z (lt_of_le_of_ne (μ.nonneg z) (Ne.symm hne)) hPz
    linarith
  · by_contra hall
    push Not at hall
    have hcompl : μ.event (fun z => ¬ P z) = 0 := by
      unfold FinDist.event
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hPz : ¬ P z := (Finset.mem_filter.mp hz).2
      by_contra hne
      exact hPz (hall z (lt_of_le_of_ne (μ.nonneg z) (Ne.symm hne)))
    have hsum1 : μ.event P + μ.event (fun z => ¬ P z) = 1 := by
      unfold FinDist.event
      rw [← μ.sum_eq_one, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : P z <;> simp [h]
    linarith

end NOBFResilience

end Erdos78CZ16

end

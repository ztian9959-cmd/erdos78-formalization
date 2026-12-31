module

public import Mod1_ProbBonferroni

@[expose] public section


/-!
# Module 3 (Part 1 & 2): Bonferroni Fooling of Tribes & Monotone NOBF Sandwich

Key theorems proved with zero `sorry`:
1. `clause_inter_prob_uniform`: under `FinDist.univUniform` on `Fin M → Bool`, the probability
   that all clauses in `T` are all-`true` is exactly `2 ^ (-(T.biUnion C).card)`.
2. `tribes_fooled_by_almost_twise`: bypasses Braverman's theorem completely — any `(t, ε)`-almost
   `t`-wise independent distribution with `t ≥ (s₀ + 1) * w` (even `s₀`) fools any disjunction of
   `B` clauses of width `≤ w`, with error bounded by the Bonferroni tail plus `ε * ∑ C(B, j)`.
3. `nobf_monotone_sandwich`: for any monotone Boolean function `f` and any good coordinate set `G`,
   `μ(f ∘ fixZero G) ≤ μ(f) ≤ μ(f ∘ fixOne G)`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section TribesFooling

variable {M B : ℕ}

/-- Clause `i` holds on `z` iff every bit in `C i` is `true`. -/
def clauseTrue (C : Fin B → Finset (Fin M)) (i : Fin B) (z : Fin M → Bool) : Prop :=
  ∀ j ∈ C i, z j = true

instance (C : Fin B → Finset (Fin M)) (i : Fin B) : DecidablePred (clauseTrue C i) :=
  fun _ => inferInstanceAs (Decidable (∀ j ∈ C i, _))

/-- Disjunction of clauses (Tribes / DNF). -/
def tribesProp (C : Fin B → Finset (Fin M)) (z : Fin M → Bool) : Prop :=
  ∃ i : Fin B, clauseTrue C i z

instance (C : Fin B → Finset (Fin M)) : DecidablePred (tribesProp C) :=
  fun _ => inferInstanceAs (Decidable (∃ _ : Fin B, _))

/-- The conjunction of clauses in `T` depends only on the union of their coordinates `I = T.biUnion C`. -/
lemma clause_inter_iff_restrict (C : Fin B → Finset (Fin M)) (T : Finset (Fin B))
    (z : Fin M → Bool) :
    (∀ i ∈ T, clauseTrue C i z) ↔
      (∀ j : (T.biUnion C), (fun k : (T.biUnion C) => z k.1) j = true) := by
  constructor
  · intro h ⟨j, hj⟩
    obtain ⟨i, hiT, hjCi⟩ := Finset.mem_biUnion.mp hj
    exact h i hiT j hjCi
  · intro h i hiT j hjCi
    exact h ⟨j, Finset.mem_biUnion.mpr ⟨i, hiT, hjCi⟩⟩

/-- Exact uniform probability that all bits in `S` are `true`: `1 / 2^|S|`. -/
lemma uniform_allTrue_prob (S : Finset (Fin M)) :
    (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ j ∈ S, z j = true) =
      (1 : ℝ) / (2 : ℝ) ^ S.card := by
  have hcard_all :
      (Finset.univ.filter (fun z : Fin M → Bool => ∀ j ∈ S, z j = true)).card =
        2 ^ (M - S.card) := by
    have hbij : (Finset.univ.filter (fun z : Fin M → Bool => ∀ j ∈ S, z j = true)).card =
        Fintype.card ({j : Fin M // j ∉ S} → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun z _ => fun j => z j.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        funext j
        by_cases hj : j ∈ S
        · rw [hz₁ j hj, hz₂ j hj]
        · exact congrFun h ⟨j, hj⟩
      · intro g _
        refine ⟨fun j => if hj : j ∈ S then true else g ⟨j, hj⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; simp [hj]
        · funext ⟨j, hj⟩; simp [hj]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  have h1 : (FinDist.univUniform (α := Fin M → Bool)).event
      (fun z => ∀ j ∈ S, z j = true) = (2 : ℝ) ^ (M - S.card) / (2 : ℝ) ^ M := by
    unfold FinDist.event FinDist.univUniform
    simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [hcard_all]
    push_cast
    ring
  rw [h1]
  have hle : S.card ≤ M := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  have hpow : (2 : ℝ) ^ (M - S.card) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp [hne, hne2]
  linarith

/-- Exact uniform probability of a conjunction of clauses: `1 / 2^|(T.biUnion C)|`. -/
lemma clause_inter_prob_uniform (C : Fin B → Finset (Fin M)) (T : Finset (Fin B)) :
    (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ i ∈ T, clauseTrue C i z) =
      (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card := by
  have hfilt : (FinDist.univUniform (α := Fin M → Bool)).event
      (fun z => ∀ i ∈ T, clauseTrue C i z) =
      (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ j ∈ T.biUnion C, z j = true) := by
    rw [FinDist.event_eq_expect, FinDist.event_eq_expect]
    unfold FinDist.expect
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hiff : (∀ i ∈ T, clauseTrue C i z) ↔ (∀ j ∈ T.biUnion C, z j = true) := by
      simp only [Finset.mem_biUnion, clauseTrue]
      exact ⟨fun h j ⟨i, hi, hj⟩ => h i hi j hj, fun h i hi j hj => h j ⟨i, hi, hj⟩⟩
    simp only [hiff]
  rw [hfilt]
  exact uniform_allTrue_prob (T.biUnion C)

/-- If `μ` is `(t, ε)`-almost `t`-wise independent on a superset `G` containing `T.biUnion C`
with `(T.biUnion C).card ≤ t`, then `μ` and `univUniform` agree on `⋂_{i ∈ T} clauseTrue C i`
up to `ε`. -/
lemma abs_clause_inter_sub_le (μ : FinDist (Fin M → Bool))
    (C : Fin B → Finset (Fin M)) (T : Finset (Fin B)) (t : ℕ) (ε : ℝ)
    (_hcard : (T.biUnion C).card ≤ t)
    (htwise : FinDist.tvd (μ.restrict (T.biUnion C)) FinDist.univUniform ≤ ε) :
    |μ.event (fun z => ∀ i ∈ T, clauseTrue C i z) -
      (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ i ∈ T, clauseTrue C i z)| ≤ ε := by
  set I := T.biUnion C
  let E_I : (I → Bool) → Prop := fun y => ∀ j : I, y j = true
  have hμ : μ.event (fun z => ∀ i ∈ T, clauseTrue C i z) = (μ.restrict I).event E_I := by
    unfold FinDist.restrict
    rw [FinDist.event_map]
    unfold FinDist.event
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact clause_inter_iff_restrict C T z
  have hν : (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ i ∈ T, clauseTrue C i z) =
      (FinDist.univUniform (α := I → Bool)).event E_I := by
    rw [clause_inter_prob_uniform C T]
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
  rw [hμ, hν]
  exact (FinDist.abs_event_sub_le_tvd (μ.restrict I) FinDist.univUniform E_I).trans htwise

/-- Main Bonferroni Fooling Theorem (bypasses Braverman's theorem completely):
Any `(t, ε)`-almost `t`-wise independent distribution with `t ≥ (s₀ + 1) * w` (for even `s₀`)
fools any disjunction of `B` clauses of width `≤ w`. -/
theorem tribes_fooled_by_almost_twise (μ : FinDist (Fin M → Bool))
    (C : Fin B → Finset (Fin M)) (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ i : Fin B, (C i).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (htwise : μ.IsAlmostTWiseIndep t ε) :
    |μ.event (tribesProp C) - (FinDist.univUniform (α := Fin M → Bool)).event (tribesProp C)| ≤
      (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1),
        (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ i ∈ T, clauseTrue C i z)) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B j : ℝ) := by
  let ν : FinDist (Fin M → Bool) := FinDist.univUniform
  let E : Fin B → (Fin M → Bool) → Prop := fun i z => clauseTrue C i z
  have hodd : Odd (s₀ + 1) := Even.add_one heven
  have htr : ∀ (ρ : FinDist (Fin M → Bool)),
      ρ.event (tribesProp C) = ρ.event (fun z => ∃ i ∈ (Finset.univ : Finset (Fin B)), E i z) := by
    intro ρ
    rw [FinDist.event_eq_expect, FinDist.event_eq_expect]
    unfold FinDist.expect
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hiff : tribesProp C z ↔ ∃ i ∈ (Finset.univ : Finset (Fin B)), E i z := by
      simp [tribesProp, E]
    simp only [hiff]
  rw [htr μ, htr ν]
  -- Bound difference for every T with |T| ≤ s₀ + 1
  have hdiff_T : ∀ j ∈ Finset.Icc 1 (s₀ + 1), ∀ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j,
      |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| ≤ ε := by
    intro j hj T hT
    have hTj : T.card = j := (Finset.mem_powersetCard.mp hT).2
    have hjle : j ≤ s₀ + 1 := (Finset.mem_Icc.mp hj).2
    have hIcard : (T.biUnion C).card ≤ t := by
      calc
        (T.biUnion C).card ≤ ∑ i ∈ T, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ T, w := Finset.sum_le_sum (fun i _ => hwidth i)
        _ = T.card * w := by simp
        _ = j * w := by rw [hTj]
        _ ≤ (s₀ + 1) * w := Nat.mul_le_mul_right w hjle
        _ ≤ t := ht
    exact abs_clause_inter_sub_le μ C T t ε hIcard (htwise (T.biUnion C) hIcard)
  -- Helper: bound alternating partial sum difference up to r ≤ s₀ + 1
  have hsum_diff : ∀ r : ℕ, r ≤ s₀ + 1 →
      |∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
        ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z))| ≤
      ε * ∑ j ∈ Finset.Icc 1 r, (Nat.choose B j : ℝ) := by
    intro r hr
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.Icc 1 r, (((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
        ((-1 : ℝ) ^ (j - 1)) *
          (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)))|
        ≤ ∑ j ∈ Finset.Icc 1 r, |((-1 : ℝ) ^ (j - 1)) *
            (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
          ((-1 : ℝ) ^ (j - 1)) *
            (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 r, ε * (Nat.choose B j : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj' : j ∈ Finset.Icc 1 (s₀ + 1) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hr⟩
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            ← Finset.sum_sub_distrib]
          calc
            |∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j,
                (μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z))|
              ≤ ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j,
                  |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ε :=
                Finset.sum_le_sum (fun T hT => hdiff_T j hj' T hT)
            _ = ε * (Nat.choose B j : ℝ) := by
                simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
      _ = ε * ∑ j ∈ Finset.Icc 1 r, (Nat.choose B j : ℝ) := by rw [Finset.mul_sum]
  -- Split Icc 1 (s₀ + 1) into Icc 1 s₀ and {s₀ + 1}
  have hIcc_split : ∀ (g : ℕ → ℝ),
      ∑ j ∈ Finset.Icc 1 (s₀ + 1), g j = (∑ j ∈ Finset.Icc 1 s₀, g j) + g (s₀ + 1) := by
    intro g
    have hdisj : Disjoint (Finset.Icc 1 s₀) {s₀ + 1} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]
      omega
    have hunion : Finset.Icc 1 (s₀ + 1) = Finset.Icc 1 s₀ ∪ {s₀ + 1} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hsign : ((-1 : ℝ) ^ (s₀ + 1 - 1)) = 1 := by
    simp only [Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ := heven
    rw [← two_mul, pow_mul]
    norm_num
  have hμ_lo := bonferroni_lower μ Finset.univ E s₀ heven
  have hμ_hi := bonferroni_upper μ Finset.univ E (s₀ + 1) hodd
  have hν_lo := bonferroni_lower ν Finset.univ E s₀ heven
  have hν_hi := bonferroni_upper ν Finset.univ E (s₀ + 1) hodd
  have hsd0 := abs_le.mp (hsum_diff s₀ (Nat.le_succ s₀))
  have htail_diff :
      |(∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), μ.event (fun z => ∀ i ∈ T, E i z)) -
        (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z))| ≤
      ε * (Nat.choose B (s₀ + 1) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1),
          (μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z))|
        ≤ ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1),
            |μ.event (fun z => ∀ i ∈ T, E i z) - ν.event (fun z => ∀ i ∈ T, E i z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ε :=
          Finset.sum_le_sum (fun T hT => hdiff_T (s₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) T hT)
      _ = ε * (Nat.choose B (s₀ + 1) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have htd := abs_le.mp htail_diff
  rw [hIcc_split] at hμ_hi hν_hi
  rw [hsign, one_mul] at hμ_hi hν_hi
  have heps_split : ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B j : ℝ) =
      ε * ∑ j ∈ Finset.Icc 1 s₀, (Nat.choose B j : ℝ) + ε * (Nat.choose B (s₀ + 1) : ℝ) := by
    rw [hIcc_split, mul_add]
  have hnn_eps : 0 ≤ ε * (Nat.choose B (s₀ + 1) : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
  -- Align DecidablePred instances cleanly via proof irrelevance
  have hEqInst : ∀ (ρ : FinDist (Fin M → Bool)) (T : Finset (Fin B))
      (inst1 inst2 : DecidablePred (fun z => ∀ i ∈ T, E i z)),
      @FinDist.event _ _ ρ _ inst1 = @FinDist.event _ _ ρ _ inst2 := fun _ _ _ _ => by
    congr 1
  have hEqEx : ∀ (ρ : FinDist (Fin M → Bool))
      (inst1 inst2 : DecidablePred (fun z => ∃ i ∈ (Finset.univ : Finset (Fin B)), E i z)),
      @FinDist.event _ _ ρ _ inst1 = @FinDist.event _ _ ρ _ inst2 := fun _ _ _ => by
    congr 1
  change |μ.event (fun z => ∃ i ∈ Finset.univ, E i z) - ν.event (fun z => ∃ i ∈ Finset.univ, E i z)| ≤
      (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1),
        ν.event (fun z => ∀ i ∈ T, E i z)) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B j : ℝ)
  rw [abs_le, heps_split]
  constructor
  · calc
      -((∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z)) +
          (ε * ∑ j ∈ Finset.Icc 1 s₀, (Nat.choose B j : ℝ) + ε * (Nat.choose B (s₀ + 1) : ℝ)))
        ≤ -((∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z)) +
            ε * ∑ j ∈ Finset.Icc 1 s₀, (Nat.choose B j : ℝ)) := by linarith
      _ ≤ (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
              ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) -
            ((∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
              ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) +
              ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z)) := by
            linarith [hsd0.1]
      _ ≤ μ.event (fun z => ∃ i ∈ Finset.univ, E i z) - ν.event (fun z => ∃ i ∈ Finset.univ, E i z) := by
            have h1 : (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
                ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) ≤
                μ.event (fun z => ∃ i ∈ Finset.univ, E i z) := by
                convert hμ_lo using 1
                · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
                · exact hEqEx _ _ _
            have h2 : ν.event (fun z => ∃ i ∈ Finset.univ, E i z) ≤
                (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
                  ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) +
                  ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z) := by
                convert hν_hi using 1
                · exact hEqEx _ _ _
                · congr 1
                  · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
                  · exact Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _
            linarith
  · calc
      μ.event (fun z => ∃ i ∈ Finset.univ, E i z) - ν.event (fun z => ∃ i ∈ Finset.univ, E i z)
        ≤ ((∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
              ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) +
            ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), μ.event (fun z => ∀ i ∈ T, E i z)) -
          (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
              ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) := by
            have h1 : μ.event (fun z => ∃ i ∈ Finset.univ, E i z) ≤
                (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
                  ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, μ.event (fun z => ∀ i ∈ T, E i z)) +
                  ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), μ.event (fun z => ∀ i ∈ T, E i z) := by
                convert hμ_hi using 1
                · exact hEqEx _ _ _
                · congr 1
                  · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
                  · exact Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _
            have h2 : (∑ j ∈ Finset.Icc 1 s₀, ((-1 : ℝ) ^ (j - 1)) *
                ∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard j, ν.event (fun z => ∀ i ∈ T, E i z)) ≤
                ν.event (fun z => ∃ i ∈ Finset.univ, E i z) := by
                convert hν_lo using 1
                · refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => hEqInst _ _ _ _)
                · exact hEqEx _ _ _
            linarith
      _ ≤ (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1), ν.event (fun z => ∀ i ∈ T, E i z)) +
            (ε * ∑ j ∈ Finset.Icc 1 s₀, (Nat.choose B j : ℝ) + ε * (Nat.choose B (s₀ + 1) : ℝ)) := by
            linarith [hsd0.2, htd.2]

end TribesFooling

section MonotoneNOBF

variable {M : ℕ}

/-- Force all coordinates outside the good set `G` to `false`. -/
def fixZero (G : Finset (Fin M)) (z : Fin M → Bool) : Fin M → Bool :=
  fun j => if j ∈ G then z j else false

/-- Force all coordinates outside the good set `G` to `true`. -/
def fixOne (G : Finset (Fin M)) (z : Fin M → Bool) : Fin M → Bool :=
  fun j => if j ∈ G then z j else true

lemma fixZero_le (G : Finset (Fin M)) (z : Fin M → Bool) : fixZero G z ≤ z := by
  intro j
  unfold fixZero
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

lemma le_fixOne (G : Finset (Fin M)) (z : Fin M → Bool) : z ≤ fixOne G z := by
  intro j
  unfold fixOne
  split_ifs
  · exact le_rfl
  · exact Bool.le_true _

/-- Monotone Sandwich Lemma for NOBF sources:
fixing all bad coordinates to `false` lower-bounds `μ(f = true)`, and fixing them to `true`
upper-bounds `μ(f = true)`. Both bounds depend ONLY on the good coordinates `G`. -/
theorem nobf_monotone_sandwich (μ : FinDist (Fin M → Bool))
    (f : (Fin M → Bool) → Bool) (hf : Monotone f) (G : Finset (Fin M)) :
    μ.event (fun z => f (fixZero G z) = true) ≤ μ.event (fun z => f z = true) ∧
    μ.event (fun z => f z = true) ≤ μ.event (fun z => f (fixOne G z) = true) := by
  constructor
  · apply μ.event_mono
    intro z hz
    have hle := hf (fixZero_le G z)
    rw [hz] at hle
    cases h : f z
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  · apply μ.event_mono
    intro z hz
    have hle := hf (le_fixOne G z)
    rw [hz] at hle
    cases h : f (fixOne G z)
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl

end MonotoneNOBF

end Erdos78CZ16

end

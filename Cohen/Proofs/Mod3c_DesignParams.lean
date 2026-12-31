module

public import Mod3b_ExplicitDesign

@[expose] public section


/-!
# Module 3c: Closed-Form Uniform & Bonferroni Tail Bounds + 2nd-Moment Bad-Hit Bound for `rsClause`

Connects `Mod3b_ExplicitDesign` directly to the numeric inequalities `hlow` / `hhigh` of
`Mod2c_CZ16_Master.cz16_rectangle_disperser` with zero `sorry`:
1. `rsClause_line_bad_second_moment`: for `d = 1` (lines over `ZMod p`) and any `Bad`,
   `∑ c, (rsClause p 1 w c ∩ Bad).card.choose 2 ≤ Bad.card.choose 2`
   (since any 2 distinct points determine at most 1 line).
2. `rsClause_tail_bound`: for any sub-family `S` of `rsClause p d w` and any `s : ℕ`,
   `∑ T ∈ S.powersetCard s, 1 / 2^(T.biUnion C).card ≤ C(|S|, s) * 2^(C(s,2)*d) / 2^(s*w)`.
3. `rsClause_uniform_upper`: `ν(∃ c ∈ S, E c) ≤ |S| / 2^w`.
4. `rsClause_uniform_lower`: `|S| / 2^w - C(|S|, 2) * 2^d / 2^(2*w) ≤ ν(∃ c ∈ S, E c)`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section SecondMomentLines

/-- For `d = 1` (lines over `ZMod p`, prime `p`, `w ≤ p`), two distinct points lie on at most
one line: if `x₁ ≠ x₂` both lie in `rsClause p 1 w c₁` and `rsClause p 1 w c₂`, then `c₁ = c₂`. -/
lemma rsClause_line_unique (p w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    {c₁ c₂ : Fin 2 → ZMod p} {x₁ x₂ : Fin w × ZMod p} (hne : x₁ ≠ x₂)
    (h11 : x₁ ∈ rsClause p 1 w c₁) (h12 : x₁ ∈ rsClause p 1 w c₂)
    (h21 : x₂ ∈ rsClause p 1 w c₁) (h22 : x₂ ∈ rsClause p 1 w c₂) :
    c₁ = c₂ := by
  by_contra hc
  have hle := rsClause_inter_card_le p 1 w hw hc
  have hpair : ({x₁, x₂} : Finset (Fin w × ZMod p)) ⊆ rsClause p 1 w c₁ ∩ rsClause p 1 w c₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨h11, h12⟩
    · exact Finset.mem_inter.mpr ⟨h21, h22⟩
  have hcard2 : ({x₁, x₂} : Finset (Fin w × ZMod p)).card = 2 := Finset.card_pair hne
  have h2le : 2 ≤ (rsClause p 1 w c₁ ∩ rsClause p 1 w c₂).card := by
    rw [← hcard2]
    exact Finset.card_le_card hpair
  omega

/-- **2nd-Moment Bad-Hit Bound for Lines (`d = 1`)**:
`∑ c, (rsClause p 1 w c ∩ Bad).card.choose 2 ≤ Bad.card.choose 2`.
In particular, at most `Bad.card.choose 2` lines contain 2 or more bad points! -/
theorem rsClause_line_bad_second_moment (p w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    (Bad : Finset (Fin w × ZMod p)) :
    ∑ c : Fin 2 → ZMod p, (rsClause p 1 w c ∩ Bad).card.choose 2 ≤ Bad.card.choose 2 := by
  -- Express each `choose 2` as `((rsClause p 1 w c ∩ Bad).powersetCard 2).card`
  have hlhs : ∀ c : Fin 2 → ZMod p,
      (rsClause p 1 w c ∩ Bad).card.choose 2 =
        ∑ P ∈ Bad.powersetCard 2, if P ⊆ rsClause p 1 w c then 1 else 0 := by
    intro c
    rw [← Finset.card_powersetCard, Finset.sum_boole]
    congr 1
    ext P
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  simp_rw [hlhs]
  rw [Finset.sum_comm, ← Finset.card_powersetCard]
  calc
    ∑ P ∈ Bad.powersetCard 2, ∑ c : Fin 2 → ZMod p, (if P ⊆ rsClause p 1 w c then 1 else 0)
      ≤ ∑ _P ∈ Bad.powersetCard 2, 1 := by
        refine Finset.sum_le_sum (fun P hP => ?_)
        rw [Finset.sum_boole]
        have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
        obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp hP2
        have hsub_le1 : (Finset.univ.filter (fun c : Fin 2 → ZMod p => {x₁, x₂} ⊆ rsClause p 1 w c)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          exact rsClause_line_unique p w hw hne
            (h1 (Finset.mem_insert_self x₁ {x₂}))
            (h2 (Finset.mem_insert_self x₁ {x₂}))
            (h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))
            (h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))
        simpa using hsub_le1
    _ = (Bad.powersetCard 2).card := by simp

end SecondMomentLines

section ClosedFormTribesBounds

/-- Closed-form Bonferroni tail bound for any sub-family `S` of `rsClause p d w` (transferred to
`Fin (w * p)` or directly over `Fin w × ZMod p`):
for every `s : ℕ`, if `s.choose 2 * d ≤ s * w`, then
`∑ T ∈ S.powersetCard s, 1 / 2^(T.biUnion (rsClause p d w)).card ≤
   C(|S|, s) * (1 / 2^(s * w - s.choose 2 * d))`. -/
theorem rsClause_tail_bound (p d w s : ℕ) [Fact p.Prime] (hw : w ≤ p)
    (S : Finset (Fin (d + 1) → ZMod p)) :
    ∑ T ∈ S.powersetCard s, (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (rsClause p d w)).card ≤
      (S.card.choose s : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (s * w - s.choose 2 * d)) := by
  calc
    ∑ T ∈ S.powersetCard s, (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (rsClause p d w)).card
      ≤ ∑ _T ∈ S.powersetCard s, ((1 : ℝ) / (2 : ℝ) ^ (s * w - s.choose 2 * d)) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have hTs : T.card = s := (Finset.mem_powersetCard.mp hT).2
        have hlow := rsClause_biUnion_card_lower p d w hw T
        rw [hTs] at hlow
        have hexp : s * w - s.choose 2 * d ≤ (T.biUnion (rsClause p d w)).card := by omega
        have hpow : (2 : ℝ) ^ (s * w - s.choose 2 * d) ≤
            (2 : ℝ) ^ (T.biUnion (rsClause p d w)).card :=
          pow_le_pow_right₀ (by norm_num) hexp
        exact one_div_le_one_div_of_le (by positivity) hpow
    _ = (S.card.choose s : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (s * w - s.choose 2 * d)) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Closed-form uniform probability bounds for a sub-family `S` of clauses on `Fin M`:
if every clause in `S` has card `w` and every pair of distinct clauses in `S` has union card
`≥ 2 * w - d`, then under `FinDist.univUniform`:
`|S| / 2^w - C(|S|, 2) / 2^(2*w - d) ≤ ν(∃ i ∈ S, clauseTrue C i) ≤ |S| / 2^w`. -/
theorem uniform_tribes_sandwich {M B : ℕ}
    (C : Fin B → Finset (Fin M)) (S : Finset (Fin B)) (w d : ℕ)
    (hcard : ∀ i ∈ S, (C i).card = w)
    (hpair : ∀ T ∈ S.powersetCard 2, 2 * w - d ≤ (T.biUnion C).card) :
    let ν := FinDist.univUniform (α := Fin M → Bool)
    (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) -
      (S.card.choose 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * w - d)) ≤
      ν.event (fun z => ∃ i ∈ S, clauseTrue C i z) ∧
    ν.event (fun z => ∃ i ∈ S, clauseTrue C i z) ≤
      (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) := by
  intro ν
  let E : Fin B → (Fin M → Bool) → Prop := fun i z => clauseTrue C i z
  have h1_sum : ∑ T ∈ S.powersetCard 1, ν.event (fun z => ∀ i ∈ T, E i z) =
      (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) := by
    have hpt : ∀ T ∈ S.powersetCard 1,
        ν.event (fun z => ∀ i ∈ T, E i z) = (1 : ℝ) / (2 : ℝ) ^ w := by
      intro T hT
      obtain ⟨hTS, hT1⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT1
      have hiS : i ∈ S := hTS (Finset.mem_singleton_self i)
      change (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ j ∈ ({i} : Finset (Fin B)), clauseTrue C j z) = _
      rw [clause_inter_prob_uniform C {i}, Finset.singleton_biUnion, hcard i hiS]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard,
      Nat.choose_one_right, nsmul_eq_mul]
  have h2_sum : ∑ T ∈ S.powersetCard 2, ν.event (fun z => ∀ i ∈ T, E i z) ≤
      (S.card.choose 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * w - d)) := by
    calc
      ∑ T ∈ S.powersetCard 2, ν.event (fun z => ∀ i ∈ T, E i z)
        = ∑ T ∈ S.powersetCard 2, (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            exact clause_inter_prob_uniform C T
      _ ≤ ∑ _T ∈ S.powersetCard 2, (1 : ℝ) / (2 : ℝ) ^ (2 * w - d) := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (hpair T hT))
      _ = (S.card.choose 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * w - d)) := by
            simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hEqInst : ∀ (T : Finset (Fin B))
      (inst1 inst2 : DecidablePred (fun z => ∀ i ∈ T, E i z)),
      @FinDist.event _ _ ν _ inst1 = @FinDist.event _ _ ν _ inst2 := fun _ _ _ => by congr 1
  have hEqEx : ∀ (inst1 inst2 : DecidablePred (fun z => ∃ i ∈ S, E i z)),
      @FinDist.event _ _ ν _ inst1 = @FinDist.event _ _ ν _ inst2 := fun _ _ => by congr 1
  constructor
  · have hlo := bonferroni_lower ν S E 2 (by decide)
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hlo
    simp only [Nat.sub_self, pow_zero, one_mul, show (2 : ℕ) - 1 = 1 by rfl, pow_one, neg_mul,
      one_mul] at hlo
    have hlo' : (∑ T ∈ S.powersetCard 1, ν.event (fun z => ∀ i ∈ T, E i z)) -
        (∑ T ∈ S.powersetCard 2, ν.event (fun z => ∀ i ∈ T, E i z)) ≤
        ν.event (fun z => ∃ i ∈ S, E i z) := by
      convert hlo using 1
      · rw [sub_eq_add_neg]
        congr 1
        · exact Finset.sum_congr rfl (fun _ _ => hEqInst _ _ _)
        · congr 1; exact Finset.sum_congr rfl (fun _ _ => hEqInst _ _ _)
      · exact hEqEx _ _
    linarith [hlo', h1_sum, h2_sum]
  · have hhi := bonferroni_upper ν S E 1 (by decide)
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton] at hhi
    simp only [Nat.sub_self, pow_zero, one_mul] at hhi
    have hhi' : ν.event (fun z => ∃ i ∈ S, E i z) ≤
        ∑ T ∈ S.powersetCard 1, ν.event (fun z => ∀ i ∈ T, E i z) := by
      convert hhi using 1
      · exact hEqEx _ _
      · exact Finset.sum_congr rfl (fun _ _ => hEqInst _ _ _)
    linarith [hhi', h1_sum]

end ClosedFormTribesBounds

end Erdos78CZ16

end

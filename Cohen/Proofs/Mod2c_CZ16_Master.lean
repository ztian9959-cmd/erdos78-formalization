module

public import Mod2b_ChainRule_Hash
public import Mod3_ResilientNOBF

@[expose] public section


/-!
# Module 2c: Markov Bad-Row Bound & CZ16 End-to-End Rectangle Disperser Theorem

Bridges Module 2 (two-source → NOBF table) and Module 3 (monotone Tribes on NOBF sources)
with zero `sorry`:
1. `markov_good_x_exists`: if the average bad-row rate over `(x ~ μ_X, s ~ Fin M)` is `< q / M`,
   then there exists `x₀` in `μ_X`'s support with at most `q` bad rows (`|Good x₀| ≥ M - q`).
2. `cz16_rectangle_disperser`: end-to-end CZ16 disperser theorem — given two nonempty sets
   `A : Finset α`, `B : Finset β`, a table function `rowBit : α → β → Fin M → Bool`,
   and a monotone Tribes clause family `C : Fin B_cl → Finset (Fin M)`, if the table satisfies
   the CZ16 NOBF condition on `A × B` and `C` satisfies the three elementary resilience bounds,
   then `fun x y => tribesBool C (rowBit x y)` hits BOTH `true` and `false` on `A × B`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section MarkovBadRows

variable {α : Type*} [Fintype α]

/-- **Markov Existence of a Good Row-Selector `x₀`**:
If `isBad : α → Fin M → Prop` satisfies
`∑ s : Fin M, μ.event (fun x => isBad x s) < (q + 1 : ℝ)`
(i.e. expected number of bad coordinates under `x ~ μ` is strictly less than `q + 1`),
then there exists `x₀` in `μ`'s support (`0 < μ.prob x₀`) with at most `q` bad coordinates
(equivalently, at least `M - q` good coordinates). -/
theorem markov_good_x_exists {M : ℕ} (μ : FinDist α)
    (isBad : α → Fin M → Prop) [∀ x s, Decidable (isBad x s)] (q : ℕ)
    (havg : ∑ s : Fin M, μ.event (fun x => isBad x s) < (q + 1 : ℝ)) :
    ∃ x₀ : α, 0 < μ.prob x₀ ∧
      M - q ≤ (Finset.univ.filter (fun s : Fin M => ¬ isBad x₀ s)).card := by
  -- Express ∑ s, μ.event (isBad · s) as μ.expect (badCount)
  have hexp : ∑ s : Fin M, μ.event (fun x => isBad x s) =
      μ.expect (fun x => ((Finset.univ.filter (fun s : Fin M => isBad x s)).card : ℝ)) := by
    have h1 : ∀ s : Fin M, μ.event (fun x => isBad x s) =
        μ.expect (fun x => if isBad x s then (1 : ℝ) else 0) :=
      fun s => μ.event_eq_expect (fun x => isBad x s)
    simp_rw [h1]
    rw [← μ.expect_sum]
    unfold FinDist.expect
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    dsimp only
    rw [Finset.sum_boole]
  -- By contradiction: if every support point had ≥ q + 1 bad coordinates, expectation ≥ q + 1
  by_contra hno
  push Not at hno
  have hge : (q + 1 : ℝ) ≤
      μ.expect (fun x => ((Finset.univ.filter (fun s : Fin M => isBad x s)).card : ℝ)) := by
    calc
      (q + 1 : ℝ) = (q + 1 : ℝ) * ∑ x : α, μ.prob x := by rw [μ.sum_eq_one, mul_one]
      _ = ∑ x : α, μ.prob x * (q + 1 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      _ ≤ ∑ x : α, μ.prob x * ((Finset.univ.filter (fun s : Fin M => isBad x s)).card : ℝ) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            by_cases hpos : 0 < μ.prob x
            · apply mul_le_mul_of_nonneg_left _ hpos.le
              have hlt := hno x hpos
              have hcomp : (Finset.univ.filter (fun s : Fin M => isBad x s)).card +
                  (Finset.univ.filter (fun s : Fin M => ¬ isBad x s)).card = M := by
                rw [← Finset.card_union_of_disjoint]
                · have hu : Finset.univ.filter (fun s : Fin M => isBad x s) ∪
                      Finset.univ.filter (fun s : Fin M => ¬ isBad x s) = Finset.univ := by
                    ext s; simp [em]
                  rw [hu, Finset.card_univ, Fintype.card_fin]
                · rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  exact (Finset.mem_filter.mp hs2).2 (Finset.mem_filter.mp hs1).2
              have hbad_ge : q + 1 ≤ (Finset.univ.filter (fun s : Fin M => isBad x s)).card := by
                omega
              exact_mod_cast hbad_ge
            · have hzero : μ.prob x = 0 := le_antisymm (not_lt.mp hpos) (μ.nonneg x)
              simp [hzero]
  linarith

end MarkovBadRows

section CZ16Master

variable {α β : Type*} [Fintype β] [DecidableEq β]

/-- **CZ16 End-to-End Rectangle Disperser Master Theorem**:
Given nonempty subsets `A : Finset α`, `B : Finset β`, a row-bit generator
`rowBit : α → β → Fin M → Bool`, and a monotone Tribes clause family `C : Fin B_cl → Finset (Fin M)`
of width `≤ w`:
Suppose there exists `x₀ ∈ A` and a good coordinate set `G ⊆ Fin M` such that:
1. Under `y ~ uniform B`, the induced `M`-bit distribution `ρ := (uniform B).map (rowBit x₀)`
   is `(t, ε)`-almost `t`-wise independent on `G` with `(s₀ + 1) * w ≤ t` (even `s₀`);
2. On the clean clauses `Good = {i | C i ⊆ G}` and touched clauses `Touched = {i | ¬ C i ⊆ G}`:
   - Lower margin: `ν(Good) - tail(Good) - ε * ∑ C(|Good|, j) > 0`;
   - Upper margin: `ν(Good) + tail(Good) + ε * ∑ C(|Good|, j) + ∑_{i ∈ Touched} (2^(-|C i ∩ G|) + ε) < 1`.

Then `fun x y => tribesBool C (rowBit x y)` hits BOTH `true` and `false` on `A × B`! -/
theorem cz16_rectangle_disperser {M B_cl : ℕ}
    (A : Finset α) (B : Finset β) (hB : B.Nonempty)
    (rowBit : α → β → Fin M → Bool)
    (C : Fin B_cl → Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ i : Fin B_cl, (C i).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (x₀ : α) (hx₀ : x₀ ∈ A) (G : Finset (Fin M))
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (((FinDist.uniform B hB).map (rowBit x₀)).restrict I) FinDist.univUniform ≤ ε)
    (hlow :
      let Good := Finset.univ.filter (fun i : Fin B_cl => C i ⊆ G)
      0 < (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ Good, clauseTrue C i z) -
        (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card) -
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ))
    (hhigh :
      let Good := Finset.univ.filter (fun i : Fin B_cl => C i ⊆ G)
      let Touched := Finset.univ.filter (fun i : Fin B_cl => ¬ (C i ⊆ G))
      (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ Good, clauseTrue C i z) +
        (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ) +
        ∑ i ∈ Touched, ((1 : ℝ) / (2 : ℝ) ^ (C i ∩ G).card + ε) < 1) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B, tribesBool C (rowBit x y) = b := by
  set μY := FinDist.uniform B hB
  set ρ := μY.map (rowBit x₀)
  have hρ_lo := tribes_nobf_lower ρ C G w s₀ t ε hε heven hwidth ht htwise
  have hρ_hi := tribes_nobf_upper ρ C G w s₀ t ε hε heven hwidth ht htwise
  have hpos : 0 < ρ.event (tribesProp C) := lt_of_lt_of_le hlow hρ_lo
  have hlt : ρ.event (tribesProp C) < 1 := lt_of_le_of_lt hρ_hi hhigh
  obtain ⟨⟨z₁, hz₁_pos, hz₁_true⟩, ⟨z₀, hz₀_pos, hz₀_false⟩⟩ :=
    support_hits_both_of_strict_prob ρ (tribesProp C) hpos hlt
  -- Pull back support points z₁, z₀ from ρ = μY.map (rowBit x₀) to y₁, y₀ ∈ B
  have hpull : ∀ z : Fin M → Bool, 0 < ρ.prob z → ∃ y ∈ B, rowBit x₀ y = z := by
    intro z hz
    by_contra hno
    push Not at hno
    have hzero : ρ.prob z = 0 := by
      unfold ρ FinDist.map
      dsimp only
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hyz : rowBit x₀ y = z := (Finset.mem_filter.mp hy).2
      have hyB : y ∉ B := fun hmem => hno y hmem hyz
      unfold μY FinDist.uniform
      simp [hyB]
    linarith
  intro b
  cases b with
  | true =>
    obtain ⟨y₁, hy₁B, hy₁eq⟩ := hpull z₁ hz₁_pos
    exact ⟨x₀, hx₀, y₁, hy₁B, by unfold tribesBool; rw [hy₁eq]; exact decide_eq_true hz₁_true⟩
  | false =>
    obtain ⟨y₀, hy₀B, hy₀eq⟩ := hpull z₀ hz₀_pos
    exact ⟨x₀, hx₀, y₀, hy₀B, by unfold tribesBool; rw [hy₀eq]; exact decide_eq_false hz₀_false⟩

end CZ16Master

end Erdos78CZ16

end

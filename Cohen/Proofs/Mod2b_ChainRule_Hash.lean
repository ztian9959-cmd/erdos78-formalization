module

public import Mod2a_LeftoverHash

@[expose] public section


/-!
# Module 2b: Conditional Distributions, Min-Entropy Chain Rule, and Explicit ZMod p Universal Hash

Proves with zero `sorry`:
1. `condDist`: conditional distribution of `μ` given `g x = w` (when `marginalProb μ g w > 0`).
2. `law_of_total_prob`: `μ.event E = ∑ w with marginalProb μ g w > 0, marginalProb μ g w * (condDist ...).event E`.
3. `minEntropy_chain_rule`: if `μ` has min-entropy `≥ k` and `g : α → γ`, then the total probability
   of "bad" outcomes `w` whose conditional distribution fails min-entropy `k - log₂(|γ| / ε)` is `< ε`
   (more cleanly stated without logs: for every `δ > 0`, the bad event `{w | marginalProb μ g w < δ}`
   has total probability `≤ |γ| * δ`, and for every good `w` with `δ ≤ marginalProb μ g w`,
   `condDist` satisfies `∀ x, prob x ≤ 2^(-k) / δ`).
4. `affineHash`: explicit 2-universal hash family `(a, b) ↦ x ↦ a * x + b` over `ZMod p` (prime `p`),
   giving an explicit strong seeded extractor via `leftover_hash_lemma`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ConditionalMinEntropy

variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

/-- Marginal probability `P(g X = w)` under `μ`. -/
noncomputable def marginalProb (μ : FinDist α) (g : α → γ) (w : γ) : ℝ :=
  ∑ x : α with g x = w, μ.prob x

omit [Fintype γ] in
lemma marginalProb_nonneg (μ : FinDist α) (g : α → γ) (w : γ) :
    0 ≤ marginalProb μ g w :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

lemma sum_marginalProb (μ : FinDist α) (g : α → γ) :
    ∑ w : γ, marginalProb μ g w = 1 := by
  unfold marginalProb
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (f := μ.prob), μ.sum_eq_one]

/-- Conditional distribution of `μ` given `g x = w`, requiring `0 < marginalProb μ g w`. -/
noncomputable def condDist (μ : FinDist α) (g : α → γ) (w : γ)
    (hw : 0 < marginalProb μ g w) : FinDist α where
  prob x := if g x = w then μ.prob x / marginalProb μ g w else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hw.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hw.ne'

/-- Law of total probability for any decidable event `E`. -/
lemma law_of_total_prob (μ : FinDist α) (g : α → γ) (E : α → Prop) [DecidablePred E] :
    μ.event E = ∑ w : γ,
      if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (condDist μ g w hw).event E
      else 0 := by
  have hterm : ∀ w : γ,
      (if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (condDist μ g w hw).event E
      else 0) = ∑ x : α with g x = w, if E x then μ.prob x else 0 := by
    intro w
    split_ifs with hw
    · unfold FinDist.event condDist
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hgx : g x = w <;> by_cases hEx : E x <;> simp [hgx, hEx]
      exact mul_div_cancel₀ (μ.prob x) hw.ne'
    · have hzero : marginalProb μ g w = 0 :=
        le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      have hall : ∀ x ∈ Finset.univ.filter (fun x : α => g x = w), μ.prob x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).mp hzero
      symm
      refine Finset.sum_eq_zero (fun x hx => ?_)
      by_cases hEx : E x <;> simp [hEx, hall x hx]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (f := fun x => if E x then μ.prob x else 0)]
  unfold FinDist.event
  rw [Finset.sum_filter]

/-- **Min-Entropy Chain Rule (log-free form)**:
For any threshold `δ > 0`:
1. The total probability of low-mass fibers `{w | marginalProb μ g w < δ}` is at most `|γ| * δ`;
2. On every good fiber `w` with `δ ≤ marginalProb μ g w`, if `μ.HasMinEntropy k`, then every
   outcome `x` has conditional probability `≤ 2^(-k) / δ`. -/
theorem minEntropy_chain_rule (μ : FinDist α) (g : α → γ) (k δ : ℝ)
    (hk : μ.HasMinEntropy k) (hδ : 0 < δ) :
    (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w ≤ (Fintype.card γ : ℝ) * δ) ∧
    (∀ (w : γ) (hw : δ ≤ marginalProb μ g w),
      ∀ x : α, (condDist μ g w (lt_of_lt_of_le hδ hw)).prob x ≤ (2 : ℝ) ^ (-k) / δ) := by
  constructor
  · calc
      ∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w
        ≤ ∑ w : γ with marginalProb μ g w < δ, δ :=
          Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2.le)
      _ = ((Finset.univ.filter (fun w : γ => marginalProb μ g w < δ)).card : ℝ) * δ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card γ : ℝ) * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ.le
          exact_mod_cast Finset.card_le_univ _
  · intro w hw x
    unfold condDist
    dsimp only
    split_ifs
    · calc
        μ.prob x / marginalProb μ g w
          ≤ (2 : ℝ) ^ (-k) / marginalProb μ g w :=
            div_le_div_of_nonneg_right (hk x) (lt_of_lt_of_le hδ hw).le
        _ ≤ (2 : ℝ) ^ (-k) / δ :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) hδ hw
    · exact div_nonneg (Real.rpow_nonneg (by norm_num) _) hδ.le

end ConditionalMinEntropy

section ExplicitAffineHash

/-- Explicit affine hash family over `ZMod p`: `h (a, b) x = a * x + b`. -/
def affineHash (p : ℕ) (s : ZMod p × ZMod p) (x : ZMod p) : ZMod p :=
  s.1 * x + s.2

/-- For any prime `p`, `affineHash p` is a 2-universal hash family! -/
theorem affineHash_isUniversal (p : ℕ) [Fact p.Prime] :
    IsUniversalHash (affineHash p) := by
  intro x₁ x₂ hne
  have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  -- Over the field `ZMod p`, `a * x₁ + b = a * x₂ + b ↔ a * (x₁ - x₂) = 0 ↔ a = 0`
  have hfilt : Finset.univ.filter (fun s : ZMod p × ZMod p => affineHash p s x₁ = affineHash p s x₂) =
      Finset.univ.image (fun b : ZMod p => ((0 : ZMod p), b)) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, affineHash]
    constructor
    · intro heq
      have ha0 : a * (x₁ - x₂) = 0 := by
        calc
          a * (x₁ - x₂) = (a * x₁ + b) - (a * x₂ + b) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right hsub_ne
      exact ⟨b, by simp [ha]⟩
    · rintro ⟨b', hb'⟩
      have ha : a = 0 := (Prod.mk.inj hb').1.symm
      simp [ha]
  rw [hfilt, Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2)]
  simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  rw [show (p : ℝ) / ((p : ℝ) * (p : ℝ)) = 1 / (p : ℝ) by field_simp [hp_ne]]

/-- Explicit strong seeded extractor from `affineHash p` via `leftover_hash_lemma`. -/
theorem affineHash_strongExt (p : ℕ) [Fact p.Prime] (k ε : ℝ)
    (hε : (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) * (2 : ℝ) ^ (-k)) ≤ ε) :
    IsStrongSeededExt (affineHash p) k ε := by
  apply isStrongSeededExt_of_universal (affineHash p) k ε (affineHash_isUniversal p)
  simpa [ZMod.card] using hε

end ExplicitAffineHash

end Erdos78CZ16

end

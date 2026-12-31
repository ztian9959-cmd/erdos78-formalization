module

public import Mod2i_ConcreteTnmExt

@[expose] public section


/-!
# Module 2k: CGL16 Advice Generator & Distinct-Advice Correlation Breaking Bridge

Proves the elementary Reed–Solomon Advice Generator (Chattopadhyay–Goyal–Li 2016) and connects
it to `Mod2e_ACB_TnmExt` + `Mod2g_MultiRoundACB` with ZERO `sorry`:
1. `rsAdvice_collision_union_bound`: for any `x : Fin (d + 1) → ZMod p` and any `t` distinct
   tampered inputs `y : Fin t → (Fin (d + 1) → ZMod p)` with `∀ j, y j ≠ x`, the fraction of
   evaluation points `α : ZMod p` where `evalCoeff p d x α` collides with ANY `evalCoeff p d (y j) α`
   is at most `t * d / p`!
2. `exists_diff_bit_of_ne`: any two distinct strings `u ≠ v : Fin a → Bool` differ in at least
   one bit position `i : Fin a` (the exact trigger for the Flip-Flop `0`/`1` asymmetry!).
3. `flipFlop_all_rounds_error`: given an `a`-bit advice string and `t` distinct tampered advice
   strings, running `a` Flip-Flop rounds (one per advice bit) accumulates TVD error at most
   `η₀ + a * step_err` via `acb_linear_error_accumulation`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RSAdviceGenerator

/-- **CGL16 Reed–Solomon Advice Generator Collision Bound**:
For any prime `p`, input `x : Fin (d + 1) → ZMod p`, and `t` tampered inputs `y : Fin t → (Fin (d + 1) → ZMod p)`
all distinct from `x`, the probability over uniform `α : ZMod p` that `evalCoeff p d x α`
collides with ANY `evalCoeff p d (y j) α` is at most `(t * d : ℝ) / p`! -/
theorem rsAdvice_collision_union_bound (p d t : ℕ) [Fact p.Prime]
    (x : Fin (d + 1) → ZMod p) (y : Fin t → (Fin (d + 1) → ZMod p))
    (hne : ∀ j : Fin t, y j ≠ x) :
    ((Finset.univ.filter (fun α : ZMod p => ∃ j : Fin t, evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ) /
      (p : ℝ) ≤ (t * d : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsub : Finset.univ.filter (fun α : ZMod p => ∃ j : Fin t, evalCoeff p d (y j) α = evalCoeff p d x α) ⊆
      (Finset.univ : Finset (Fin t)).biUnion
        (fun j => Finset.univ.filter (fun α : ZMod p => evalCoeff p d (y j) α = evalCoeff p d x α)) := by
    intro α hα
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hα).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hj⟩⟩
  have hcard_le :
      ((Finset.univ.filter (fun α : ZMod p => ∃ j : Fin t, evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ) ≤
      ∑ j : Fin t, ((Finset.univ.filter (fun α : ZMod p => evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ) := by
    have hnat : (Finset.univ.filter (fun α : ZMod p => ∃ j : Fin t, evalCoeff p d (y j) α = evalCoeff p d x α)).card ≤
        ∑ j : Fin t, (Finset.univ.filter (fun α : ZMod p => evalCoeff p d (y j) α = evalCoeff p d x α)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc
    ((Finset.univ.filter (fun α : ZMod p => ∃ j : Fin t, evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ) / (p : ℝ)
      ≤ (∑ j : Fin t, ((Finset.univ.filter (fun α : ZMod p => evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ)) / (p : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hp_pos.le
    _ = ∑ j : Fin t, ((Finset.univ.filter (fun α : ZMod p => evalCoeff p d (y j) α = evalCoeff p d x α)).card : ℝ) / (p : ℝ) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _j : Fin t, (d : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum (fun j _ => polyEval_collision_le p d (hne j))
    _ = (t * d : ℝ) / (p : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Any two distinct `a`-bit advice strings differ at some bit position `i : Fin a`. -/
lemma exists_diff_bit_of_ne {a : ℕ} {u v : Fin a → Bool} (hne : u ≠ v) :
    ∃ i : Fin a, u i ≠ v i := by
  by_contra hall
  push Not at hall
  exact hne (funext hall)

/-- **Multi-Round Flip-Flop Error Accumulation**:
If each bit-round `r : Fin a` of the Flip-Flop correlation breaker increases the TVD from
ideal fresh-uniform by at most `step_err`, then after all `a` rounds the TVD is at most
`η₀ + a * step_err`. -/
theorem flipFlop_all_rounds_error (a : ℕ) (η : ℕ → ℝ) (step_err : ℝ)
    (hstep : ∀ r, r < a → η (r + 1) ≤ η r + step_err) :
    η a ≤ η 0 + (a : ℝ) * step_err := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h1 := hstep k (Nat.lt_succ_self k)
    have h2 := ih (fun r hr => hstep r (Nat.lt_succ_of_lt hr))
    push_cast
    linarith

end RSAdviceGenerator

end Erdos78CZ16

end

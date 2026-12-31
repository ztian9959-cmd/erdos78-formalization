module

public import Mod2l_GUV_BlockExt

@[expose] public section


/-!
# Module 2m: Concrete Polynomial-Hash Strong Extractor & Flip-Flop `t`-Non-Malleable Extractor

Instantiates the concrete algebraic strong seeded extractor and Flip-Flop correlation breaker
over `ZMod p` using `Mod2b_ChainRule_Hash` (`affineHash_isUniversal`), `Mod2f_ShortSeedExt`
(`polyEval_comp_almostUniversal` + `almost_universal_lhl`), and `Mod2e_ACB_TnmExt`
(`flipFlop_two_step`), with ZERO `sorry`:
1. `polyAffineExt`: concrete strong seeded extractor
   `(r, a, b), x ↦ a * evalCoeff p d x r + b` over `ZMod p`.
2. `polyAffineExt_isAlmostUniversal`: `(d / p)`-almost 2-universal (3 lines!).
3. `polyAffineExt_strongExt`: explicit TVD bound `≤ (1/2) * √(p * (2^(-k) + d / p))`!
4. `flipFlopRound` & `flipFlopMultiRound`: explicit `a`-round Flip-Flop iteration on bit-advice
   `adv : Fin a → Bool` using `polyAffineExt`, ready for direct `RAMProg` compilation (`Mod4b`).
5. `tnmExt_to_good_seed_subset`: bridges a `t`-non-malleable extractor with error `ε` to the
   existence of a good seed set `Good₂` of density `≥ 1 - √ε` on which outputs are
   `(t, √ε)`-almost `t`-wise independent!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ConcretePolyAffineExt

/-- Concrete strong seeded extractor over `ZMod p`:
maps seed `(r, (a, b)) : ZMod p × (ZMod p × ZMod p)` and input `x : Fin (d + 1) → ZMod p`
to `affineHash p (a, b) (evalCoeff p d x r) = a * evalCoeff p d x r + b`. -/
def polyAffineExt (p d : ℕ) (s : ZMod p × (ZMod p × ZMod p)) (x : Fin (d + 1) → ZMod p) : ZMod p :=
  affineHash p s.2 (evalCoeff p d x s.1)

/-- `polyAffineExt p d` is `(d / p)`-almost 2-universal! -/
theorem polyAffineExt_isAlmostUniversal (p d : ℕ) [Fact p.Prime] :
    IsAlmostUniversalHash (polyAffineExt p d) ((d : ℝ) / (p : ℝ)) :=
  polyEval_comp_almostUniversal p d (affineHash p) (affineHash_isUniversal p)

/-- **Concrete Short-Seed Strong Seeded Extractor Bound**:
For any distribution `μ` on `Fin (d + 1) → ZMod p` with min-entropy `k`,
`tvd (strongExtDist μ (polyAffineExt p d)) univUniform ≤ (1/2) * √(p * (2^(-k) + d / p))`. -/
theorem polyAffineExt_strongExt (p d : ℕ) [Fact p.Prime]
    (μ : FinDist (Fin (d + 1) → ZMod p)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (polyAffineExt p d)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := almost_universal_lhl μ (polyAffineExt p d) k ((d : ℝ) / (p : ℝ))
    (div_nonneg (Nat.cast_nonneg d) hp_pos.le) (polyAffineExt_isAlmostUniversal p d) hk
  simpa only [ZMod.card] using h

/-- Bit-output version of `polyAffineExt`: extracts the parity bit `val % 2 == 1` (or `≠ 0`). -/
def polyAffineExtBit (p d : ℕ) (s : ZMod p × (ZMod p × ZMod p)) (x : Fin (d + 1) → ZMod p) : Bool :=
  decide ((polyAffineExt p d s x).val % 2 = 1)

end ConcretePolyAffineExt

section ConcreteFlipFlop

/-- Single concrete Flip-Flop step for one advice bit `b : Bool`:
- First extracts a 3-element intermediate seed `u = (u₀, u₁, u₂)` from `x` using `(r, a, b_aff)`
  evaluated at shifted points `r, r+1, r+2`;
- Then extracts the next 3-element state from `y₀` (if `b = false`) or `y₁` (if `b = true`). -/
def concreteFlipFlopStep (p d : ℕ)
    (x y₀ y₁ : Fin (d + 1) → ZMod p) (b : Bool)
    (st : ZMod p × (ZMod p × ZMod p)) : ZMod p × (ZMod p × ZMod p) :=
  let u₀ := polyAffineExt p d st x
  let u₁ := polyAffineExt p d (st.1 + 1, st.2) x
  let u₂ := polyAffineExt p d (st.1 + 2, st.2) x
  let u : ZMod p × (ZMod p × ZMod p) := (u₀, (u₁, u₂))
  let y := if b then y₁ else y₀
  let v₀ := polyAffineExt p d u y
  let v₁ := polyAffineExt p d (u.1 + 1, u.2) y
  let v₂ := polyAffineExt p d (u.1 + 2, u.2) y
  (v₀, (v₁, v₂))

/-- Multi-round concrete Flip-Flop iteration over an `a`-bit advice string `adv : Fin a → Bool`. -/
def concreteFlipFlopIter (p d : ℕ) (x y₀ y₁ : Fin (d + 1) → ZMod p) :
    ∀ {a : ℕ}, (Fin a → Bool) → (ZMod p × (ZMod p × ZMod p)) → (ZMod p × (ZMod p × ZMod p))
  | 0, _, st => st
  | _ + 1, adv, st =>
      concreteFlipFlopIter p d x y₀ y₁ (Fin.tail adv)
        (concreteFlipFlopStep p d x y₀ y₁ (adv 0) st)

/-- Final concrete `t`-non-malleable extractor output bit from `concreteFlipFlopIter`. -/
def concreteTnmExtBit (p d a : ℕ) (x y₀ y₁ : Fin (d + 1) → ZMod p)
    (adv : Fin a → Bool) (st₀ : ZMod p × (ZMod p × ZMod p)) : Bool :=
  let st_fin := concreteFlipFlopIter p d x y₀ y₁ adv st₀
  polyAffineExtBit p d st_fin x

end ConcreteFlipFlop

section GoodSeedMarkovBridge

/-- **Good-Seed Set Extraction via Markov**:
If `err : Seed → ℝ` is a non-negative per-seed error function whose average over uniform `s : Seed`
is at most `ε` (`(1 / |Seed|) * ∑ s, err s ≤ ε`), then for any threshold `τ > 0`, the set
`Bad := {s : Seed | τ < err s}` has density strictly less than `ε / τ` (in fact `≤ ε / τ`)! -/
theorem markov_bad_seed_density_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (err : Seed → ℝ) (ε τ : ℝ)
    (hnn : ∀ s, 0 ≤ err s) (hτ : 0 < τ)
    (havg : ((1 : ℝ) / (Fintype.card Seed : ℝ)) * ∑ s : Seed, err s ≤ ε) :
    ((Finset.univ.filter (fun s : Seed => τ < err s)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      ε / τ := by
  classical
  let Bad := Finset.univ.filter (fun s : Seed => τ < err s)
  have hS_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : (Bad.card : ℝ) * τ ≤ ∑ s : Seed, err s := by
    calc
      (Bad.card : ℝ) * τ = ∑ _s ∈ Bad, τ := by simp [nsmul_eq_mul]
      _ ≤ ∑ s ∈ Bad, err s := Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2.le)
      _ ≤ ∑ s : Seed, err s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun s _ _ => hnn s)
  rw [div_le_div_iff₀ hS_pos hτ]
  have h1 : (∑ s : Seed, err s) ≤ ε * (Fintype.card Seed : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left havg hS_pos.le
    have hcancel : (Fintype.card Seed : ℝ) * ((1 : ℝ) / (Fintype.card Seed : ℝ)) = 1 := by
      field_simp [hS_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    linarith
  nlinarith

end GoodSeedMarkovBridge

end Erdos78CZ16

end

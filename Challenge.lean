module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 78 — Explicit Ramsey Graph Variants (Cohen 2015 & Li 2023)

Self-contained Mathlib-only statement surface corresponding to
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/78.lean`,
commit `384a0d0e79b08027ae992a3feda8fa75c794806a`). Comparator checks this local
`Challenge` against `Solution.lean`, which connects the upstream proofs to these
local statements by rewriting with Lean-proved encoding equalities
(`encodeUnaryTriple_eq`, `encodeNatTriple_eq`):
1. `Erdos78Formalization.cohen` — Cohen (2015) explicit $2^{(\log \log n)^C}$ Ramsey graphs;
2. `Erdos78Formalization.li` — Li (2023) weakly explicit $(\log n)^C$ Ramsey graphs;
3. `Erdos78Formalization.li_strongly_explicit` — Li (2023) strongly explicit $(\log n)^C$ Ramsey graphs.
-/

@[expose] public section

open Filter Real Computability Turing

namespace Erdos78Formalization

/-- Self-delimiting bitstring encoding matching `FormalConjecturesForMathlib.Computability.BitstringEncoding`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Bitstring encoding of a Boolean. -/
def encodeBool (b : Bool) : List Bool := [b]

/-- Bitstring encoding of `List Bool` (three bits per entry, self-delimited). -/
def encodeBitList (l : List Bool) : List Bool :=
  ((l.map encodeBool).map delimit).flatten

/-- Bitstring encoding of `ℕ × ℕ × ℕ` (matching `BitstringEncoding (ℕ × ℕ × ℕ)`). -/
def encodeNatTriple (p : ℕ × ℕ × ℕ) : List Bool :=
  delimit (Computability.encodeNat p.1) ++
    (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)

/-- Bitstring encoding of `List Bool × ℕ × ℕ` (matching `BitstringEncoding (List Bool × ℕ × ℕ)`). -/
def encodeUnaryTriple (p : List Bool × ℕ × ℕ) : List Bool :=
  delimit (encodeBitList p.1) ++
    (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)

/-- Polynomial-time computability for a weakly explicit adjacency oracle `List Bool × ℕ × ℕ → Bool`. -/
def IsPolyTimeWeak (adj : List Bool × ℕ × ℕ → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime encodeUnaryTriple encodeBool adj)

/-- Polynomial-time computability for a strongly explicit adjacency oracle `ℕ × ℕ × ℕ → Bool`. -/
def IsPolyTimeStrong (adj : ℕ × ℕ × ℕ → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime encodeNatTriple encodeBool adj)

/-- Weakly explicit graph on `Fin n` (vertex count passed in unary as `List.replicate n true`). -/
def explicitGraph (adj : List Bool × ℕ × ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ adj (List.replicate n true, u, v)

/-- Strongly explicit graph on `Fin n` (vertex count passed in binary as `n`). -/
def stronglyExplicitGraph (adj : ℕ × ℕ × ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ adj (n, u, v)

/-- The graph `G` has neither a clique nor an independent set of size `m`. -/
def NoHomogeneousSet {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  G.CliqueFree m ∧ Gᶜ.CliqueFree m

/-- Cohen (2015): explicit graphs on `n` vertices with no homogeneous set of size `2^((log log n)^C)`. -/
theorem cohen :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTimeWeak adj ∧
      ∀ᶠ n in atTop,
        NoHomogeneousSet (explicitGraph adj n) ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊ := by
  sorry

/-- Li (2023): weakly explicit graphs on `n` vertices with no homogeneous set of size `(log n)^C`. -/
theorem li :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTimeWeak adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (explicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  sorry

/-- Li (2023): strongly explicit graphs on `n` vertices with no homogeneous set of size `(log n)^C`. -/
theorem li_strongly_explicit :
    ∃ C > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTimeStrong adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (stronglyExplicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  sorry

end Erdos78Formalization

end

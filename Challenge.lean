module

public import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős Problem 78 — Explicit Ramsey Graph Variants (Cohen & Li)

Trusted statement surface aligned definitionally with
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/78.lean`):
1. `Erdos78Formalization.cohen` — Cohen (2015) explicit $2^{(\log \log n)^C}$ Ramsey graphs;
2. `Erdos78Formalization.li` — Li (2023) weakly explicit $(\log n)^C$ Ramsey graphs;
3. `Erdos78Formalization.li_strongly_explicit` — Li (2023) strongly explicit $(\log n)^C$ Ramsey graphs.
-/

@[expose] public section

open Filter Real ComplexityTheory Erdos78

namespace Erdos78Formalization

theorem cohen :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        NoHomogeneousSet (explicitGraph adj n) ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊ := by
  sorry

theorem li :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (explicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  sorry

theorem li_strongly_explicit :
    ∃ C > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (stronglyExplicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  sorry

end Erdos78Formalization

end

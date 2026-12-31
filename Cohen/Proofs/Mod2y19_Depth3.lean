module

public import Mod2y18_Rows

@[expose] public section

namespace Erdos78CZ16
open Finset

theorem public_depth3 {X Y Z O : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [Nontrivial Y] [DecidableEq Y]
    [Fintype O] [Nonempty O] [DecidableEq O]
    {M R B_cl : ℕ} (A : Finset X) (hA : A.Nonempty) (B : Finset Z)
    (samp : Z → Fin M → Y) (out : X → Y → O) (bit : O → Bool)
    (hbit : (FinDist.univUniform (α := O)).map bit = FinDist.univUniform)
    (C : Fin R → Fin B_cl → Finset (Fin M))
    (w s₀ t q : ℕ) (ε τ : ℝ) (ht : 0 < τ)
    (hs : ∀ f : Fin t → Y → Y, (∀ i y, f i y ≠ y) →
      gapToUniform ((FinDist.uniform A hA).prod FinDist.univUniform)
        (fun z => ((z.2, fun i => out z.1 (f i z.2)),out z.1 z.2)) ≤ ε)
    (sample : ∀ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / τ →
      ∃ y ∈ B, ∃ G : Finset (Fin M), M - q ≤ G.card ∧
        Set.InjOn (samp y) (G : Set (Fin M)) ∧ ∀ j ∈ G, samp y j ∉ Bad)
    (heven : Even s₀) (hwidth : ∀ r b, (C r b).card ≤ w)
    (horder : (s₀+1)*w ≤ t+1)
    (hlow : ∀ G : Finset (Fin M), M - q ≤ G.card → ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ((t+1:ℕ):ℝ)*τ * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1)
    (hhigh : ∀ G : Finset (Fin M), M - q ≤ G.card → ∃ r : Fin R,
      let C' : Fin B_cl → Finset (Fin M) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ((t+1:ℕ):ℝ)*τ * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue C' b z)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool C (fun r => bit (out x (samp y r))) = b := by
  obtain ⟨Bad,hb,hrows⟩ := public_to_rows (M := M) (FinDist.uniform A hA) out bit hbit ε τ ht hs
  obtain ⟨y,hy,G,hsize,hi,hg⟩ := sample Bad hb
  exact cz16_depth3_rectangle_disperser A hA B samp (fun x u => bit (out x u))
    C w s₀ (t+1) (((t+1:ℕ):ℝ)*τ) (by positivity) heven hwidth horder y hy G
    (hrows _ G hi hg) (hlow G hsize) (hhigh G hsize)

end Erdos78CZ16

end

module

public import Mod2y21_TribesCost

@[expose] public section

namespace Erdos78CZ16
open Finset

def TribesBudget (R B q w s : ℕ) (ε : ℝ) : Prop :=
  (R:ℝ) * (Real.exp (-((B-q:ℕ):ℝ)*(1/2^w)) + tailCost B w s + ε*((B:ℝ)+1)^s) < 1 ∧
  tailCost B (w-1) s + ε*((B:ℝ)+1)^s <
    Real.exp (-2*(B:ℝ)*(1/2^w)) * (1-(q:ℝ)*(1/2^(w-1)))

theorem affine_costs (k w R q s : ℕ) (hR : R ≤ 2^(2*3^k))
    (hw : 0 < w) (hle : w ≤ 2^(2*3^k)) (hq : q^2 < R)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : TribesBudget R (2^(2*3^k)*(2^(2*3^k)/w)) q w s ε) :
    let M := 2^(2*3^k)*2^(2*3^k)
    let B_cl := 2^(2*3^k)*(2^(2*3^k)/w)
    let C := affinePartClause k w R hR
    (∀ G : Finset (Fin M), M - q ≤ G.card → ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard s, (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 s, (Nat.choose Good.card j : ℝ)) < 1) ∧
    (∀ G : Finset (Fin M), M - q ≤ G.card → ∃ r : Fin R,
      let C' : Fin B_cl → Finset (Fin M) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard s,
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 s, (Nat.choose B_cl j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue C' b z)) := by
  intro M B_cl C
  have hd (r : Fin R) (i j : Fin B_cl) (hn : i ≠ j) : Disjoint (C r i) (C r j) :=
    affinePartClause_disjoint k w R hR hw hle r hn
  have hc := affinePartClause_card k w R hR hw hle
  have hm (G : Finset (Fin M)) (hg : M-q ≤ G.card) : (univ \ G).card ≤ q := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  constructor
  · intro G hg
    have H := sum_le_sum (s := (univ : Finset (Fin R)))
      (fun r _ => clean_cost (C r) G q w s ε he hg (hd r) (hc r))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    exact H.trans_lt hb.1
  · intro G hg
    have hbad := hm G hg
    obtain ⟨r,ht,hr⟩ := affinePart_exists_good_slope k w R hR hw hle G
      ((Nat.pow_le_pow_left hbad 2).trans_lt hq)
    exact ⟨r, shrunk_cost (C r) G q w s ε hw (hd r) (hc r) (ht.trans hbad) hr he hb.2⟩

end Erdos78CZ16

end

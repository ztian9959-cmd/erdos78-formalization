module

public import Mod2y20_PointDepth
public import Mod3e_Depth3Numeric

@[expose] public section


namespace Erdos78CZ16
open Finset
variable {M B : ℕ}

theorem touched_le (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    (univ.filter (fun i => ¬ C i ⊆ G)).card ≤ (univ \ G).card := by
  classical
  let S := univ.filter (fun i => ¬ C i ⊆ G)
  have h : ∀ i : S, ∃ z : ↥(univ \ G), z.val ∈ C i.val := by
    intro i
    obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp (mem_filter.mp i.property).2
    exact ⟨⟨z,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩,hz⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    have hm := hf i
    rw [he] at hm
    exact Finset.disjoint_left.mp (hd _ _ hn) hm (hf j)
  simpa only [Fintype.card_coe, S] using Fintype.card_le_of_injective f hi

noncomputable def tailCost (B w s : ℕ) : ℝ :=
  ((B:ℝ) * (1 / (2:ℝ)^w))^s / s.factorial

theorem uniform_tail (C : Fin B → Finset (Fin M)) (S : Finset (Fin B)) (w s : ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hw : ∀ i, w ≤ (C i).card) :
    (∑ T ∈ S.powersetCard s, (1:ℝ) / 2^(T.biUnion C).card) ≤ tailCost B w s := by
  have hcard : S.card ≤ B := by simpa using S.card_le_univ
  have hmass : (∑ i ∈ S, (1:ℝ) / 2^(C i).card) ≤ (B:ℝ)*(1/2^w) := by
    calc
      _ ≤ ∑ _i ∈ S, (1:ℝ)/2^w := by
        apply sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hw i))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  unfold tailCost
  rw [le_div_iff₀' (by positivity)]
  exact (disjoint_tribes_tail_le C S s (fun i _ j _ => hd i j)).trans
    (pow_le_pow_left₀ (by positivity) hmass s)

theorem clean_cost (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (q w s : ℕ) (ε : ℝ) (he : 0 ≤ ε) (hq : M-q ≤ G.card)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hw : ∀ i, (C i).card = w) :
    let S := univ.filter (fun i => C i ⊆ G)
    (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ S, clauseTrue C i z)) +
      (∑ T ∈ S.powersetCard s, (1:ℝ)/2^(T.biUnion C).card) +
      ε * ∑ i ∈ Icc 1 s, (S.card.choose i : ℝ) ≤
    Real.exp (-((B-q:ℕ):ℝ)*(1/2^w)) + tailCost B w s + ε*((B:ℝ)+1)^s := by
  intro S
  have ht := touched_le C G hd
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at ht
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin B))) (fun i => C i ⊆ G)
  rw [card_univ,Fintype.card_fin] at hh
  have hs : B-q ≤ S.card := by unfold S; omega
  have hu : S.card ≤ B := by simpa using S.card_le_univ
  apply add_le_add
  · apply add_le_add
    · refine (disjoint_tribes_clean_zero_le C S w (fun i _ j _ => hd i j)
        (fun i _ => hw i)).trans ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (by exact_mod_cast hs)) (by positivity))
    exact uniform_tail C S w s hd (fun i => (hw i).ge)
  exact mul_le_mul_of_nonneg_left ((sum_choose_le_pow S.card s).trans
    (pow_le_pow_left₀ (by positivity) (by gcongr) s)) he


theorem shrunk_cost (C : Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (q w s : ℕ) (ε : ℝ) (hw1 : 1 ≤ w)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hw : ∀ i, (C i).card = w)
    (ht : (univ.filter (fun i => ¬ C i ⊆ G)).card ≤ q)
    (hr : ∀ i, w-1 ≤ (C i ∩ G).card)
    (he : 0 ≤ ε)
    (hc : tailCost B (w-1) s + ε*((B:ℝ)+1)^s <
      Real.exp (-2*(B:ℝ)*(1/2^w)) * (1-(q:ℝ)*(1/2^(w-1)))) :
    let D := fun i => C i ∩ G
    (∑ T ∈ (univ : Finset (Fin B)).powersetCard s, (1:ℝ)/2^(T.biUnion D).card) +
      ε * ∑ i ∈ Icc 1 s, (B.choose i : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ i ∈ univ, clauseTrue D i z) := by
  intro D
  have hd' : ∀ i j, i ≠ j → Disjoint (D i) (D j) :=
    fun i j hn => (hd i j hn).mono (inter_subset_left) (inter_subset_left)
  exact lt_of_le_of_lt (add_le_add (uniform_tail D univ (w-1) s hd' hr)
    (mul_le_mul_of_nonneg_left (sum_choose_le_pow B s) he))
    (hc.trans_le (disjoint_tribes_shrunk_zero_ge C G w 1 q hw1 hd hw ht hr))

end Erdos78CZ16

end

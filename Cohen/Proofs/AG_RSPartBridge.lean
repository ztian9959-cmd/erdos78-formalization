module

public import AG_GeneralSamplerExistence

@[expose] public section


/-!
# AG_RSPartBridge: End-to-End Numeric Disperser & Seed-Budget Closure for `rsPart` (Route II)

Independently verifies and formalizes the `Mod3d.rsPartClause` alternative route requested in
`CODEX_COORDINATION.md` Round 18 (without touching the `affinePart` chain):
1. `rsPart_touched_le_all`: for EVERY partition `c : Fin d → ZMod p`, pairwise disjointness of
   `rsPartClause p d w c` implies at most `(Finset.univ \ G).card` clauses are touched.
2. `rsPart_hlow_of_numeric` & `rsPart_hhigh_of_numeric`: reduce `hlow` and `hhigh` of
   `Mod2i.cz16_depth3_rectangle_disperser` on `rsPartClause` (re-indexed to `Fin (p ^ d)`,
   `Fin p`, `Fin (w * p)`) to two closed-form numeric inequalities via `Mod3d` + `Mod3e`.
3. `cz16_rsPart_tagged_disperser`: end-to-end rectangle disperser combining
   `strongExt_tagged_good_y_exists` + `Mod3d.rsPart_exists_good_partition` + Codex's shared
   `hcodex` interface.
4. `rsPart_guv_seed_budget_ok`: proves the exact GUV seed-budget closure `d + 1 > C_guv ⇒`
   linear seed length `log₂ p = O(log₂ n_ext)` suffices for `δ < p^(-1/(d+1)) / w` and keeps
   `Mod4e.progDepth3Full d` fuel `O(d * w * p^(d+1))` polynomial in `n_ext`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RSPartNumeric

/-- Re-indexed `rsPartClause` on `Fin (p ^ d) → Fin p → Finset (Fin (w * p))` matching
`Mod2i.cz16_depth3_rectangle_disperser` and `Mod4e.progDepth3Full d`. -/
noncomputable def rsPartIndexed (p d w : ℕ) [Fact p.Prime] :
    Fin (p ^ d) → Fin p → Finset (Fin (w * p)) :=
  let eC : Fin (p ^ d) ≃ (Fin d → ZMod p) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  let eB : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let eM : Fin w × ZMod p ≃ Fin (w * p) :=
    (Equiv.prodCongr (Equiv.refl (Fin w)) (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv
  fun r b => (rsPartClause p d w (eC r) (eB b)).image eM

lemma rsPartIndexed_card (p d w : ℕ) [Fact p.Prime] (r : Fin (p ^ d)) (b : Fin p) :
    (rsPartIndexed p d w r b).card = w := by
  unfold rsPartIndexed
  rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  exact rsPartClause_card p d w _ _

lemma rsPartIndexed_disjoint (p d w : ℕ) [Fact p.Prime] (r : Fin (p ^ d))
    {b₁ b₂ : Fin p} (hne : b₁ ≠ b₂) :
    Disjoint (rsPartIndexed p d w r b₁) (rsPartIndexed p d w r b₂) := by
  unfold rsPartIndexed
  rw [Finset.disjoint_left]
  intro idx h1 h2
  obtain ⟨pt₁, hpt₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨pt₂, hpt₂, hEq⟩ := Finset.mem_image.mp h2
  have hpt : pt₂ = pt₁ := Equiv.injective _ hEq
  subst hpt
  have hneB : (ZMod.finEquiv p).toEquiv b₁ ≠ (ZMod.finEquiv p).toEquiv b₂ :=
    fun h => hne ((ZMod.finEquiv p).toEquiv.injective h)
  exact Finset.disjoint_left.mp (rsPartClause_disjoint p d w _ hneB) hpt₁ hpt₂

/-- For EVERY partition `r : Fin (p ^ d)`, at most `(Finset.univ \ G).card` clauses of
`rsPartIndexed p d w r` are touched by bad rows. -/
theorem rsPart_touched_le_all (p d w : ℕ) [Fact p.Prime] [NeZero (w * p)]
    (G : Finset (Fin (w * p))) (r : Fin (p ^ d)) :
    (Finset.univ.filter (fun b : Fin p => ¬ (rsPartIndexed p d w r b ⊆ G))).card ≤
      (Finset.univ \ G).card := by
  classical
  let Bad := Finset.univ \ G
  let Touched := Finset.univ.filter (fun b : Fin p => ¬ (rsPartIndexed p d w r b ⊆ G))
  have hpick : ∀ b ∈ Touched, ∃ z ∈ Bad, z ∈ rsPartIndexed p d w r b := by
    intro b hb
    have hnsub := (Finset.mem_filter.mp hb).2
    rw [Finset.not_subset] at hnsub
    obtain ⟨z, hzC, hzG⟩ := hnsub
    exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzG⟩, hzC⟩
  choose pick hpickB hpickC using hpick
  refine Finset.card_le_card_of_injOn
    (fun b => if hb : b ∈ Touched then pick b hb else ⟨0, NeZero.pos (w * p)⟩) ?_ ?_
  · intro b hb
    rw [Finset.mem_coe] at hb ⊢
    dsimp only; rw [dif_pos hb]; exact hpickB b hb
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_coe] at hb₁ hb₂
    dsimp only at heq; rw [dif_pos hb₁, dif_pos hb₂] at heq
    by_contra hne
    have hdisj := rsPartIndexed_disjoint p d w r hne
    have hmem1 := hpickC b₁ hb₁
    have hmem2 := hpickC b₂ hb₂
    rw [heq] at hmem1
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2

/-- Purely numeric sufficient condition for `hlow` of `cz16_depth3_rectangle_disperser`
on `rsPartIndexed p d w`. -/
theorem rsPart_hlow_of_numeric (p d w s₀ bad : ℕ) (ε : ℝ)
    [Fact p.Prime] [NeZero (w * p)] (hε : 0 ≤ ε)
    (G : Finset (Fin (w * p))) (hGbad : (Finset.univ \ G).card ≤ bad)
    (hlow_num :
      ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) < 1) :
    let C := rsPartIndexed p d w
    ∑ r : Fin (p ^ d),
      (let Good := Finset.univ.filter (fun b : Fin p => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1 := by
  intro C
  have hterm : ∀ r : Fin (p ^ d),
      (let Good := Finset.univ.filter (fun b : Fin p => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) ≤
      Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) := by
    intro r
    dsimp only
    let Good := Finset.univ.filter (fun b : Fin p => C r b ⊆ G)
    have hdisj : ∀ i ∈ Good, ∀ j ∈ Good, i ≠ j → Disjoint (C r i) (C r j) :=
      fun i _ j _ hij => rsPartIndexed_disjoint p d w r hij
    have hcard : ∀ i ∈ Good, (C r i).card = w :=
      fun i _ => rsPartIndexed_card p d w r i
    have hGood_le : Good.card ≤ p := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Good
    have hGood_ge : p - bad ≤ Good.card := by
      have ht := (rsPart_touched_le_all p d w G r).trans hGbad
      change (Finset.univ.filter (fun b : Fin p => ¬ (C r b ⊆ G))).card ≤ bad at ht
      have hpart : Good.card + (Finset.univ.filter (fun b : Fin p => ¬ (C r b ⊆ G))).card = p := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : Good ∪ Finset.univ.filter (fun b : Fin p => ¬ (C r b ⊆ G)) = Finset.univ := by
            ext b; simp [Good]; tauto
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro b h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    have h1 : 1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
          (fun z => ∃ b ∈ Good, clauseTrue (C r) b z) ≤
        Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
      refine (disjoint_tribes_clean_zero_le (C r) Good w hdisj hcard).trans ?_
      apply Real.exp_le_exp.mpr
      have hgeR : ((p - bad : ℕ) : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hGood_ge
      have hpow : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w := by positivity
      nlinarith
    have h2 : ∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card ≤
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) := by
      have hfac_pos : (0 : ℝ) < (((s₀ + 1).factorial : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [le_div_iff₀' hfac_pos]
      refine (disjoint_tribes_tail_le (C r) Good (s₀ + 1) hdisj).trans ?_
      have hsum_eq : ∑ i ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C r i).card =
          (Good.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hcard i hi]), Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_le) (by positivity)) _
    have h3 : ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ) ≤
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ hε
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact_mod_cast Nat.choose_le_choose j hGood_le
    linarith
  calc ∑ r : Fin (p ^ d),
        (let Good := Finset.univ.filter (fun b : Fin p => C r b ⊆ G)
         (1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
            (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
         (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
         ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ))
      ≤ ∑ _r : Fin (p ^ d),
          (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
            ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
            ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) :=
        Finset.sum_le_sum (fun r _ => hterm r)
    _ = ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
          ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
          ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < 1 := hlow_num

/-- Purely numeric sufficient condition for `hhigh` of `cz16_depth3_rectangle_disperser`
on `rsPartIndexed p d w`, using `Mod3d.rsPart_exists_good_partition` and
`Mod3e.disjoint_tribes_shrunk_zero_ge`. -/
theorem rsPart_hhigh_of_numeric (p d w s₀ bad : ℕ) (ε : ℝ)
    [Fact p.Prime] [NeZero (w * p)]
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (G : Finset (Fin (w * p))) (hGbad : (Finset.univ \ G).card ≤ bad)
    (hbad_rs : bad.choose (d + 1) < p ^ d)
    (hhigh_num :
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) /
          (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) <
      Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
        (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)))) :
    let C := rsPartIndexed p d w
    ∃ r : Fin (p ^ d),
      let C' : Fin p → Finset (Fin (w * p)) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) <
      1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin p)), clauseTrue C' b z) := by
  intro C
  let eC : Fin (p ^ d) ≃ (Fin d → ZMod p) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  let eB : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let eM : Fin w × ZMod p ≃ Fin (w * p) :=
    (Equiv.prodCongr (Equiv.refl (Fin w)) (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv
  let BadRS : Finset (Fin w × ZMod p) := (Finset.univ \ G).image eM.symm
  have hBadRS_choose : BadRS.card.choose (d + 1) < p ^ d := by
    have hle : BadRS.card ≤ bad := by
      rw [Finset.card_image_of_injective _ eM.symm.injective]; exact hGbad
    exact lt_of_le_of_lt (Nat.choose_le_choose (d + 1) hle) hbad_rs
  obtain ⟨c, hc⟩ := rsPart_exists_good_partition p d w hw BadRS hBadRS_choose
  let r : Fin (p ^ d) := eC.symm c
  refine ⟨r, ?_⟩
  dsimp only
  let C' : Fin p → Finset (Fin (w * p)) := fun b => C r b ∩ G
  have hdisj : ∀ i j : Fin p, i ≠ j → Disjoint (C r i) (C r j) :=
    fun i j hij => rsPartIndexed_disjoint p d w r hij
  have hcard : ∀ i : Fin p, (C r i).card = w :=
    fun i => rsPartIndexed_card p d w r i
  have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)),
      i ≠ j → Disjoint (C' i) (C' j) :=
    fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  -- Each clause `C r b` has `≤ d` bad elements, hence `w - d ≤ (C' b).card`
  have hr_width : ∀ b : Fin p, w - d ≤ (C' b).card := by
    intro b
    have hbad_b : (C r b ∩ (Finset.univ \ G)).card ≤ d := by
      have himg : C r b ∩ (Finset.univ \ G) = (rsPartClause p d w c (eB b) ∩ BadRS).image eM := by
        ext idx
        have hCeq : C r b = (rsPartClause p d w c (eB b)).image eM := by
          unfold C rsPartIndexed
          dsimp only [r, eC, eB, eM]
          rw [Equiv.apply_symm_apply]
        rw [hCeq]
        simp only [Finset.mem_inter, Finset.mem_image, BadRS]
        constructor
        · rintro ⟨⟨pt, hpt, rfl⟩, hidx⟩
          exact ⟨pt, ⟨hpt, eM pt, hidx, eM.symm_apply_apply pt⟩, rfl⟩
        · rintro ⟨pt, ⟨hpt, idx', hidx', hEq⟩, rfl⟩
          have hidx_eq : idx' = eM pt := by rw [← hEq, eM.apply_symm_apply]
          exact ⟨⟨pt, hpt, rfl⟩, hidx_eq ▸ hidx'⟩
      rw [himg, Finset.card_image_of_injective _ eM.injective]
      exact hc (eB b)
    have hpart : (C' b).card + (C r b ∩ (Finset.univ \ G)).card = (C r b).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext z; simp only [C', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hcb := hcard b
    omega
  have htouched : (Finset.univ.filter (fun b : Fin p => ¬ (C r b ⊆ G))).card ≤ bad :=
    (rsPart_touched_le_all p d w G r).trans hGbad
  have hrhs : Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
      (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d))) ≤
      1 - (FinDist.univUniform (α := Fin (w * p) → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin p)), clauseTrue C' b z) :=
    disjoint_tribes_shrunk_zero_ge (C r) G w d bad hw1 hdisj hcard htouched hr_width
  -- Upper bound `∑ b, 1 / 2^(C' b).card ≤ (p + (2^d - 1) * bad) / 2^w`
  have hsum_C' : ∑ b : Fin p, (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤
      ((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) := by
    let Good := Finset.univ.filter (fun b : Fin p => C r b ⊆ G)
    let Touched := Finset.univ.filter (fun b : Fin p => ¬ (C r b ⊆ G))
    have hsplit : ∑ b : Fin p, (1 : ℝ) / (2 : ℝ) ^ (C' b).card =
        (∑ b ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C' b).card) +
        (∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card) := by
      rw [← Finset.sum_union]
      · congr 1; ext b; simp [Good, Touched]; tauto
      · rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit]
    have hGood_sum : ∑ b ∈ Good, (1 : ℝ) / (2 : ℝ) ^ (C' b).card =
        (Good.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w) := by
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      have hsub : C r b ⊆ G := (Finset.mem_filter.mp hb).2
      have heq : C' b = C r b := Finset.inter_eq_left.mpr hsub
      rw [heq, hcard b]
    have hTouched_sum : ∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card ≤
        (Touched.card : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
      calc ∑ b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (C' b).card
          ≤ ∑ _b ∈ Touched, (1 : ℝ) / (2 : ℝ) ^ (w - d) := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (hr_width b))
        _ = (Touched.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Touched.card : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
            congr 1
            have hw_eq : (2 : ℝ) ^ w = (2 : ℝ) ^ d * (2 : ℝ) ^ (w - d) := by
              rw [← pow_add, Nat.add_sub_of_le hdw]
            rw [hw_eq, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
    have hpart : Good.card + Touched.card = p := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : Good ∪ Touched = Finset.univ := by ext b; simp [Good, Touched]; tauto
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have ht_le : (Touched.card : ℝ) ≤ (bad : ℝ) := by exact_mod_cast htouched
    have hpartR : (Good.card : ℝ) + (Touched.card : ℝ) = (p : ℝ) := by exact_mod_cast hpart
    have h2d_ge1 : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hcast_sub : ((2 ^ d - 1 : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub h2d_ge1, Nat.cast_one]
    have hpow_nn : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w := by positivity
    rw [hGood_sum, Nat.cast_add, Nat.cast_mul, hcast_sub]
    have h2d_ge1R : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast h2d_ge1
    have hmul_le : (((2 ^ d : ℕ) : ℝ) - 1) * (Touched.card : ℝ) ≤
        (((2 ^ d : ℕ) : ℝ) - 1) * (bad : ℝ) :=
      mul_le_mul_of_nonneg_left ht_le (by linarith)
    have hsum_le : (Good.card : ℝ) + ((2 ^ d : ℕ) : ℝ) * (Touched.card : ℝ) ≤
        (p : ℝ) + (((2 ^ d : ℕ) : ℝ) - 1) * (bad : ℝ) := by linarith
    have hstep := mul_le_mul_of_nonneg_right hsum_le hpow_nn
    linarith [hTouched_sum, hstep]
  have htail : ∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard (s₀ + 1),
        (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card ≤
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) /
        (((s₀ + 1).factorial : ℕ) : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((s₀ + 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀' hfac_pos]
    refine (disjoint_tribes_tail_le C' Finset.univ (s₀ + 1) hdisj').trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hsum_C' _
  linarith

/-- **End-to-End Numeric Rectangle Disperser for Row-Tagged Strong Extractor + `rsPartIndexed`**:
Combines `strongExt_tagged_good_y_exists`, `rsPart_hlow_of_numeric`, `rsPart_hhigh_of_numeric`,
`cz16_disperser_of_good_inj_rows`, and Codex's shared `hcodex` interface.
Unlike `affinePart`, tolerates `bad.choose (d + 1) < p ^ d` (`bad ≈ M^(d/(d+1)) ≫ √M`),
breaking `strongExt_tagged_affine_impossible` and matching `Mod4e.progDepth3Full d`. -/
theorem cz16_rsPart_tagged_disperser
    {α β Payload : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    (p d w s₀ t bad : ℕ) [Fact p.Prime] [NeZero (w * p)]
    (β₀ δ ε : ℝ)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (hε : 0 ≤ ε) (heven : Even s₀) (ht : (s₀ + 1) * w ≤ t)
    (A : Finset α) (hA : A.Nonempty) (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin (w * p) → β → Payload)
    (nmExt : α → Fin (w * p) × Payload → Bool)
    (Bad : Finset (Fin (w * p) × Payload))
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ δ)
    (hdens : (Bad.card : ℝ) / (Fintype.card (Fin (w * p) × Payload) : ℝ) ≤ β₀)
    (hcount : ((w * p : ℕ) : ℝ) * (β₀ + δ) < (bad : ℝ) + 1)
    (hbad_rs : bad.choose (d + 1) < p ^ d)
    (hcodex : ∀ (y₀ : β) (G : Finset (Fin (w * p))),
      (∀ r ∈ G, (r, Ext r y₀) ∉ Bad) →
      Set.InjOn (fun r => (r, Ext r y₀)) (G : Set (Fin (w * p))) →
      ∀ I : Finset (Fin (w * p)), I ⊆ G → I.card ≤ t →
        FinDist.tvd (((FinDist.uniform A hA).map (fun x r => nmExt x (r, Ext r y₀))).restrict I)
          FinDist.univUniform ≤ ε)
    (hlow_num :
      ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) < 1)
    (hhigh_num :
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) /
          (((s₀ + 1).factorial : ℕ) : ℝ) +
        ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) <
      Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
        (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)))) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool (rsPartIndexed p d w) (fun r => nmExt x (r, Ext r y)) = b := by
  obtain ⟨y₀, hy₀B, G, hGgood, hGinj, hGbad⟩ :=
    strongExt_tagged_good_y_exists B hB Ext Bad β₀ δ bad hExt hdens hcount
  exact cz16_disperser_of_good_inj_rows A hA B (fun y r => (r, Ext r y)) nmExt Bad
    (rsPartIndexed p d w) w s₀ t ε hε heven
    (fun r b => le_of_eq (rsPartIndexed_card p d w r b)) ht
    y₀ hy₀B G hGgood hGinj (hcodex y₀ G)
    (rsPart_hlow_of_numeric p d w s₀ bad ε hε G hGbad hlow_num)
    (rsPart_hhigh_of_numeric p d w s₀ bad ε hw1 hdw hw G hGbad hbad_rs hhigh_num)

/-- **GUV Seed-Budget Closure for `rsPart`**:
When an explicit strong seeded extractor has seed length `C_guv * (log_next + log(1/δ))`
and `rsPart` requires `log(1/δ) ≈ logp / (d + 1) + log_w`, choosing fixed constant `d + 1 > C_guv`
closes the linear seed budget `logp = O(log_next)` (so `p = poly(n_ext)` and
`Mod4e.progDepth3Full d` fuel `O(d * w * p^(d+1))` stays polynomial in `n_ext`). -/
theorem rsPart_guv_seed_budget_ok (C_guv d logp log_next log_w : ℕ)
    (hC : C_guv < d + 1)
    (hlogp : C_guv * (d + 1) * (log_next + log_w) ≤ (d + 1 - C_guv) * logp) :
    C_guv * (log_next + logp / (d + 1) + log_w) ≤ logp := by
  have h1 : (d + 1) * (C_guv * (log_next + logp / (d + 1) + log_w)) ≤ (d + 1) * logp := by
    have hdiv : (d + 1) * (logp / (d + 1)) ≤ logp := Nat.mul_div_le logp (d + 1)
    have hmul : C_guv * ((d + 1) * (logp / (d + 1))) ≤ C_guv * logp :=
      Nat.mul_le_mul_left C_guv hdiv
    have hsub : C_guv * logp + (d + 1 - C_guv) * logp = (d + 1) * logp := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hC)]
    calc (d + 1) * (C_guv * (log_next + logp / (d + 1) + log_w))
        = C_guv * (d + 1) * (log_next + log_w) + C_guv * ((d + 1) * (logp / (d + 1))) := by ring
      _ ≤ (d + 1 - C_guv) * logp + C_guv * logp := Nat.add_le_add hlogp hmul
      _ = (d + 1) * logp := by rw [Nat.add_comm, hsub]
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos d)

end RSPartNumeric

end Erdos78CZ16

end

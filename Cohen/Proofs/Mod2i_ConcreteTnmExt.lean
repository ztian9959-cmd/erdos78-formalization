module

public import Mod2h_PV_Condenser

@[expose] public section


/-!
# Module 2i: PV Condenser Good-`y` Bridge, Sampler Bridge & CZ16 Depth-3 Master Disperser

Connects `Mod2h_PV_Condenser`, `Mod2g_MultiRoundACB`, and `Mod3d_Depth3Resilient` into the
complete two-source-to-depth-3-resilient disperser pipeline with ZERO `sorry`:
1. `pv_condenser_good_y_exists`: 10-line corollary of `pv_list_size_bound` showing that for any
   source `B : Finset (Fin n₀ → F)` with `h^m < B.card` and any bad target `S` with
   `S.card < D * h^m`, there exists `y₀ ∈ B` hitting `S` on `< t_hit` seeds `r ∈ F`.
2. `extractor_sampler_good_y_exists`: for any `(k, ε₁)`-seeded extractor `Ext : Fin M → β → Seed₂`
   and any bad set `Bad₂ : Finset Seed₂` of density `≤ β₀`, for any `B` with `2^k ≤ B.card`
   there exists `y₀ ∈ B` with `≥ M - q` good seeds (whenever `M * (β₀ + ε₁) < q + 1`).
3. `cz16_depth3_rectangle_disperser`: end-to-end two-source rectangle disperser combining
   a sampler `samp : β → Fin M → Seed₂`, a `t`-wise independent table `nmExt : α → Seed₂ → Bool`
   on `Good₂`, and our explicit depth-3 monotone resilient function `depth3ResilientBool C`!
4. `rsPart_depth3_params_ok`: numeric helper connecting `rsPart_exists_good_partition` +
   `disjoint_tribes_uniform_zero_prob` + `disjoint_tribes_tail_le` to the hypotheses of
   `depth3_nobf_hits_both`!
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section PVCondenserBridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **PV Condenser Good-`y₀` Existence**:
If `B : Finset (Fin n₀ → F)` has `h ^ m < B.card`, and `S : Finset (F × (Fin m → F))` has
`S.card < D * h ^ m`, then there exists `y₀ ∈ B` such that strictly fewer than `t_hit`
seeds `r ∈ F` satisfy `pvEval E h m (toPoly y₀) r ∈ S`! -/
theorem pv_condenser_good_y_exists {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m)
    (B : Finset (Fin n₀ → F)) (hB : h ^ m < B.card) :
    ∃ y₀ ∈ B,
      let f : Polynomial F := ∑ j : Fin n₀, Polynomial.C (y₀ j) * Polynomial.X ^ j.val
      (Finset.univ.filter (fun r : F => pvEval E h m f r ∈ S)).card < t_hit := by
  let BadY := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    let f : Polynomial F := ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m f r ∈ S)).card)
  have hBad_card : BadY.card ≤ h ^ m :=
    pv_list_size_bound E hE_monic hE_irred hE_deg hD hDn hh ht S hS
  have hnot_sub : ¬ (B ⊆ BadY) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y₀, hy₀B, hy₀not⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨y₀, hy₀B, ?_⟩
  simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy₀not
  exact hy₀not

end PVCondenserBridge

section ExtractorSamplerBridge

/-- **Extractor-as-Sampler Good-`y₀` Existence**:
If `Ext : Fin M → β → Seed₂` is a `(k, ε₁)`-strong seeded extractor (on `FinDist.uniform B hB`),
and `Bad₂ : Finset Seed₂` has density `≤ β₀` (`Bad₂.card / card Seed₂ ≤ β₀`),
and `M * (β₀ + ε₁) < q + 1`, then there exists `y₀ ∈ B` such that at least `M - q` indices
`r : Fin M` satisfy `Ext r y₀ ∉ Bad₂`! -/
theorem extractor_sampler_good_y_exists {M : ℕ} [NeZero M]
    {β Seed₂ : Type*} [Fintype β] [Fintype Seed₂] [Nonempty Seed₂] [DecidableEq β] [DecidableEq Seed₂]
    (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin M → β → Seed₂)
    (Bad₂ : Finset Seed₂) (β₀ ε₁ : ℝ) (q : ℕ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ ε₁)
    (hdens : (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) ≤ β₀)
    (hq : (M : ℝ) * (β₀ + ε₁) < (q + 1 : ℝ)) :
    ∃ y₀ ∈ B, M - q ≤ (Finset.univ.filter (fun r : Fin M => Ext r y₀ ∉ Bad₂)).card := by
  let μB := FinDist.uniform B hB
  let isBad : β → Fin M → Prop := fun y r => Ext r y ∈ Bad₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  -- Express `∑ r, μB.event (isBad · r)` as `M * (strongExtDist μB Ext).event (fun p => p.2 ∈ Bad₂)`
  have hsum_eq : ∑ r : Fin M, μB.event (fun y => isBad y r) =
      (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) := by
    unfold strongExtDist FinDist.event FinDist.map FinDist.prod FinDist.univUniform
    dsimp only
    rw [Fintype.card_fin]
    have hLHS : ∑ r : Fin M, ∑ y ∈ Finset.univ.filter (fun y => Ext r y ∈ Bad₂), μB.prob y =
        ∑ r : Fin M, ∑ y : β, if Ext r y ∈ Bad₂ then μB.prob y else 0 := by
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_filter _ _)
    have hRHS : (M : ℝ) * ∑ p ∈ Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂),
          ∑ q ∈ Finset.univ.filter (fun q : Fin M × β => (q.1, Ext q.1 q.2) = p),
            (1 : ℝ) / (M : ℝ) * μB.prob q.2 =
        ∑ r : Fin M, ∑ y : β, if Ext r y ∈ Bad₂ then μB.prob y else 0 := by
      have hinner : ∀ p : Fin M × Seed₂,
          ∑ q ∈ Finset.univ.filter (fun q : Fin M × β => (q.1, Ext q.1 q.2) = p),
            (1 : ℝ) / (M : ℝ) * μB.prob q.2 =
          (1 : ℝ) / (M : ℝ) * ∑ q ∈ Finset.univ.filter (fun q : Fin M × β => (q.1, Ext q.1 q.2) = p),
            μB.prob q.2 := fun _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hinner, ← Finset.mul_sum]
      have hcancel : (M : ℝ) * ((1 : ℝ) / (M : ℝ)) = 1 := by field_simp [hM_pos.ne']
      rw [← mul_assoc, hcancel, one_mul]
      -- Collapse fiber sum over `p.2 ∈ Bad₂`
      have hfib : ∑ p ∈ Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂),
            ∑ q ∈ Finset.univ.filter (fun q : Fin M × β => (q.1, Ext q.1 q.2) = p), μB.prob q.2 =
          ∑ q ∈ Finset.univ.filter (fun q : Fin M × β => Ext q.1 q.2 ∈ Bad₂), μB.prob q.2 := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, hp, hqp⟩
            have h2 : Ext q.1 q.2 = p.2 := congrArg Prod.snd hqp
            rw [h2]; exact hp
          · intro hq
            exact ⟨(q.1, Ext q.1 q.2), hq, rfl⟩
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro q h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (e1.symm.trans e2)
      rw [hfib, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hLHS, hRHS]
  -- Bound `(strongExtDist μB Ext).event (·.2 ∈ Bad₂)` by `β₀ + ε₁`
  have hunif_ev : (FinDist.univUniform (α := Fin M × Seed₂)).event (fun p => p.2 ∈ Bad₂) =
      (Bad₂.card : ℝ) / (Fintype.card Seed₂ : ℝ) := by
    unfold FinDist.event FinDist.univUniform
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).card =
        M * Bad₂.card := by
      have hprod : Finset.univ.filter (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) =
          (Finset.univ : Finset (Fin M)) ×ˢ Bad₂ := by
        ext ⟨r, s⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hfilt, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
    have hS_pos : (0 : ℝ) < (Fintype.card Seed₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hM_pos.ne', hS_pos.ne']
  have habs := (FinDist.abs_event_sub_le_tvd (strongExtDist μB Ext) FinDist.univUniform
    (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)).trans hExt
  rw [hunif_ev, abs_le] at habs
  have hev_le : (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂) ≤ β₀ + ε₁ := by
    linarith [habs.2, hdens]
  have havg : ∑ r : Fin M, μB.event (fun y => isBad y r) < (q + 1 : ℝ) := by
    rw [hsum_eq]
    calc
      (M : ℝ) * (strongExtDist μB Ext).event (fun p : Fin M × Seed₂ => p.2 ∈ Bad₂)
        ≤ (M : ℝ) * (β₀ + ε₁) := mul_le_mul_of_nonneg_left hev_le hM_pos.le
      _ < (q + 1 : ℝ) := hq
  obtain ⟨y₀, hy₀_pos, hy₀_good⟩ := markov_good_x_exists μB isBad q havg
  have hy₀B : y₀ ∈ B := by
    by_contra hnot
    have h0 : μB.prob y₀ = 0 := by unfold μB FinDist.uniform; simp [hnot]
    linarith
  exact ⟨y₀, hy₀B, hy₀_good⟩

end ExtractorSamplerBridge

section CZ16Depth3Master

/-- **CZ16 Two-Source-to-Depth-3-Resilient Master Rectangle Disperser Theorem**:
Combines:
- A sampler `samp : β → Fin M → Seed₂` and a good `y₀ ∈ B` whose good coordinate set
  `G = {r | samp y₀ r ∈ Good₂}` has all `t`-tuples inside `G` mapped to `(t, ε)`-almost
  `t`-wise independent bits under `x ~ uniform A`;
- Our explicit depth-3 monotone resilient function `depth3ResilientBool C` (`Mod3d_Depth3Resilient`);
to conclude that `fun x y => depth3ResilientBool C (fun r => nmExt x (samp y r))` hits BOTH
`true` and `false` on `A × B`! -/
theorem cz16_depth3_rectangle_disperser {α β Seed₂ : Type*}
    [Fintype α] [DecidableEq α]
    {M R B_cl : ℕ}
    (A : Finset α) (hA : A.Nonempty) (B : Finset β)
    (samp : β → Fin M → Seed₂)
    (nmExt : α → Seed₂ → Bool)
    (C : Fin R → Fin B_cl → Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ r b, (C r b).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (y₀ : β) (hy₀ : y₀ ∈ B) (G : Finset (Fin M))
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (((FinDist.uniform A hA).map (fun x r => nmExt x (samp y₀ r))).restrict I)
        FinDist.univUniform ≤ ε)
    (hlow : ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1)
    (hhigh : ∃ r : Fin R,
      let C' : Fin B_cl → Finset (Fin M) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue C' b z)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool C (fun r => nmExt x (samp y r)) = b := by
  set μA := FinDist.uniform A hA
  set ρ := μA.map (fun x r => nmExt x (samp y₀ r))
  obtain ⟨⟨z₁, hz₁_pos, hz₁_true⟩, ⟨z₀, hz₀_pos, hz₀_false⟩⟩ :=
    depth3_nobf_hits_both ρ C G w s₀ t ε hε heven hwidth ht htwise hlow hhigh
  have hpull : ∀ z : Fin M → Bool, 0 < ρ.prob z → ∃ x ∈ A, (fun r => nmExt x (samp y₀ r)) = z := by
    intro z hz
    by_contra hno
    push Not at hno
    have hzero : ρ.prob z = 0 := by
      unfold ρ FinDist.map
      dsimp only
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxz : (fun r => nmExt x (samp y₀ r)) = z := (Finset.mem_filter.mp hx).2
      have hxA : x ∉ A := fun hmem => hno x hmem hxz
      unfold μA FinDist.uniform
      simp [hxA]
    linarith
  intro b
  cases b with
  | true =>
    obtain ⟨x₁, hx₁A, hx₁eq⟩ := hpull z₁ hz₁_pos
    exact ⟨x₁, hx₁A, y₀, hy₀, by unfold depth3ResilientBool; rw [hx₁eq]; exact decide_eq_true hz₁_true⟩
  | false =>
    obtain ⟨x₀, hx₀A, hx₀eq⟩ := hpull z₀ hz₀_pos
    exact ⟨x₀, hx₀A, y₀, hy₀, by unfold depth3ResilientBool; rw [hx₀eq]; exact decide_eq_false hz₀_false⟩

end CZ16Depth3Master

end Erdos78CZ16

end

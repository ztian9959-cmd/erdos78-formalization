module

public import Mod2b_ChainRule_Hash

@[expose] public section


/-!
# Module 2d: Conditional Strong Extraction & Alternating Extraction Engine

Core engine for Advice Correlation Breakers (ACB) and `t`-non-malleable extractors (CGL16 / CZ16):
1. `tvd_le_one`: every two finite distributions have `tvd μ ν ≤ 1`.
2. `cond_strongExt_tvd`: **Leakage-Resilient Strong Extraction Lemma** — if `X ~ μ` has min-entropy
   `≥ k`, `g : α → γ` is arbitrary side-information/leakage, `S ~ univUniform` is independent of `X`,
   and `Ext` is a strong seeded `(k', ε)`-extractor with `2^(-k) / δ ≤ 2^(-k')`, then
   `tvd (g X, S, Ext S X) (g X, S, U_β) ≤ |γ| * δ + ε`.
3. `alternating_ext_step`: **Single-Step Alternating Extraction Lemma** — given an independent source
   `Q` (with leakage `gQ : α → γQ`), a correlated history `V` with an `η`-close-to-uniform seed `R`,
   extracting `S' = Ext R Q` produces `(V, gQ Q, R, S')` within `η + |γQ| * δ + ε` of
   `(V, gQ Q, R, U_β)`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section CondStrongExtraction

variable {Seed α β γ : Type*} [Fintype Seed] [Fintype α] [Fintype β] [Fintype γ]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β] [DecidableEq γ]

/-- Basic bound: `tvd μ ν ≤ 1` for any two finite distributions. -/
lemma tvd_le_one {τ : Type*} [Fintype τ] (μ ν : FinDist τ) :
    FinDist.tvd μ ν ≤ 1 := by
  unfold FinDist.tvd
  have hpt : ∀ x : τ, |μ.prob x - ν.prob x| ≤ μ.prob x + ν.prob x := by
    intro x
    have h1 := μ.nonneg x
    have h2 := ν.nonneg x
    rw [abs_le]
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) * ∑ x : τ, |μ.prob x - ν.prob x|
      ≤ (1 / 2 : ℝ) * ∑ x : τ, (μ.prob x + ν.prob x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt x)) (by norm_num)
    _ = (1 / 2 : ℝ) * (∑ x : τ, μ.prob x + ∑ x : τ, ν.prob x) := by
        rw [Finset.sum_add_distrib]
    _ = 1 := by rw [μ.sum_eq_one, ν.sum_eq_one]; norm_num

/-- Joint distribution `(g X, S, Ext S X)` where `S ~ univUniform` is independent of `X ~ μ`. -/
noncomputable def leakedExtDist (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β) :
    FinDist (γ × Seed × β) :=
  ((FinDist.univUniform (α := Seed)).prod μ).map (fun p => (g p.2, p.1, Ext p.1 p.2))

/-- Ideal joint distribution `(g X, S, U_β)` where `S, U_β` are uniform and independent of `g X`. -/
noncomputable def leakedIdealDist (μ : FinDist α) (g : α → γ) :
    FinDist (γ × Seed × β) :=
  (μ.map g).prod (FinDist.univUniform (α := Seed × β))

omit [Nonempty β] in
lemma leakedExtDist_prob (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β)
    (w : γ) (s : Seed) (y : β) :
    (leakedExtDist μ g Ext).prob (w, s, y) =
      if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (strongExtDist (condDist μ g w hw) Ext).prob (s, y)
      else 0 := by
  have hlhs : (leakedExtDist μ g Ext).prob (w, s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with g x = w ∧ Ext s x = y, μ.prob x := by
    unfold leakedExtDist FinDist.map FinDist.prod FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h1 : g x = w <;> by_cases h2 : Ext s x = y <;> simp [h1, h2]
    · intro s' _ hs'
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hs']
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  rw [hlhs]
  split_ifs with hw
  · rw [strongExtDist_prob]
    unfold condDist
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter]
    have hmul : marginalProb μ g w * (((1 : ℝ) / Fintype.card Seed) *
        ∑ x : α, if Ext s x = y then if g x = w then μ.prob x / marginalProb μ g w else 0 else 0) =
        ((1 : ℝ) / Fintype.card Seed) *
        ∑ x : α, marginalProb μ g w *
          (if Ext s x = y then if g x = w then μ.prob x / marginalProb μ g w else 0 else 0) := by
      rw [← mul_assoc, mul_comm (marginalProb μ g w), mul_assoc, Finset.mul_sum]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h1 : g x = w <;> by_cases h2 : Ext s x = y <;> simp [h1, h2]
    exact (mul_div_cancel₀ (μ.prob x) hw.ne').symm
  · have hzero : marginalProb μ g w = 0 :=
      le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
    have hall : ∀ x ∈ Finset.univ.filter (fun x : α => g x = w), μ.prob x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).mp hzero
    have hsum0 : ∑ x : α with g x = w ∧ Ext s x = y, μ.prob x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      exact hall x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
    rw [hsum0, mul_zero]

omit [DecidableEq Seed] [DecidableEq β] in
lemma leakedIdealDist_prob (μ : FinDist α) (g : α → γ) (w : γ) (s : Seed) (y : β) :
    (leakedIdealDist μ g).prob (w, s, y) =
      marginalProb μ g w * (FinDist.univUniform (α := Seed × β)).prob (s, y) := by
  unfold leakedIdealDist FinDist.prod FinDist.map marginalProb
  rfl

/-- **Leakage-Resilient Strong Seeded Extraction Lemma**:
If `X ~ μ` has min-entropy `≥ k`, `g : α → γ` is arbitrary side information, `Ext` is a strong
seeded `(k', ε)`-extractor (`0 ≤ ε`), and `2^(-k) / δ ≤ 2^(-k')` (for `δ > 0`), then
`tvd (g X, S, Ext S X) (g X, S, U_β) ≤ |γ| * δ + ε`. -/
theorem cond_strongExt_tvd (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β)
    (k k' δ ε : ℝ)
    (hk : μ.HasMinEntropy k)
    (hδ : 0 < δ)
    (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-k) / δ ≤ (2 : ℝ) ^ (-k'))
    (hExt : IsStrongSeededExt Ext k' ε) :
    FinDist.tvd (leakedExtDist μ g Ext) (leakedIdealDist μ g) ≤
      (Fintype.card γ : ℝ) * δ + ε := by
  have hfiber : FinDist.tvd (leakedExtDist μ g Ext) (leakedIdealDist μ g) =
      ∑ w : γ,
        if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0 := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs with hw
    · rw [← mul_assoc, mul_comm (marginalProb μ g w), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rcases p with ⟨s, y⟩
      rw [leakedExtDist_prob, dif_pos hw, leakedIdealDist_prob, ← mul_sub, abs_mul,
        abs_of_nonneg hw.le]
    · have hzero : marginalProb μ g w = 0 :=
        le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      have hrow0 : ∑ p : Seed × β,
          |(leakedExtDist μ g Ext).prob (w, p) - (leakedIdealDist μ g).prob (w, p)| = 0 := by
        refine Finset.sum_eq_zero (fun ⟨s, y⟩ _ => ?_)
        rw [leakedExtDist_prob, dif_neg hw, leakedIdealDist_prob, hzero, zero_mul, sub_self, abs_zero]
      rw [hrow0, mul_zero]
  rw [hfiber]
  obtain ⟨hbad_mass, hgood_ent⟩ := minEntropy_chain_rule μ g k δ hk hδ
  have hpt : ∀ w : γ,
      (if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0) ≤
      (if marginalProb μ g w < δ then marginalProb μ g w else 0) +
      marginalProb μ g w * ε := by
    intro w
    split_ifs with hw hlt
    · have h1 := tvd_le_one (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
      have h2 : 0 ≤ marginalProb μ g w * ε := mul_nonneg hw.le hε
      nlinarith
    · have hge : δ ≤ marginalProb μ g w := not_lt.mp hlt
      have hent : (condDist μ g w hw).HasMinEntropy k' := by
        intro x
        exact (hgood_ent w hge x).trans hdrop
      have hext_b := hExt (condDist μ g w hw) hent
      have hmul := mul_le_mul_of_nonneg_left hext_b hw.le
      linarith
    · have h0 : marginalProb μ g w = 0 := le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      simp [h0]
    · have h0 : marginalProb μ g w = 0 := le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      simp [h0]
  calc
    ∑ w : γ, (if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0)
      ≤ ∑ w : γ, ((if marginalProb μ g w < δ then marginalProb μ g w else 0) +
            marginalProb μ g w * ε) :=
          Finset.sum_le_sum (fun w _ => hpt w)
    _ = (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w) +
          (∑ w : γ, marginalProb μ g w) * ε := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
    _ = (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w) + ε := by
          rw [sum_marginalProb, one_mul]
    _ ≤ (Fintype.card γ : ℝ) * δ + ε := by linarith [hbad_mass]

end CondStrongExtraction

section AlternatingExtraction

variable {VType Seed α β γ : Type*}
variable [Fintype VType] [Fintype Seed] [Fintype α] [Fintype β] [Fintype γ]
variable [Nonempty Seed] [Nonempty β]
variable [DecidableEq VType] [DecidableEq Seed] [DecidableEq β] [DecidableEq γ]

/-- **Single-Step Alternating Extraction Lemma**:
Suppose `(V, R) ~ μVR` is independent of `Q ~ μQ`, where:
- `tvd μVR ((μVR.map Prod.fst).prod univUniform) ≤ η` (i.e. `R` is `η`-close to uniform given `V`);
- `μQ` has min-entropy `≥ k`, with side-information `gQ : α → γ`;
- `Ext : Seed → α → β` is a strong seeded `(k', ε)`-extractor with `2^(-k) / δ ≤ 2^(-k')`.

Then extracting `S' = Ext R Q` produces `(V, gQ Q, R, S')` within TVD `η + |γ| * δ + ε` of
`(V, gQ Q, R, U_β)` (where `U_β` is fresh uniform independent of `(V, gQ Q, R)`). -/
theorem alternating_ext_step
    (μVR : FinDist (VType × Seed)) (μQ : FinDist α) (gQ : α → γ)
    (Ext : Seed → α → β) (k k' δ ε η : ℝ)
    (hk : μQ.HasMinEntropy k)
    (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-k) / δ ≤ (2 : ℝ) ^ (-k'))
    (hExt : IsStrongSeededExt Ext k' ε)
    (hR : FinDist.tvd μVR ((μVR.map Prod.fst).prod FinDist.univUniform) ≤ η) :
    let realDist := (μVR.prod μQ).map (fun p => (p.1.1, gQ p.2, p.1.2, Ext p.1.2 p.2))
    let idealDist := ((μVR.map Prod.fst).prod (leakedIdealDist μQ gQ))
    FinDist.tvd realDist idealDist ≤ η + (Fintype.card γ : ℝ) * δ + ε := by
  intro realDist idealDist
  -- Intermediate hybrid: replace `μVR` by `(μV × U_Seed)` inside the product with `μQ`
  let μV := μVR.map Prod.fst
  let midDist := (μV.prod (leakedExtDist μQ gQ Ext))
  -- Step 1: realDist vs midDist (via Data Processing Inequality + tvd_prod_le)
  have hstep1 : FinDist.tvd realDist midDist ≤ η := by
    have hmid_eq : midDist =
        ((μV.prod (FinDist.univUniform (α := Seed))).prod μQ).map
          (fun p => (p.1.1, gQ p.2, p.1.2, Ext p.1.2 p.2)) := by
      have hprob : midDist.prob =
          (((μV.prod (FinDist.univUniform (α := Seed))).prod μQ).map
            (fun p => (p.1.1, gQ p.2, p.1.2, Ext p.1.2 p.2))).prob := by
        funext ⟨v, w, s, y⟩
        have hL : midDist.prob (v, w, s, y) =
            ∑ s' : Seed, ∑ q : α,
              if gQ q = w ∧ s' = s ∧ Ext s' q = y then
                μV.prob v * (FinDist.univUniform (α := Seed)).prob s' * μQ.prob q
              else 0 := by
          unfold midDist leakedExtDist FinDist.prod FinDist.map
          dsimp only
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          by_cases h1 : gQ q = w ∧ s' = s ∧ Ext s' q = y
          · obtain ⟨hw, hs, hy⟩ := h1; simp [hw, hs, hy, mul_assoc]
          · simp [h1]
        have hR : (((μV.prod (FinDist.univUniform (α := Seed))).prod μQ).map
              (fun p => (p.1.1, gQ p.2, p.1.2, Ext p.1.2 p.2))).prob (v, w, s, y) =
            ∑ s' : Seed, ∑ q : α,
              if gQ q = w ∧ s' = s ∧ Ext s' q = y then
                μV.prob v * (FinDist.univUniform (α := Seed)).prob s' * μQ.prob q
              else 0 := by
          unfold FinDist.map FinDist.prod
          dsimp only
          rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single v]
          · refine Finset.sum_congr rfl (fun s' _ => Finset.sum_congr rfl (fun q _ => ?_))
            by_cases h1 : gQ q = w ∧ s' = s ∧ Ext s' q = y
            · obtain ⟨hw, hs, hy⟩ := h1; simp [hw, hs, hy]
            · have h2 : ¬ (v = v ∧ gQ q = w ∧ s' = s ∧ Ext s' q = y) := fun ⟨_, a, b, c⟩ => h1 ⟨a, b, c⟩
              simp [h1, h2]
          · intro v' _ hv'
            refine Finset.sum_eq_zero (fun s' _ => Finset.sum_eq_zero (fun q _ => ?_))
            simp [hv']
          · intro hmem; exact absurd (Finset.mem_univ v) hmem
        rw [hL, hR]
      have hfin : ∀ {a b : FinDist (VType × γ × Seed × β)}, a.prob = b.prob → a = b := by
        intro a b hab; cases a; cases b; congr
      exact hfin hprob
    rw [hmid_eq]
    calc
      FinDist.tvd realDist
          (((μV.prod (FinDist.univUniform (α := Seed))).prod μQ).map
            (fun p => (p.1.1, gQ p.2, p.1.2, Ext p.1.2 p.2)))
        ≤ FinDist.tvd (μVR.prod μQ) ((μV.prod (FinDist.univUniform (α := Seed))).prod μQ) :=
          FinDist.tvd_map_le _ _ _
      _ ≤ FinDist.tvd μVR (μV.prod FinDist.univUniform) + FinDist.tvd μQ μQ :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ η + 0 := by
          have h0 : FinDist.tvd μQ μQ = 0 := by unfold FinDist.tvd; simp
          linarith [hR, h0]
      _ = η := add_zero η
  -- Step 2: midDist vs idealDist (via tvd_prod_le + cond_strongExt_tvd)
  have hstep2 : FinDist.tvd midDist idealDist ≤ (Fintype.card γ : ℝ) * δ + ε := by
    calc
      FinDist.tvd midDist idealDist
        ≤ FinDist.tvd μV μV + FinDist.tvd (leakedExtDist μQ gQ Ext) (leakedIdealDist μQ gQ) :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ 0 + ((Fintype.card γ : ℝ) * δ + ε) := by
          have h0 : FinDist.tvd μV μV = 0 := by unfold FinDist.tvd; simp
          linarith [cond_strongExt_tvd μQ gQ Ext k k' δ ε hk hδ hε hdrop hExt, h0]
      _ = (Fintype.card γ : ℝ) * δ + ε := zero_add _
  calc
    FinDist.tvd realDist idealDist
      ≤ FinDist.tvd realDist midDist + FinDist.tvd midDist idealDist :=
        FinDist.tvd_triangle _ _ _
    _ ≤ η + ((Fintype.card γ : ℝ) * δ + ε) := add_le_add hstep1 hstep2
    _ = η + (Fintype.card γ : ℝ) * δ + ε := by ring

end AlternatingExtraction

end Erdos78CZ16

end

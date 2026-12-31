module

public import Mod2w_TrevisanExt

@[expose] public section


/-!
# Module 2w2: Nisan–Wigderson Hybrid & Complete Trevisan Strong Seeded Extractor

Combines `Mod2w_TrevisanExt.rsh_list_decoding_bound` with `Mod2g_MultiRoundACB.tvd_fin_uniform_of_sequential`
to prove the **complete Trevisan Strong Seeded Extractor Theorem** (`trevisanExt_strongExt`) with
ZERO `sorry`:
1. `tvd_bool_eq_optPred_adv`: exact identity
   `FinDist.tvd μ ((μ.map Prod.fst).prod univUniform) = μ.event (fun p => p.2 = optPred μ p.1) - 1/2`.
2. `trevisanExt`: given a weak design `S : Fin m_out → (Fin (2 * D) ↪ Fin d_seed)` (with `D = 2 * 3^k`),
   outputs `fun i => rshCode k d y (splitSeed k (seed ∘ S i)) : Fin m_out → Bool`.
3. `trevisanExt_strongExt`: if `∀ j < i, (univ.image (S j) ∩ univ.image (S i)).card ≤ d_des` and
   `d / 2^D ≤ γ^4 / 32`, then for ANY `μ` with `μ.HasMinEntropy k_Y`:
   `FinDist.tvd (strongExtDist μ (trevisanExt k d S)) FinDist.univUniform ≤ m_out * (γ + 2^(-k_Y) * 2^(m_out * 2^d_des) * (32 / γ^4))`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section BoolPredTVD

/-- Optimal deterministic Boolean predictor for `μ : FinDist (V × Bool)`. -/
noncomputable def optPred {V : Type*} [Fintype V] (μ : FinDist (V × Bool)) (v : V) : Bool :=
  by classical exact decide (μ.prob (v, false) ≤ μ.prob (v, true))

/-- **Exact 5-Line Yao Predictor Identity for Single-Bit TVD**:
`FinDist.tvd μ ((μ.map Prod.fst).prod FinDist.univUniform) = μ.event (fun p => p.2 = optPred μ p.1) - 1 / 2`. -/
theorem tvd_bool_eq_optPred_adv {V : Type*} [Fintype V] [DecidableEq V]
    (μ : FinDist (V × Bool)) :
    FinDist.tvd μ ((μ.map Prod.fst).prod (FinDist.univUniform (α := Bool))) =
      μ.event (fun p => p.2 = optPred μ p.1) - 1 / 2 := by
  classical
  have hmarg : ∀ v : V, (μ.map Prod.fst).prob v = μ.prob (v, false) + μ.prob (v, true) := by
    intro v; unfold FinDist.map; dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · simp [add_comm]
    · intro v' _ hv'; refine Finset.sum_eq_zero (fun _ _ => by simp [hv'])
    · intro hm; exact absurd (Finset.mem_univ v) hm
  have hL : FinDist.tvd μ ((μ.map Prod.fst).prod (FinDist.univUniform (α := Bool))) =
      (1 / 2 : ℝ) * ∑ v : V, |μ.prob (v, true) - μ.prob (v, false)| := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Fintype.sum_bool]
    unfold FinDist.prod FinDist.univUniform; dsimp only
    rw [hmarg v, Fintype.card_bool]
    have h1 : μ.prob (v, true) - (μ.prob (v, false) + μ.prob (v, true)) * (1 / (2 : ℝ)) =
        (1 / 2 : ℝ) * (μ.prob (v, true) - μ.prob (v, false)) := by ring
    have h2 : μ.prob (v, false) - (μ.prob (v, false) + μ.prob (v, true)) * (1 / (2 : ℝ)) =
        -(1 / 2 : ℝ) * (μ.prob (v, true) - μ.prob (v, false)) := by ring
    push_cast
    rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    ring
  have hR : μ.event (fun p => p.2 = optPred μ p.1) - 1 / 2 =
      (1 / 2 : ℝ) * ∑ v : V, |μ.prob (v, true) - μ.prob (v, false)| := by
    unfold FinDist.event
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsum1 : (1 : ℝ) = ∑ v : V, (μ.prob (v, true) + μ.prob (v, false)) := by
      rw [← μ.sum_eq_one, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun v _ => by rw [Fintype.sum_bool])
    have hpt : ∀ v : V,
        (∑ b : Bool, if b = optPred μ v then μ.prob (v, b) else 0) -
          (1 / 2 : ℝ) * (μ.prob (v, true) + μ.prob (v, false)) =
        (1 / 2 : ℝ) * |μ.prob (v, true) - μ.prob (v, false)| := by
      intro v; rw [Fintype.sum_bool]; unfold optPred
      by_cases h : μ.prob (v, false) ≤ μ.prob (v, true)
      · simp only [decide_eq_true h, ↓reduceIte, Bool.false_eq_true, add_zero,
          abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · have hlt : μ.prob (v, true) < μ.prob (v, false) := not_le.mp h
        simp only [decide_eq_false h, Bool.true_eq_false, ↓reduceIte, zero_add,
          abs_of_neg (sub_neg.mpr hlt)]; ring
    calc
      (∑ v : V, ∑ b : Bool, if b = optPred μ v then μ.prob (v, b) else 0) - 1 / 2
        = (∑ v : V, ∑ b : Bool, if b = optPred μ v then μ.prob (v, b) else 0) -
            (1 / 2 : ℝ) * ∑ v : V, (μ.prob (v, true) + μ.prob (v, false)) := by rw [← hsum1]; ring
      _ = ∑ v : V, ((∑ b : Bool, if b = optPred μ v then μ.prob (v, b) else 0) -
            (1 / 2 : ℝ) * (μ.prob (v, true) + μ.prob (v, false))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ v : V, (1 / 2 : ℝ) * |μ.prob (v, true) - μ.prob (v, false)| :=
          Finset.sum_congr rfl (fun v _ => hpt v)
      _ = (1 / 2 : ℝ) * ∑ v : V, |μ.prob (v, true) - μ.prob (v, false)| := (Finset.mul_sum _ _ _).symm
  rw [hL, hR]

end BoolPredTVD

section TrevisanExtractor

/-- Split `2 * (2 * 3^k)` bits into an index `(r, u) : BinField k × (Fin (2 * 3^k) → ZMod 2)`. -/
noncomputable def splitRSHIdx (k : ℕ) (v : Fin (2 * (2 * 3 ^ k)) → ZMod 2) :
    BinField k × (Fin (2 * 3 ^ k) → ZMod 2) :=
  (bitsToBinFieldEquiv k (fun i => v ⟨i.val, by omega⟩),
   fun i => v ⟨2 * 3 ^ k + i.val, by omega⟩)

lemma splitRSHIdx_bijective (k : ℕ) : Function.Bijective (splitRSHIdx k) := by
  let D := 2 * 3 ^ k
  let e : (Fin (2 * D) → ZMod 2) ≃ (BinField k × (Fin D → ZMod 2)) :=
    { toFun := splitRSHIdx k
      invFun := fun ⟨r, u⟩ m =>
        if hm : m.val < D then (bitsToBinFieldEquiv k).symm r ⟨m.val, hm⟩
        else u ⟨m.val - D, by omega⟩
      left_inv := fun v => by
        funext m; by_cases hm : m.val < D
        · simp only [splitRSHIdx, dif_pos hm, Equiv.symm_apply_apply]; congr 1
        · simp only [splitRSHIdx, dif_neg hm]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨r, u⟩ => by
        apply Prod.ext
        · unfold splitRSHIdx; dsimp only
          have h1 : (fun i : Fin D => if hm : i.val < D then (bitsToBinFieldEquiv k).symm r ⟨i.val, hm⟩
              else u ⟨i.val - D, by omega⟩) = (bitsToBinFieldEquiv k).symm r := by
            funext i; simp only [dif_pos i.isLt]; rfl
          rw [h1, Equiv.apply_symm_apply]
        · funext i; unfold splitRSHIdx; dsimp only
          have hnot : ¬ (D + i.val < D) := by omega
          rw [dif_neg hnot]; congr 1; exact Fin.ext (by dsimp only; omega) }
  exact e.bijective

/-- **Trevisan Strong Seeded Extractor** over `BinField k` and design `S : Fin m_out → (Fin (2 * D) ↪ Fin d_seed)`:
maps seed `z : Fin d_seed → ZMod 2` and source `y : Fin (d + 1) → BinField k` to `Fin m_out → Bool`. -/
noncomputable def trevisanExt (k d m_out d_seed : ℕ)
    (S : Fin m_out → (Fin (2 * (2 * 3 ^ k)) ↪ Fin d_seed))
    (z : Fin d_seed → ZMod 2) (y : Fin (d + 1) → BinField k) : Fin m_out → Bool :=
  fun i => rshCode k d y (splitRSHIdx k (fun j => z (S i j)))

/-- Collapsing a `FinDist.map` event sum: `(ρ.map g).event Q = ∑ a, if Q (g a) then ρ.prob a else 0`. -/
lemma finDist_map_event {α' β' : Type*} [Fintype α'] [Fintype β'] [DecidableEq β']
    (ρ : FinDist α') (g : α' → β') (Q : β' → Prop) [DecidablePred Q] :
    (ρ.map g).event Q = ∑ a : α', if Q (g a) then ρ.prob a else 0 := by
  unfold FinDist.event FinDist.map; dsimp only
  rw [Finset.sum_filter]
  have h1 : ∀ b : β', (if Q b then ∑ a ∈ Finset.univ.filter (fun a => g a = b), ρ.prob a else 0) =
      ∑ a : α', if g a = b ∧ Q b then ρ.prob a else 0 := by
    intro b; rw [Finset.sum_filter]; by_cases hQ : Q b <;> simp [hQ]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Nisan–Wigderson Single-Bit Prediction Bound**:
For any `i < m_out` with pairwise intersections `≤ d_des`, the `i`-th output bit of `trevisanExt`
is within TVD `γ + 2^(-k_Y) * 2^(i * 2^d_des) * (32 / γ^4)` of uniform given `(seed, bits_{< i})`! -/
theorem trevisan_single_bit_tvd (k d m_out d_seed d_des : ℕ)
    (S : Fin m_out → (Fin (2 * (2 * 3 ^ k)) ↪ Fin d_seed))
    (hdes : ∀ (i j : Fin m_out), j.val < i.val →
      (Finset.univ.image (S j) ∩ Finset.univ.image (S i)).card ≤ d_des)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_Y γ : ℝ)
    (hk : μ.HasMinEntropy k_Y) (hγ : 0 < γ)
    (hd : (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k) ≤ γ ^ 4 / 32)
    (i : ℕ) (hi : i < m_out) :
    let Ext := trevisanExt k d m_out d_seed S
    let μi := (strongExtDist μ Ext).map
      (fun p => ((p.1, takePrefix (Nat.le_of_lt hi) p.2), p.2 ⟨i, hi⟩))
    FinDist.tvd μi ((μi.map Prod.fst).prod FinDist.univUniform) ≤
      γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by
  classical
  intro Ext μi
  let D := 2 * 3 ^ k
  let F := BinField k
  -- Use `tvd_bool_eq_optPred_adv`: let `P` be the optimal predictor for bit `i` given `(z, pref)`!
  rw [tvd_bool_eq_optPred_adv μi]
  let P := optPred μi
  -- Split `Fin d_seed` into `In := image (S ⟨i, hi⟩)` (size `2 * D`) and `Out := univ \ In`!
  let Si : Fin (2 * D) ↪ Fin d_seed := S ⟨i, hi⟩
  let InSet : Finset (Fin d_seed) := Finset.univ.image Si
  let OutSet : Finset (Fin d_seed) := Finset.univ \ InSet
  -- Bijection `(Fin d_seed → ZMod 2) ≃ (Fin (2 * D) → ZMod 2) × (OutSet → ZMod 2)`!
  let merge (a : Fin (2 * D) → ZMod 2) (b : OutSet → ZMod 2) : Fin d_seed → ZMod 2 :=
    fun t =>
      if ht : t ∈ InSet then
        a (Classical.choose (Finset.mem_image.mp ht))
      else
        b ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
  have hmerge_Si : ∀ a b (j : Fin (2 * D)), merge a b (Si j) = a j := by
    intro a b j
    have hmem : Si j ∈ InSet := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    unfold merge; rw [dif_pos hmem]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    rw [Si.injective hspec]
  let eSeed : ((Fin (2 * D) → ZMod 2) × (OutSet → ZMod 2)) ≃ (Fin d_seed → ZMod 2) :=
    { toFun := fun ⟨a, b⟩ => merge a b
      invFun := fun z => (fun j => z (Si j), fun t => z t.1)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext j; exact hmerge_Si a b j
        · funext ⟨t, ht⟩
          have hnot : t ∉ InSet := (Finset.mem_sdiff.mp ht).2
          dsimp only; unfold merge; rw [dif_neg hnot]
      right_inv := fun z => by
        funext t; dsimp only; unfold merge
        by_cases ht : t ∈ InSet
        · rw [dif_pos ht]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp ht)).2
          dsimp only; rw [hspec]
        · rw [dif_neg ht] }
  -- Express `μi.event (p.2 = P p.1) - 1/2` as an average over `b : OutSet → ZMod 2`!
  let adv_b (b : OutSet → ZMod 2) : ℝ :=
    ∑ y : Fin (d + 1) → F, μ.prob y *
      (((Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
        rshCode k d y (splitRSHIdx k a) =
          P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))))).card : ℝ) /
        (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) - 1 / 2)
  have havg_eq : μi.event (fun p => p.2 = P p.1) - 1 / 2 =
      ((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) * ∑ b : OutSet → ZMod 2, adv_b b := by
    have hcard_seed : (Fintype.card (Fin d_seed → ZMod 2) : ℝ) =
        (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) * (Fintype.card (OutSet → ZMod 2) : ℝ) := by
      have hnat : Fintype.card (Fin d_seed → ZMod 2) =
          Fintype.card (Fin (2 * D) → ZMod 2) * Fintype.card (OutSet → ZMod 2) := by
        rw [← Fintype.card_prod]; exact (Fintype.card_congr eSeed).symm
      exact_mod_cast hnat
    have hA_pos : (0 : ℝ) < (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hB_pos : (0 : ℝ) < (Fintype.card (OutSet → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    -- Expand `μi.event (p.2 = P p.1)` directly over `(z, y)`!
    have hev_eq : μi.event (fun p => p.2 = P p.1) =
        ∑ z : Fin d_seed → ZMod 2, ∑ y : Fin (d + 1) → F,
          if Ext z y ⟨i, hi⟩ = P (z, takePrefix (Nat.le_of_lt hi) (Ext z y)) then
            ((1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ)) * μ.prob y
          else 0 := by
      let ρ0 := (FinDist.univUniform (α := Fin d_seed → ZMod 2)).prod μ
      have h1 := finDist_map_event (ρ0.map (fun p => (p.1, Ext p.1 p.2)))
        (fun p => ((p.1, takePrefix (Nat.le_of_lt hi) p.2), p.2 ⟨i, hi⟩))
        (fun p => p.2 = P p.1)
      have h2 := finDist_map_event ρ0 (fun p => (p.1, Ext p.1 p.2))
        (fun p => p.2 ⟨i, hi⟩ = P (p.1, takePrefix (Nat.le_of_lt hi) p.2))
      unfold FinDist.event at h2
      rw [Finset.sum_filter] at h2
      change ((ρ0.map (fun p => (p.1, Ext p.1 p.2))).map
        (fun p => ((p.1, takePrefix (Nat.le_of_lt hi) p.2), p.2 ⟨i, hi⟩))).event (fun p => p.2 = P p.1) = _
      rw [h1, h2, Fintype.sum_prod_type]
      rfl
    rw [hev_eq]
    -- Reindex `z` via `eSeed (a, b)`!
    have hreidx_z : (∑ z : Fin d_seed → ZMod 2, ∑ y : Fin (d + 1) → F,
        if Ext z y ⟨i, hi⟩ = P (z, takePrefix (Nat.le_of_lt hi) (Ext z y)) then
          ((1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ)) * μ.prob y
        else 0) =
        ∑ b : OutSet → ZMod 2, ∑ a : Fin (2 * D) → ZMod 2, ∑ y : Fin (d + 1) → F,
          if Ext (merge a b) y ⟨i, hi⟩ = P (merge a b, takePrefix (Nat.le_of_lt hi) (Ext (merge a b) y)) then
            ((1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ)) * μ.prob y
          else 0 := by
      let gZ : (Fin d_seed → ZMod 2) → ℝ := fun z =>
        ∑ y : Fin (d + 1) → F,
          if Ext z y ⟨i, hi⟩ = P (z, takePrefix (Nat.le_of_lt hi) (Ext z y)) then
            ((1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ)) * μ.prob y
          else 0
      have h1 : ∑ z : Fin d_seed → ZMod 2, gZ z =
          ∑ ab : (Fin (2 * D) → ZMod 2) × (OutSet → ZMod 2), gZ (eSeed ab) :=
        (Fintype.sum_equiv eSeed (fun ab => gZ (eSeed ab)) gZ (fun _ => rfl)).symm
      change ∑ z, gZ z = ∑ b, ∑ a, gZ (merge a b)
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    rw [hreidx_z]
    -- Rewrite `adv_b b` and match both sides!
    have hRHS_b : ∀ b : OutSet → ZMod 2,
        ((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) * adv_b b =
        (∑ a : Fin (2 * D) → ZMod 2, ∑ y : Fin (d + 1) → F,
          if Ext (merge a b) y ⟨i, hi⟩ = P (merge a b, takePrefix (Nat.le_of_lt hi) (Ext (merge a b) y)) then
            ((1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ)) * μ.prob y
          else 0) - ((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) * (1 / 2) := by
      intro b
      unfold adv_b
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul, mul_sub]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hExt_eq : ∀ a : Fin (2 * D) → ZMod 2,
          Ext (merge a b) y ⟨i, hi⟩ = rshCode k d y (splitRSHIdx k a) := by
        intro a; unfold Ext trevisanExt; congr 2; funext r; exact hmerge_Si a b r
      have hPref_eq : ∀ a : Fin (2 * D) → ZMod 2,
          takePrefix (Nat.le_of_lt hi) (Ext (merge a b) y) =
            fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r))) := by
        intro a; funext j; rfl
      have hcard_eq : ((Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
            rshCode k d y (splitRSHIdx k a) =
              P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))))).card : ℝ) =
          ∑ a : Fin (2 * D) → ZMod 2,
            if Ext (merge a b) y ⟨i, hi⟩ = P (merge a b, takePrefix (Nat.le_of_lt hi) (Ext (merge a b) y)) then
              (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
              rshCode k d y (splitRSHIdx k a) =
                P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r))))) =
            Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
              Ext (merge a b) y ⟨i, hi⟩ = P (merge a b, takePrefix (Nat.le_of_lt hi) (Ext (merge a b) y))) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hExt_eq a, hPref_eq a]
        rw [hf]
      rw [hcard_eq, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs
      · rw [hcard_seed]; field_simp [hA_pos.ne', hB_pos.ne']
      · ring
    rw [Finset.mul_sum]
    simp_rw [hRHS_b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcancel : (Fintype.card (OutSet → ZMod 2) : ℝ) * (((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) * (1 / 2)) = 1 / 2 := by
      field_simp [hB_pos.ne']
    rw [hcancel]
  -- Now bound `adv_b b` for EVERY fixed `b : OutSet → ZMod 2` by `γ + 2^(-k_Y) * 2^(i * 2^d_des) * (32 / γ^4)`!
  have hbound_b : ∀ b : OutSet → ZMod 2,
      adv_b b ≤ γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by
    intro b
    -- For each `j : Fin i`, let `Inter j := Finset.univ.filter (fun r : Fin (2 * D) => Si r ∈ image (S j))`
    -- Its cardinality is `≤ d_des`!
    -- For each fixed `y`, the `j`-th bit `a ↦ rshCode k d y (splitRSHIdx k (fun r => merge a b (S j r)))`
    -- depends ONLY on `a` restricted to `Inter j` — so we can represent its truth table in `Fin (2^d_des) → Bool`!
    let Inter (j : Fin i) : Finset (Fin (2 * D)) :=
      Finset.univ.filter (fun r : Fin (2 * D) => Si r ∈ Finset.univ.image (S ⟨j.val, lt_trans j.isLt hi⟩))
    have hInter_le : ∀ j : Fin i, (Inter j).card ≤ d_des := by
      intro j
      have hcard_eq : (Inter j).card =
          (Finset.univ.image (S ⟨j.val, lt_trans j.isLt hi⟩) ∩ InSet).card := by
        refine Finset.card_bij (fun r _ => Si r) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
        · intro r₁ _ r₂ _ heq; exact Si.injective heq
        · intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ht
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩, rfl⟩
      rw [hcard_eq]
      exact hdes ⟨i, hi⟩ ⟨j.val, lt_trans j.isLt hi⟩ j.isLt
    -- Enumerate `Inter j` via `eInt j : Fin (Inter j).card ≃ Inter j`, and pad to `Fin d_des → ZMod 2`!
    let projInt (j : Fin i) (a : Fin (2 * D) → ZMod 2) : Fin d_des → ZMod 2 :=
      fun idx =>
        if hidx : idx.val < (Inter j).card then a ((Inter j).equivFin.symm ⟨idx.val, hidx⟩).1
        else 0
    -- For each `y`, define its truth-table tuple `TT y : Fin i → ((Fin d_des → ZMod 2) → Bool)`!
    let evalJ (j : Fin i) (y : Fin (d + 1) → F) (u : Fin d_des → ZMod 2) : Bool :=
      let a_u : Fin (2 * D) → ZMod 2 := fun r =>
        if hr : r ∈ Inter j then
          u ⟨((Inter j).equivFin ⟨r, hr⟩).val, lt_of_lt_of_le ((Inter j).equivFin ⟨r, hr⟩).isLt (hInter_le j)⟩
        else 0
      rshCode k d y (splitRSHIdx k (fun r => merge a_u b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))
    have hevalJ_eq : ∀ (j : Fin i) (y : Fin (d + 1) → F) (a : Fin (2 * D) → ZMod 2),
        evalJ j y (projInt j a) =
          rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r))) := by
      intro j y a
      unfold evalJ
      apply congrArg (fun v => rshCode k d y (splitRSHIdx k v))
      funext r
      set t := S ⟨j.val, lt_trans j.isLt hi⟩ r
      unfold merge
      by_cases ht : t ∈ InSet
      · rw [dif_pos ht, dif_pos ht]
        set r₀ := Classical.choose (Finset.mem_image.mp ht)
        have hr₀_eq : Si r₀ = t := (Classical.choose_spec (Finset.mem_image.mp ht)).2
        have hr₀_mem : r₀ ∈ Inter j := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hr₀_eq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        simp only [hr₀_mem, ↓reduceDIte, projInt]
        have hlt : ((Inter j).equivFin ⟨r₀, hr₀_mem⟩).val < (Inter j).card :=
          ((Inter j).equivFin ⟨r₀, hr₀_mem⟩).isLt
        rw [dif_pos hlt]
        have heq : (Inter j).equivFin.symm ⟨((Inter j).equivFin ⟨r₀, hr₀_mem⟩).val, hlt⟩ = ⟨r₀, hr₀_mem⟩ :=
          (Inter j).equivFin.symm_apply_apply ⟨r₀, hr₀_mem⟩
        exact congrArg (fun x : Inter j => a x.1) heq
      · rw [dif_neg ht, dif_neg ht]
    -- Type of truth-table tuples `TTType := Fin i → ((Fin d_des → ZMod 2) → Bool)`
    -- Card of `TTType` is `2 ^ (i * 2 ^ d_des)`!
    let TTType := Fin i → ((Fin d_des → ZMod 2) → Bool)
    have hTT_card : (Fintype.card TTType : ℝ) = (2 : ℝ) ^ (i * 2 ^ d_des) := by
      have hnat : Fintype.card TTType = 2 ^ (i * 2 ^ d_des) := by
        dsimp only [TTType]
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
      exact_mod_cast hnat
    -- For each `τ : TTType`, define the fixed predictor `P_τ : F × (Fin D → ZMod 2) → Bool`!
    let eIdx : (Fin (2 * D) → ZMod 2) ≃ (F × (Fin D → ZMod 2)) :=
      Equiv.ofBijective (splitRSHIdx k) (splitRSHIdx_bijective k)
    let P_τ (τ : TTType) (idx : F × (Fin D → ZMod 2)) : Bool :=
      let a := eIdx.symm idx
      P (merge a b, fun j : Fin i => τ j (projInt j a))
    -- Let `BadY := {y | γ ≤ adv_y(y)}`, and show `BadY ⊆ biUnion_{τ : TTType} {y | γ ≤ |adv(P_τ, y)|}`!
    let advY (y : Fin (d + 1) → F) : ℝ :=
      ((Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
        rshCode k d y (splitRSHIdx k a) =
          P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))))).card : ℝ) /
        (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) - 1 / 2
    let BadY : Finset (Fin (d + 1) → F) := Finset.univ.filter (fun y => γ ≤ advY y)
    have hBadY_card : (BadY.card : ℝ) ≤ (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by
      let GoodFor (τ : TTType) : Finset (Fin (d + 1) → F) :=
        Finset.univ.filter (fun y => γ ≤ |((Finset.univ.filter (fun idx : F × (Fin D → ZMod 2) =>
          P_τ τ idx = rshCode k d y idx)).card : ℝ) / (Fintype.card (F × (Fin D → ZMod 2)) : ℝ) - 1 / 2|)
      have hsub : BadY ⊆ (Finset.univ : Finset TTType).biUnion GoodFor := by
        intro y hy
        have hγle : γ ≤ advY y := (Finset.mem_filter.mp hy).2
        let τy : TTType := fun j u => evalJ j y u
        refine Finset.mem_biUnion.mpr ⟨τy, Finset.mem_univ τy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩⟩
        -- Show `advY y` equals the `P_τ τy` advantage!
        have heq_card : (Finset.univ.filter (fun idx : F × (Fin D → ZMod 2) =>
            P_τ τy idx = rshCode k d y idx)).card =
            (Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
              rshCode k d y (splitRSHIdx k a) =
                P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))))).card := by
          refine Finset.card_bij (fun idx _ => eIdx.symm idx) ?_ ?_ ?_
          · intro idx hidx
            rw [Finset.mem_filter] at hidx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 := hidx.2
            simp only [P_τ, τy] at h1
            have h2 : splitRSHIdx k (eIdx.symm idx) = idx := eIdx.apply_symm_apply idx
            have h3 : (fun j : Fin i => evalJ j y (projInt j (eIdx.symm idx))) =
                (fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge (eIdx.symm idx) b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))) :=
              funext (fun j => hevalJ_eq j y (eIdx.symm idx))
            rw [h2, ← h1, h3]
          · intro idx₁ _ idx₂ _ heq; exact eIdx.symm.injective heq
          · intro a ha
            rw [Finset.mem_filter] at ha
            refine ⟨eIdx a, ?_, eIdx.symm_apply_apply a⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [P_τ, τy, Equiv.symm_apply_apply]
            have h1 : (fun j : Fin i => evalJ j y (projInt j a)) =
                (fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))) :=
              funext (fun j => hevalJ_eq j y a)
            rw [h1]; exact ha.2.symm
        have heq_tot : Fintype.card (F × (Fin D → ZMod 2)) = Fintype.card (Fin (2 * D) → ZMod 2) :=
          (Fintype.card_congr eIdx).symm
        rw [heq_card, heq_tot]
        exact hγle.trans (le_abs_self _)
      have hcard_le : (BadY.card : ℝ) ≤ ∑ τ : TTType, ((GoodFor τ).card : ℝ) := by
        have hnat : BadY.card ≤ ∑ τ : TTType, (GoodFor τ).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      calc
        (BadY.card : ℝ) ≤ ∑ τ : TTType, ((GoodFor τ).card : ℝ) := hcard_le
        _ ≤ ∑ _τ : TTType, (32 / γ ^ 4) :=
            Finset.sum_le_sum (fun τ _ => rsh_list_decoding_bound k d (P_τ τ) γ hγ hd)
        _ = (Fintype.card TTType : ℝ) * (32 / γ ^ 4) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by rw [hTT_card]
    -- Split `adv_b b = ∑ y, μ.prob y * advY y` into `y ∈ BadY` (`advY y ≤ 1/2 ≤ 1`) and `y ∉ BadY` (`advY y < γ`)!
    have hadv_le1 : ∀ y, advY y ≤ 1 := by
      intro y; unfold advY
      have h1 : ((Finset.univ.filter (fun a : Fin (2 * D) → ZMod 2 =>
          rshCode k d y (splitRSHIdx k a) =
            P (merge a b, fun j : Fin i => rshCode k d y (splitRSHIdx k (fun r => merge a b (S ⟨j.val, lt_trans j.isLt hi⟩ r)))))).card : ℝ) ≤
          (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) := by exact_mod_cast Finset.card_le_univ _
      have hpos : (0 : ℝ) < (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hdiv : _ / (Fintype.card (Fin (2 * D) → ZMod 2) : ℝ) ≤ 1 := (div_le_one hpos).mpr h1
      linarith
    calc
      adv_b b = ∑ y : Fin (d + 1) → F, μ.prob y * advY y := rfl
      _ ≤ ∑ y : Fin (d + 1) → F, (μ.prob y * γ + (if y ∈ BadY then μ.prob y else 0)) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          by_cases hy : y ∈ BadY
          · simp only [hy, ↓reduceIte]
            have h1 := mul_le_mul_of_nonneg_left (hadv_le1 y) (μ.nonneg y)
            have h2 : 0 ≤ μ.prob y * γ := mul_nonneg (μ.nonneg y) hγ.le
            linarith
          · simp only [hy, ↓reduceIte, add_zero]
            have hlt : advY y < γ := by
              simpa only [BadY, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hy
            exact mul_le_mul_of_nonneg_left hlt.le (μ.nonneg y)
      _ = γ + ∑ y ∈ BadY, μ.prob y := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun y => y ∈ BadY) = BadY := by ext y; simp
          rw [hfilt]
      _ ≤ γ + (BadY.card : ℝ) * (2 : ℝ) ^ (-k_Y) := by
          have hsum : ∑ y ∈ BadY, μ.prob y ≤ ∑ _y ∈ BadY, (2 : ℝ) ^ (-k_Y) :=
            Finset.sum_le_sum (fun y _ => hk y)
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          linarith
      _ ≤ γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by
          have hmul := mul_le_mul_of_nonneg_right hBadY_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-k_Y))
          linarith
  -- Average `hbound_b` over all `b : OutSet → ZMod 2`!
  rw [havg_eq]
  have hB_pos : (0 : ℝ) < (Fintype.card (OutSet → ZMod 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) * ∑ b : OutSet → ZMod 2, adv_b b
      ≤ ((1 : ℝ) / (Fintype.card (OutSet → ZMod 2) : ℝ)) *
          ∑ _b : OutSet → ZMod 2, (γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => hbound_b b)) (by positivity)
    _ = γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (i * 2 ^ d_des) * (32 / γ ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hB_pos.ne']

/-- **Complete Trevisan Strong Seeded Extractor Theorem**:
Combines `trevisan_single_bit_tvd` with `Mod2g.tvd_fin_uniform_of_sequential` (induction over
all `m_out` output bits) to prove that `trevisanExt k d m_out d_seed S` is a strong seeded
extractor with TVD `≤ m_out * (γ + 2^(-k_Y) * 2^(m_out * 2^d_des) * (32 / γ^4))`! -/
theorem trevisanExt_strongExt (k d m_out d_seed d_des : ℕ)
    (S : Fin m_out → (Fin (2 * (2 * 3 ^ k)) ↪ Fin d_seed))
    (hdes : ∀ (i j : Fin m_out), j.val < i.val →
      (Finset.univ.image (S j) ∩ Finset.univ.image (S i)).card ≤ d_des)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_Y γ : ℝ)
    (hk : μ.HasMinEntropy k_Y) (hγ : 0 < γ)
    (hd : (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k) ≤ γ ^ 4 / 32) :
    FinDist.tvd (strongExtDist μ (trevisanExt k d m_out d_seed S)) FinDist.univUniform ≤
      (m_out : ℝ) * (γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (m_out * 2 ^ d_des) * (32 / γ ^ 4)) := by
  classical
  -- Express `strongExtDist μ Ext` as `(seed, out)` and average `tvd_fin_uniform_of_sequential`?
  -- Even simpler: prove by induction on `n ≤ m_out` that `(seed, takePrefix n out)` is within
  -- `n * ε_bit` of `univUniform` on `(Fin d_seed → ZMod 2) × (Fin n → Bool)`!
  let Ext := trevisanExt k d m_out d_seed S
  let ε_bit : ℝ := γ + (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (m_out * 2 ^ d_des) * (32 / γ ^ 4)
  have hstep : ∀ (n : ℕ) (hn : n ≤ m_out),
      FinDist.tvd ((strongExtDist μ Ext).map (fun p => (p.1, takePrefix hn p.2)))
        FinDist.univUniform ≤ (n : ℝ) * ε_bit := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := Fintype.card_unique
      have hp : ((strongExtDist μ Ext).map (fun p => (p.1, takePrefix hn p.2))).prob =
          (FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin 0 → Bool))).prob := by
        funext ⟨z, u⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        rw [Finset.sum_filter]
        have hcoll : (∑ p : (Fin d_seed → ZMod 2) × (Fin m_out → Bool),
            if (p.1, takePrefix hn p.2) = (z, u) then
              ∑ q ∈ Finset.univ.filter (fun q : (Fin d_seed → ZMod 2) × (Fin (d + 1) → BinField k) => (q.1, Ext q.1 q.2) = p),
                (1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ) * μ.prob q.2
            else 0) =
            ∑ q : (Fin d_seed → ZMod 2) × (Fin (d + 1) → BinField k),
              if (q.1, takePrefix hn (Ext q.1 q.2)) = (z, u) then
                (1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ) * μ.prob q.2
              else 0 := by
          have h1 : ∀ p : (Fin d_seed → ZMod 2) × (Fin m_out → Bool),
              (if (p.1, takePrefix hn p.2) = (z, u) then
                ∑ q ∈ Finset.univ.filter (fun q : (Fin d_seed → ZMod 2) × (Fin (d + 1) → BinField k) => (q.1, Ext q.1 q.2) = p),
                  (1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ) * μ.prob q.2
              else 0) =
              ∑ q : (Fin d_seed → ZMod 2) × (Fin (d + 1) → BinField k),
                if (q.1, Ext q.1 q.2) = p ∧ (p.1, takePrefix hn p.2) = (z, u) then
                  (1 : ℝ) / (Fintype.card (Fin d_seed → ZMod 2) : ℝ) * μ.prob q.2
                else 0 := by
            intro p; rw [Finset.sum_filter]; by_cases h : (p.1, takePrefix hn p.2) = (z, u) <;> simp [h]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Finset.sum_eq_single (q.1, Ext q.1 q.2)]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hcoll, Fintype.sum_prod_type, Finset.sum_eq_single z]
        · have hsub : ∀ y, takePrefix hn (Ext z y) = u := fun _ => Subsingleton.elim _ _
          simp only [hsub, ↓reduceIte, ← Finset.mul_sum, μ.sum_eq_one, mul_one,
            Fintype.card_prod, hcard, mul_one]
        · intro z' _ hz'; refine Finset.sum_eq_zero (fun _ _ => by simp [hz'])
        · intro hm; exact absurd (Finset.mem_univ z) hm
      have h0 : FinDist.tvd ((strongExtDist μ Ext).map (fun p => (p.1, takePrefix hn p.2)))
          FinDist.univUniform = 0 := by unfold FinDist.tvd; rw [hp]; simp
      simp [h0]
    | succ r ih =>
      intro hr
      have hr_lt : r < m_out := Nat.lt_of_succ_le hr
      have hIH := ih (Nat.le_of_lt hr_lt)
      have hbit := trevisan_single_bit_tvd k d m_out d_seed d_des S hdes μ k_Y γ hk hγ hd r hr_lt
      have hbit_le :
          FinDist.tvd ((strongExtDist μ Ext).map (fun p => ((p.1, takePrefix (Nat.le_of_lt hr_lt) p.2), p.2 ⟨r, hr_lt⟩)))
            ((((strongExtDist μ Ext).map (fun p => ((p.1, takePrefix (Nat.le_of_lt hr_lt) p.2), p.2 ⟨r, hr_lt⟩))).map Prod.fst).prod
              FinDist.univUniform) ≤ ε_bit := by
        refine hbit.trans ?_
        have hpow : (2 : ℝ) ^ (r * 2 ^ d_des) ≤ (2 : ℝ) ^ (m_out * 2 ^ d_des) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hr_lt.le)
        have h1 : (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (r * 2 ^ d_des) * (32 / γ ^ 4) ≤
            (2 : ℝ) ^ (-k_Y) * (2 : ℝ) ^ (m_out * 2 ^ d_des) * (32 / γ ^ 4) := by
          gcongr
        linarith
      -- Reassociate `(Seed × (Fin r → Bool)) × Bool ≃ Seed × (Fin (r + 1) → Bool)`
      let eSplit : ((Fin d_seed → ZMod 2) × (Fin r → Bool)) × Bool ≃
          (Fin d_seed → ZMod 2) × (Fin (r + 1) → Bool) :=
        { toFun := fun ⟨⟨z, pref⟩, b⟩ => (z, Fin.snoc pref b)
          invFun := fun ⟨z, out⟩ => ((z, Fin.init out), out (Fin.last r))
          left_inv := fun ⟨⟨z, pref⟩, b⟩ => by
            apply Prod.ext
            · apply Prod.ext; rfl; funext j; simp [Fin.init, Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun ⟨z, out⟩ => by
            apply Prod.ext; rfl; exact Fin.snoc_init_self out }
      let μr := (strongExtDist μ Ext).map (fun p => ((p.1, takePrefix (Nat.le_of_lt hr_lt) p.2), p.2 ⟨r, hr_lt⟩))
      have hLHS_eq : μr.map eSplit = (strongExtDist μ Ext).map (fun p => (p.1, takePrefix hr p.2)) := by
        unfold μr; rw [finDist_map_comp]
        congr 1; funext ⟨z, out⟩
        simp only [Function.comp, eSplit, Equiv.coe_fn_mk]
        congr 1; funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc, takePrefix]
        · intro j'; simp [Fin.snoc, takePrefix]
      have hmarg_eq : μr.map Prod.fst =
          (strongExtDist μ Ext).map (fun p => (p.1, takePrefix (Nat.le_of_lt hr_lt) p.2)) := by
        unfold μr; rw [finDist_map_comp]; rfl
      have htri := FinDist.tvd_triangle μr ((μr.map Prod.fst).prod (FinDist.univUniform (α := Bool)))
        ((FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin r → Bool))).prod (FinDist.univUniform (α := Bool)))
      have hprod_tvd : FinDist.tvd ((μr.map Prod.fst).prod (FinDist.univUniform (α := Bool)))
          ((FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin r → Bool))).prod (FinDist.univUniform (α := Bool))) ≤
          (r : ℝ) * ε_bit := by
        have h1 := FinDist.tvd_prod_le (μr.map Prod.fst)
          (FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin r → Bool)))
          (FinDist.univUniform (α := Bool)) FinDist.univUniform
        have h0 : FinDist.tvd (FinDist.univUniform (α := Bool)) FinDist.univUniform = 0 := by
          unfold FinDist.tvd; simp
        rw [hmarg_eq]
        rw [hmarg_eq] at h1
        linarith
      have hunif_prod : ((FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin r → Bool))).prod
          (FinDist.univUniform (α := Bool))).map eSplit = FinDist.univUniform := by
        have hp : ((FinDist.univUniform (α := (Fin d_seed → ZMod 2) × (Fin r → Bool))).prod
            (FinDist.univUniform (α := Bool))).prob =
            (FinDist.univUniform (α := ((Fin d_seed → ZMod 2) × (Fin r → Bool)) × Bool)).prob := by
          funext ⟨a, b⟩; unfold FinDist.prod FinDist.univUniform; dsimp only
          rw [Fintype.card_prod (α := (Fin d_seed → ZMod 2) × (Fin r → Bool)), Nat.cast_mul]; ring
        have hfin : ∀ {u v : FinDist (((Fin d_seed → ZMod 2) × (Fin r → Bool)) × Bool)}, u.prob = v.prob → u = v := by
          intro u v h; cases u; cases v; congr
        rw [hfin hp]; exact map_univUniform_equiv eSplit
      rw [← hLHS_eq, ← hunif_prod, tvd_map_equiv eSplit]
      push_cast; linarith
  have hfull := hstep m_out le_rfl
  have hid : (strongExtDist μ Ext).map (fun p => (p.1, takePrefix le_rfl p.2)) = strongExtDist μ Ext := by
    have hp : ((strongExtDist μ Ext).map (fun p => (p.1, takePrefix le_rfl p.2))).prob =
        (strongExtDist μ Ext).prob := by
      funext ⟨z, out⟩; unfold FinDist.map; dsimp only
      rw [Finset.sum_filter, Finset.sum_eq_single (z, out)]
      · have htp : takePrefix le_rfl out = out := by funext j; rfl
        simp [htp]
      · intro ⟨z', out'⟩ _ hne
        have : (z', takePrefix le_rfl out') ≠ (z, out) := by
          intro h; apply hne
          exact Prod.ext (congrArg Prod.fst h) (by funext j; exact congrFun (congrArg Prod.snd h) j)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {u v : FinDist ((Fin d_seed → ZMod 2) × (Fin m_out → Bool))}, u.prob = v.prob → u = v := by
      intro u v h; cases u; cases v; congr
    exact hfin hp
  rwa [hid] at hfull

end TrevisanExtractor

end Erdos78CZ16

end

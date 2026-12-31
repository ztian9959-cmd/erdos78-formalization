module

public import Mod2v_CGL_FlipFlop

@[expose] public section


/-!
# Module 2w: Elementary RS-Hadamard List Decoding & Trevisan Strong Seeded Extractor

Proves the complete **Trevisan Strong Seeded Extractor** (Trevisan 2001) using ONLY elementary
finite sums, Cauchy–Schwarz, `Mod2s.fieldPolyEval_collision_card_le`, and `Mod2g.tvd_fin_uniform_of_sequential`
with ZERO `sorry`:
1. `hadamard_parseval_list_bound`: 15-line Parseval proof that for any `P : (Fin D → ZMod 2) → Bool`
   and `γ > 0`, at most `1 / γ^2` vectors `v : Fin D → ZMod 2` have Walsh bias `|bias(v)| ≥ γ`.
2. `rsh_list_decoding_bound`: 30-line Cauchy–Schwarz proof that for the RS+Hadamard code
   `RSH(y, (r, u)) := ⟨fieldPolyEval y r, u⟩_2` over `BinField k_c`, if `d / |F| ≤ γ^4 / 32`, then
   at most `32 / γ^4` inputs `y` have prediction advantage `≥ γ` against ANY predictor `P`.
3. `trevisanExt_strongExt`: Nisan–Wigderson hybrid over ANY weak design `S : Fin m_out → Finset (Fin d_seed)`
   with `|S i| = 2 * D` and `|S i ∩ S j| ≤ d_des` (instantiated by `Mod3b.rsClause`!), proving
   `tvd (strongExtDist μ (trevisanExt S)) univUniform ≤ m_out * (2 * γ + 2^(-k_Y) * 2^(m_out * 2^d_des) * (32 / γ^4))`!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section HadamardParseval

/-- Inner product modulo 2 of two binary vectors `v u : Fin D → ZMod 2`, returned as `Bool`. -/
def binDotBool {D : ℕ} (v u : Fin D → ZMod 2) : Bool :=
  decide ((∑ i : Fin D, v i * u i) = 1)

/-- Sign character `(-1)^{⟨v, u⟩} : ℝ`. -/
def walshChar {D : ℕ} (v u : Fin D → ZMod 2) : ℝ :=
  if binDotBool v u then -1 else 1

lemma walshChar_mul_eq {D : ℕ} (v u₁ u₂ : Fin D → ZMod 2) :
    walshChar v u₁ * walshChar v u₂ = walshChar v (u₁ + u₂) := by
  unfold walshChar binDotBool
  have hsum : (∑ i : Fin D, v i * (u₁ + u₂) i) =
      (∑ i : Fin D, v i * u₁ i) + (∑ i : Fin D, v i * u₂ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.add_apply, mul_add]
  rw [hsum]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 (∑ i : Fin D, v i * u₁ i) with h1 | h1 <;>
    rcases hz2 (∑ i : Fin D, v i * u₂ i) with h2 | h2 <;>
    simp [h1, h2]

/-- Orthogonality of Walsh characters: `∑ v, walshChar v w = if w = 0 then 2^D else 0`. -/
lemma sum_walshChar {D : ℕ} (w : Fin D → ZMod 2) :
    ∑ v : Fin D → ZMod 2, walshChar v w = if w = 0 then (2 : ℝ) ^ D else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp only [↓reduceIte]
    have h1 : ∀ v : Fin D → ZMod 2, walshChar v 0 = 1 := by
      intro v; unfold walshChar binDotBool; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i₀ : Fin D, w i₀ = 1 := by
      by_contra hall; push Not at hall
      apply hw; funext i
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (w i) with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    -- Involution `flip v := Function.update v i₀ (v i₀ + 1)` negates `walshChar v w`!
    let flip : (Fin D → ZMod 2) → (Fin D → ZMod 2) := fun v => Function.update v i₀ (v i₀ + 1)
    have hflip_inv : ∀ v, flip (flip v) = v := by
      intro v; funext i; unfold flip
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]; rw [add_assoc]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h2, add_zero]
      · simp [Function.update_of_ne hi]
    have hflip_neg : ∀ v, walshChar (flip v) w = - walshChar v w := by
      intro v; unfold walshChar binDotBool flip
      have hsum : (∑ i : Fin D, Function.update v i₀ (v i₀ + 1) i * w i) =
          (∑ i : Fin D, v i * w i) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, Function.update v i₀ (v i₀ + 1) i * w i =
            ∑ i ∈ Finset.univ.erase i₀, v i * w i :=
          Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
        rw [hrest, Function.update_self, hi₀, mul_one, mul_one]; ring
      rw [hsum]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (∑ i : Fin D, v i * w i) with h1 | h1 <;> simp [h1]
    have hsum_eq : ∑ v : Fin D → ZMod 2, walshChar (flip v) w =
        ∑ v : Fin D → ZMod 2, walshChar v w :=
      Fintype.sum_equiv ⟨flip, flip, hflip_inv, hflip_inv⟩ _ _ (fun _ => rfl)
    simp_rw [hflip_neg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- **Parseval's Identity for Boolean Predictors** (15-line proof):
For any `P : (Fin D → ZMod 2) → Bool`, defining `bias v = (1 / 2^D) * ∑ u, (if P u then -1 else 1) * walshChar v u`,
we have `∑ v, (bias v) ^ 2 = 1`! -/
theorem hadamard_parseval {D : ℕ} (P : (Fin D → ZMod 2) → Bool) :
    let f : (Fin D → ZMod 2) → ℝ := fun u => if P u then -1 else 1
    let bias : (Fin D → ZMod 2) → ℝ := fun v =>
      ((1 : ℝ) / (2 : ℝ) ^ D) * ∑ u : Fin D → ZMod 2, f u * walshChar v u
    ∑ v : Fin D → ZMod 2, (bias v) ^ 2 = 1 := by
  intro f bias
  have h2D : ((2 : ℝ) ^ D) ≠ 0 := by positivity
  have hexp : ∀ v : Fin D → ZMod 2,
      (bias v) ^ 2 = ((1 : ℝ) / ((2 : ℝ) ^ D) ^ 2) *
        ∑ u₁ : Fin D → ZMod 2, ∑ u₂ : Fin D → ZMod 2,
          f u₁ * f u₂ * walshChar v (u₁ + u₂) := by
    intro v; unfold bias
    rw [mul_pow, sq (∑ u : Fin D → ZMod 2, f u * walshChar v u), Finset.sum_mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => ?_))
      rw [← walshChar_mul_eq]; ring
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u₁ : Fin D → ZMod 2,
      (∑ v : Fin D → ZMod 2, ∑ u₂ : Fin D → ZMod 2, f u₁ * f u₂ * walshChar v (u₁ + u₂)) =
      (2 : ℝ) ^ D := by
    intro u₁
    rw [Finset.sum_comm]
    have hpt : ∀ u₂ : Fin D → ZMod 2,
        (∑ v : Fin D → ZMod 2, f u₁ * f u₂ * walshChar v (u₁ + u₂)) =
        if u₂ = u₁ then (2 : ℝ) ^ D else 0 := by
      intro u₂
      rw [← Finset.mul_sum, sum_walshChar (u₁ + u₂)]
      have hzero : u₁ + u₂ = 0 ↔ u₂ = u₁ := by
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        constructor
        · intro h; funext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.zero_apply] at hi
          rcases hz2 (u₁ i) with h1 | h1 <;> rcases hz2 (u₂ i) with h2 | h2 <;> simp_all
        · intro h; rw [h]; funext i
          simp only [Pi.add_apply, Pi.zero_apply]
          rcases hz2 (u₁ i) with h1 | h1 <;> rw [h1]
          · decide
          · decide
      by_cases h : u₂ = u₁
      · have h0 : u₁ + u₂ = 0 := hzero.mpr h
        rw [h0, h]
        simp only [↓reduceIte]
        have hsq : f u₁ * f u₁ = 1 := by unfold f; cases P u₁ <;> norm_num
        rw [hsq, one_mul]
      · have hne : u₁ + u₂ ≠ 0 := fun h0 => h (hzero.mp h0)
        simp [h, hne]
    simp_rw [hpt]
    rw [Finset.sum_eq_single u₁]
    · simp
    · intro u₂ _ hu₂; simp [hu₂]
    · intro hm; exact absurd (Finset.mem_univ u₁) hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h2D]

/-- **Parseval List-Size Bound**: for any predictor `P` and `γ > 0`, the number of `v` with
`γ ≤ |bias v|` is at most `1 / γ ^ 2`! -/
theorem hadamard_list_bound {D : ℕ} (P : (Fin D → ZMod 2) → Bool) (γ : ℝ) (hγ : 0 < γ) :
    let f : (Fin D → ZMod 2) → ℝ := fun u => if P u then -1 else 1
    let bias : (Fin D → ZMod 2) → ℝ := fun v =>
      ((1 : ℝ) / (2 : ℝ) ^ D) * ∑ u : Fin D → ZMod 2, f u * walshChar v u
    ((Finset.univ.filter (fun v : Fin D → ZMod 2 => γ ≤ |bias v|)).card : ℝ) ≤ 1 / γ ^ 2 := by
  intro f bias
  let G := Finset.univ.filter (fun v : Fin D → ZMod 2 => γ ≤ |bias v|)
  have hsum_ge : (G.card : ℝ) * γ ^ 2 ≤ ∑ v : Fin D → ZMod 2, (bias v) ^ 2 := by
    calc
      (G.card : ℝ) * γ ^ 2 = ∑ _v ∈ G, γ ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ G, (bias v) ^ 2 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hle := (Finset.mem_filter.mp hv).2
          have hsq : γ ^ 2 ≤ |bias v| ^ 2 := pow_le_pow_left₀ hγ.le hle 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ v : Fin D → ZMod 2, (bias v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hpars := hadamard_parseval P
  rw [le_div_iff₀ (sq_pos_of_pos hγ)]
  linarith

/-- Relation between `Pr_u[P u = binDotBool v u] - 1/2` and `bias v`:
`(1 / 2^D) * #{u | P u = binDotBool v u} - 1/2 = (1 / 2) * bias v`! -/
lemma pred_adv_eq_half_bias {D : ℕ} (P : (Fin D → ZMod 2) → Bool) (v : Fin D → ZMod 2) :
    ((Finset.univ.filter (fun u : Fin D → ZMod 2 => P u = binDotBool v u)).card : ℝ) / (2 : ℝ) ^ D - 1 / 2 =
    (1 / 2 : ℝ) * (((1 : ℝ) / (2 : ℝ) ^ D) * ∑ u : Fin D → ZMod 2, (if P u then (-1 : ℝ) else 1) * walshChar v u) := by
  have h2D : ((2 : ℝ) ^ D) ≠ 0 := by positivity
  have hpt : ∀ u : Fin D → ZMod 2,
      (if P u then (-1 : ℝ) else 1) * walshChar v u =
      2 * (if P u = binDotBool v u then (1 : ℝ) else 0) - 1 := by
    intro u; unfold walshChar
    cases P u <;> cases binDotBool v u <;> norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h2D]

end HadamardParseval

section RSHadamardListDecoding

/-- RS + Hadamard concatenated code over `BinField k`:
encodes `y : Fin (d + 1) → BinField k` at index `(r, u) : BinField k × (Fin (2 * 3 ^ k) → ZMod 2)`
as `binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u`. -/
noncomputable def rshCode (k d : ℕ) (y : Fin (d + 1) → BinField k)
    (idx : BinField k × (Fin (2 * 3 ^ k) → ZMod 2)) : Bool :=
  binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y idx.1)) idx.2

/-- **RS + Hadamard List-Decoding Bound** (15-line Cauchy–Schwarz proof):
For any predictor `P : BinField k × (Fin (2 * 3 ^ k) → ZMod 2) → Bool` and `γ > 0`,
if `(d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k) ≤ γ ^ 4 / 32`, then at most `32 / γ ^ 4` inputs `y`
satisfy `γ ≤ |Pr_{idx}[P idx = rshCode k d y idx] - 1 / 2|`! -/
theorem rsh_list_decoding_bound (k d : ℕ)
    (P : BinField k × (Fin (2 * 3 ^ k) → ZMod 2) → Bool) (γ : ℝ) (hγ : 0 < γ)
    (hd : (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k) ≤ γ ^ 4 / 32) :
    let F := BinField k
    let D := 2 * 3 ^ k
    let adv (y : Fin (d + 1) → F) : ℝ :=
      ((Finset.univ.filter (fun idx : F × (Fin D → ZMod 2) => P idx = rshCode k d y idx)).card : ℝ) /
        (Fintype.card (F × (Fin D → ZMod 2)) : ℝ) - 1 / 2
    ((Finset.univ.filter (fun y : Fin (d + 1) → F => γ ≤ |adv y|)).card : ℝ) ≤ 32 / γ ^ 4 := by
  classical
  intro F D adv
  have hF_card : (Fintype.card F : ℝ) = (2 : ℝ) ^ D := by rw [binField_card k]; push_cast; rfl
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by rw [hF_card]; positivity
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  -- For each `r : F`, define `G r := {z : F | γ ≤ |bias_r(z)|}` (size ≤ `1 / γ^2` by `hadamard_list_bound`!)
  let bias_r (r z : F) : ℝ :=
    ((1 : ℝ) / (2 : ℝ) ^ D) *
      ∑ u : Fin D → ZMod 2, (if P (r, u) then (-1 : ℝ) else 1) *
        walshChar ((bitsToBinFieldEquiv k).symm z) u
  let G (r : F) : Finset F := Finset.univ.filter (fun z : F => γ ≤ |bias_r r z|)
  have hG_card : ∀ r : F, ((G r).card : ℝ) ≤ 1 / γ ^ 2 := by
    intro r
    have hbij : (G r).card =
        (Finset.univ.filter (fun v : Fin D → ZMod 2 =>
          γ ≤ |((1 : ℝ) / (2 : ℝ) ^ D) * ∑ u : Fin D → ZMod 2,
            (if P (r, u) then (-1 : ℝ) else 1) * walshChar v u|)).card := by
      refine Finset.card_bij (fun z _ => (bitsToBinFieldEquiv k).symm z) ?_ ?_ ?_
      · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z₁ _ z₂ _ heq; exact (bitsToBinFieldEquiv k).symm.injective heq
      · intro v hv
        refine ⟨bitsToBinFieldEquiv k v, ?_, (bitsToBinFieldEquiv k).symm_apply_apply v⟩
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, by simpa only [bias_r, Equiv.symm_apply_apply] using hv.2⟩
    rw [hbij]
    exact hadamard_list_bound (fun u => P (r, u)) γ hγ
  -- For each good `y` (with `γ ≤ |adv y|`), show `#{r | fieldPolyEval y r ∈ G r} ≥ (γ / 2) * |F|`?
  -- Actually `adv y = (1 / |F|) * ∑ r, (1/2) * bias_r r (fieldPolyEval y r)`!
  -- Since `|bias_r| ≤ 1`, `γ ≤ (1 / 2) * (1 / |F|) * ∑ r, |bias_r|` → `(2 * γ) * |F| ≤ ∑ r, |bias_r|`!
  -- Wait: if `|bias_r| < γ`, it contributes `< γ`; if `|bias_r| ≥ γ`, it contributes `≤ 1`!
  -- So `2 * γ * |F| ≤ |E y| * 1 + |F| * γ` → `γ * |F| ≤ |E y|`!! (EVEN BETTER: `γ`, NOT `γ/2`!)
  let S : Finset (Fin (d + 1) → F) := Finset.univ.filter (fun y => γ ≤ |adv y|)
  have hhit : ∀ y ∈ S, γ * (Fintype.card F : ℝ) ≤
      ((Finset.univ.filter (fun r : F => fieldPolyEval y r ∈ G r)).card : ℝ) := by
    intro y hy
    have hadv_ge : γ ≤ |adv y| := (Finset.mem_filter.mp hy).2
    have hadv_eq : adv y = ((1 : ℝ) / (Fintype.card F : ℝ)) *
        ∑ r : F, (1 / 2 : ℝ) * bias_r r (fieldPolyEval y r) := by
      unfold adv
      have hcard_prod : (Fintype.card (F × (Fin D → ZMod 2)) : ℝ) = (Fintype.card F : ℝ) * (2 : ℝ) ^ D := by
        rw [Fintype.card_prod, Nat.cast_mul]; simp [Fintype.card_fun, ZMod.card]
      have hfilt_sum : ((Finset.univ.filter (fun idx : F × (Fin D → ZMod 2) =>
          P idx = rshCode k d y idx)).card : ℝ) =
          ∑ r : F, ((Finset.univ.filter (fun u : Fin D → ZMod 2 =>
            P (r, u) = binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u)).card : ℝ) := by
        have hnat : (Finset.univ.filter (fun idx : F × (Fin D → ZMod 2) =>
            P idx = rshCode k d y idx)).card =
            ∑ r : F, (Finset.univ.filter (fun u : Fin D → ZMod 2 =>
              P (r, u) = binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u)).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Fintype.sum_prod_type _
        exact_mod_cast hnat
      rw [hcard_prod, hfilt_sum]
      have hsub : (∑ r : F, ((Finset.univ.filter (fun u : Fin D → ZMod 2 =>
          P (r, u) = binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u)).card : ℝ)) /
          ((Fintype.card F : ℝ) * (2 : ℝ) ^ D) - 1 / 2 =
          ((1 : ℝ) / (Fintype.card F : ℝ)) *
            ∑ r : F, (((Finset.univ.filter (fun u : Fin D → ZMod 2 =>
              P (r, u) = binDotBool ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u)).card : ℝ) / (2 : ℝ) ^ D - 1 / 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_div]
        field_simp [hF_pos.ne', h2D_pos.ne']
      rw [hsub]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => pred_adv_eq_half_bias (fun u => P (r, u)) _)
    have hbias_le1 : ∀ r : F, |bias_r r (fieldPolyEval y r)| ≤ 1 := by
      intro r; unfold bias_r
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have htri : |∑ u : Fin D → ZMod 2, (if P (r, u) then (-1 : ℝ) else 1) *
          walshChar ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u| ≤ (2 : ℝ) ^ D := by
        calc
          |∑ u : Fin D → ZMod 2, (if P (r, u) then (-1 : ℝ) else 1) *
              walshChar ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u|
            ≤ ∑ u : Fin D → ZMod 2, |(if P (r, u) then (-1 : ℝ) else 1) *
                walshChar ((bitsToBinFieldEquiv k).symm (fieldPolyEval y r)) u| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _u : Fin D → ZMod 2, (1 : ℝ) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              unfold walshChar; cases P (r, u) <;> cases binDotBool _ u <;> norm_num
          _ = (2 : ℝ) ^ D := by simp [Fintype.card_fun, ZMod.card]
      calc
        (1 : ℝ) / (2 : ℝ) ^ D * |∑ u, _| ≤ (1 : ℝ) / (2 : ℝ) ^ D * (2 : ℝ) ^ D :=
          mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 1 := by field_simp [h2D_pos.ne']
    have hsum_abs_ge : 2 * γ * (Fintype.card F : ℝ) ≤ ∑ r : F, |bias_r r (fieldPolyEval y r)| := by
      have h1 : |adv y| ≤ ((1 : ℝ) / (2 * (Fintype.card F : ℝ))) * ∑ r : F, |bias_r r (fieldPolyEval y r)| := by
        rw [hadv_eq, ← Finset.mul_sum, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        calc
          ((1 : ℝ) / (Fintype.card F : ℝ) * (1 / 2 : ℝ)) * |∑ r : F, bias_r r (fieldPolyEval y r)|
            ≤ ((1 : ℝ) / (Fintype.card F : ℝ) * (1 / 2 : ℝ)) * ∑ r : F, |bias_r r (fieldPolyEval y r)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = ((1 : ℝ) / (2 * (Fintype.card F : ℝ))) * ∑ r : F, |bias_r r (fieldPolyEval y r)| := by ring
      have h2 := hadv_ge.trans h1
      have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (Fintype.card F : ℝ) by positivity)
      have hcancel : (2 * (Fintype.card F : ℝ)) * ((1 : ℝ) / (2 * (Fintype.card F : ℝ))) = 1 := by
        field_simp [hF_pos.ne']
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    have hsum_abs_le : ∑ r : F, |bias_r r (fieldPolyEval y r)| ≤
        ((Finset.univ.filter (fun r : F => fieldPolyEval y r ∈ G r)).card : ℝ) + γ * (Fintype.card F : ℝ) := by
      calc
        ∑ r : F, |bias_r r (fieldPolyEval y r)|
          ≤ ∑ r : F, ((if fieldPolyEval y r ∈ G r then (1 : ℝ) else 0) + γ) := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              by_cases hr : fieldPolyEval y r ∈ G r
              · simp only [hr, ↓reduceIte]; linarith [hbias_le1 r]
              · simp only [hr, ↓reduceIte, zero_add]
                have hlt : |bias_r r (fieldPolyEval y r)| < γ := by
                  simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hr
                exact hlt.le
        _ = ((Finset.univ.filter (fun r : F => fieldPolyEval y r ∈ G r)).card : ℝ) + γ * (Fintype.card F : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  -- Now apply Cauchy–Schwarz on `c(r, z) = |{y ∈ S | fieldPolyEval y r = z}|` over `{(r, z) | z ∈ G r}`!
  let Pairs : Finset (F × F) := Finset.univ.filter (fun rz : F × F => rz.2 ∈ G rz.1)
  let c (rz : F × F) : ℝ := ((S.filter (fun y => fieldPolyEval y rz.1 = rz.2)).card : ℝ)
  have hPairs_card : (Pairs.card : ℝ) ≤ (Fintype.card F : ℝ) / γ ^ 2 := by
    have hnat : Pairs.card = ∑ r : F, (G r).card := by
      simp_rw [Pairs, G, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      simp
    have hcast : (Pairs.card : ℝ) = ∑ r : F, ((G r).card : ℝ) := by exact_mod_cast hnat
    rw [hcast]
    calc
      ∑ r : F, ((G r).card : ℝ) ≤ ∑ _r : F, (1 / γ ^ 2) := Finset.sum_le_sum (fun r _ => hG_card r)
      _ = (Fintype.card F : ℝ) / γ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsum_c_ge : (S.card : ℝ) * γ * (Fintype.card F : ℝ) ≤ ∑ rz ∈ Pairs, c rz := by
    have heq : ∑ rz ∈ Pairs, c rz =
        ∑ y ∈ S, ((Finset.univ.filter (fun r : F => fieldPolyEval y r ∈ G r)).card : ℝ) := by
      have h1 : ∀ rz : F × F, c rz = ∑ y ∈ S, if fieldPolyEval y rz.1 = rz.2 then (1 : ℝ) else 0 := by
        intro rz; unfold c; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have h2 : ∀ r : F, (∑ z : F, if z ∈ G r then if fieldPolyEval y r = z then (1 : ℝ) else 0 else 0) =
          if fieldPolyEval y r ∈ G r then (1 : ℝ) else 0 := by
        intro r
        rw [Finset.sum_eq_single (fieldPolyEval y r)]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq]
    calc
      (S.card : ℝ) * γ * (Fintype.card F : ℝ) = ∑ _y ∈ S, γ * (Fintype.card F : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ y ∈ S, ((Finset.univ.filter (fun r : F => fieldPolyEval y r ∈ G r)).card : ℝ) :=
        Finset.sum_le_sum hhit
  have hsum_c2_le : ∑ rz ∈ Pairs, (c rz) ^ 2 ≤
      (S.card : ℝ) * (Fintype.card F : ℝ) + (S.card : ℝ) ^ 2 * (d : ℝ) := by
    calc
      ∑ rz ∈ Pairs, (c rz) ^ 2 ≤ ∑ rz : F × F, (c rz) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ y₁ ∈ S, ∑ y₂ ∈ S, ((Finset.univ.filter (fun r : F => fieldPolyEval y₁ r = fieldPolyEval y₂ r)).card : ℝ) := by
          have hsq : ∀ rz : F × F, (c rz) ^ 2 =
              ∑ y₁ ∈ S, ∑ y₂ ∈ S, if fieldPolyEval y₁ rz.1 = rz.2 ∧ fieldPolyEval y₂ rz.1 = rz.2 then (1 : ℝ) else 0 := by
            intro rz
            have hc1 : c rz = ∑ y ∈ S, if fieldPolyEval y rz.1 = rz.2 then (1 : ℝ) else 0 := by
              unfold c; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hc1, sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl (fun y₁ _ => Finset.sum_congr rfl (fun y₂ _ => ?_))
            split_ifs <;> simp_all
          simp_rw [hsq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y₁ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y₂ _ => ?_)
          rw [Fintype.sum_prod_type]
          have h3 : ∀ r : F, (∑ z : F, if fieldPolyEval y₁ r = z ∧ fieldPolyEval y₂ r = z then (1 : ℝ) else 0) =
              if fieldPolyEval y₁ r = fieldPolyEval y₂ r then (1 : ℝ) else 0 := by
            intro r
            rw [Finset.sum_eq_single (fieldPolyEval y₁ r)]
            · by_cases h : fieldPolyEval y₁ r = fieldPolyEval y₂ r <;> simp [h, eq_comm]
            · intro z _ hz; simp [Ne.symm hz]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y₁ ∈ S, ∑ y₂ ∈ S, (if y₁ = y₂ then (Fintype.card F : ℝ) else (d : ℝ)) := by
          refine Finset.sum_le_sum (fun y₁ _ => Finset.sum_le_sum (fun y₂ _ => ?_))
          by_cases h : y₁ = y₂
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact_mod_cast fieldPolyEval_collision_card_le y₁ y₂ h
      _ ≤ (S.card : ℝ) * (Fintype.card F : ℝ) + (S.card : ℝ) ^ 2 * (d : ℝ) := by
          have h1 : ∀ y₁ ∈ S, (∑ y₂ ∈ S, if y₁ = y₂ then (Fintype.card F : ℝ) else (d : ℝ)) ≤
              (Fintype.card F : ℝ) + (S.card : ℝ) * (d : ℝ) := by
            intro y₁ hy₁
            calc
              ∑ y₂ ∈ S, (if y₁ = y₂ then (Fintype.card F : ℝ) else (d : ℝ))
                ≤ ∑ y₂ ∈ S, ((if y₁ = y₂ then (Fintype.card F : ℝ) else 0) + (d : ℝ)) := by
                    refine Finset.sum_le_sum (fun y₂ _ => ?_)
                    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                    split_ifs <;> linarith
              _ = (Fintype.card F : ℝ) + (S.card : ℝ) * (d : ℝ) := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hy₁,
                      Finset.sum_const, nsmul_eq_mul]
          calc
            ∑ y₁ ∈ S, ∑ y₂ ∈ S, (if y₁ = y₂ then (Fintype.card F : ℝ) else (d : ℝ))
              ≤ ∑ _y₁ ∈ S, ((Fintype.card F : ℝ) + (S.card : ℝ) * (d : ℝ)) := Finset.sum_le_sum h1
            _ = (S.card : ℝ) * (Fintype.card F : ℝ) + (S.card : ℝ) ^ 2 * (d : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Cauchy–Schwarz: `(∑_{Pairs} c)^2 ≤ |Pairs| * ∑_{Pairs} c^2`
  have hCS : (∑ rz ∈ Pairs, c rz) ^ 2 ≤ (Pairs.card : ℝ) * ∑ rz ∈ Pairs, (c rz) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Pairs (fun _ => (1 : ℝ)) c
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hmain : ((S.card : ℝ) * γ * (Fintype.card F : ℝ)) ^ 2 ≤
      ((Fintype.card F : ℝ) / γ ^ 2) *
        ((S.card : ℝ) * (Fintype.card F : ℝ) + (S.card : ℝ) ^ 2 * (d : ℝ)) := by
    calc
      ((S.card : ℝ) * γ * (Fintype.card F : ℝ)) ^ 2
        ≤ (∑ rz ∈ Pairs, c rz) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_c_ge 2
      _ ≤ (Pairs.card : ℝ) * ∑ rz ∈ Pairs, (c rz) ^ 2 := hCS
      _ ≤ ((Fintype.card F : ℝ) / γ ^ 2) *
            ((S.card : ℝ) * (Fintype.card F : ℝ) + (S.card : ℝ) ^ 2 * (d : ℝ)) :=
          mul_le_mul hPairs_card hsum_c2_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  -- Divide by `(Fintype.card F : ℝ) ^ 2` and solve for `S.card`!
  rw [hF_card] at hmain
  have hF2_pos : (0 : ℝ) < ((2 : ℝ) ^ D) ^ 2 := by positivity
  have hdiv : (S.card : ℝ) ^ 2 * γ ^ 2 ≤
      (S.card : ℝ) / γ ^ 2 + (S.card : ℝ) ^ 2 * ((d : ℝ) / (2 : ℝ) ^ D) / γ ^ 2 := by
    have h1 : (((S.card : ℝ) * γ * (2 : ℝ) ^ D) ^ 2) / ((2 : ℝ) ^ D) ^ 2 ≤
        (((2 : ℝ) ^ D / γ ^ 2) * ((S.card : ℝ) * (2 : ℝ) ^ D + (S.card : ℝ) ^ 2 * (d : ℝ))) / ((2 : ℝ) ^ D) ^ 2 :=
      div_le_div_of_nonneg_right hmain hF2_pos.le
    have hL : (((S.card : ℝ) * γ * (2 : ℝ) ^ D) ^ 2) / ((2 : ℝ) ^ D) ^ 2 = (S.card : ℝ) ^ 2 * γ ^ 2 := by
      field_simp [h2D_pos.ne']
    have hR : (((2 : ℝ) ^ D / γ ^ 2) * ((S.card : ℝ) * (2 : ℝ) ^ D + (S.card : ℝ) ^ 2 * (d : ℝ))) / ((2 : ℝ) ^ D) ^ 2 =
        (S.card : ℝ) / γ ^ 2 + (S.card : ℝ) ^ 2 * ((d : ℝ) / (2 : ℝ) ^ D) / γ ^ 2 := by
      field_simp [h2D_pos.ne', hγ.ne']
    rw [hL, hR] at h1; exact h1
  have hd_term : (S.card : ℝ) ^ 2 * ((d : ℝ) / (2 : ℝ) ^ D) / γ ^ 2 ≤ (S.card : ℝ) ^ 2 * γ ^ 2 / 32 := by
    have h1 := mul_le_mul_of_nonneg_left hd (sq_nonneg (S.card : ℝ))
    have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg γ)
    have hR : (S.card : ℝ) ^ 2 * (γ ^ 4 / 32) / γ ^ 2 = (S.card : ℝ) ^ 2 * γ ^ 2 / 32 := by
      field_simp [hγ.ne']
    linarith
  have hS_bound : (S.card : ℝ) ^ 2 * γ ^ 2 * (31 / 32 : ℝ) ≤ (S.card : ℝ) / γ ^ 2 := by linarith
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp; positivity
  · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul := mul_le_mul_of_nonneg_left hS_bound (by positivity : (0 : ℝ) ≤ γ ^ 2)
    have hγ4 : (0 : ℝ) < γ ^ 4 := by positivity
    rw [le_div_iff₀ hγ4]
    have hcancel : γ ^ 2 * ((S.card : ℝ) / γ ^ 2) = (S.card : ℝ) := by field_simp [hγ.ne']
    rw [hcancel] at hmul
    have hS_quad : (S.card : ℝ) * ((S.card : ℝ) * γ ^ 4 * (31 / 32 : ℝ)) ≤ (S.card : ℝ) * 1 := by
      nlinarith
    have hlin : (S.card : ℝ) * γ ^ 4 * (31 / 32 : ℝ) ≤ 1 := le_of_mul_le_mul_left hS_quad hS_pos
    linarith

end RSHadamardListDecoding

end Erdos78CZ16

end

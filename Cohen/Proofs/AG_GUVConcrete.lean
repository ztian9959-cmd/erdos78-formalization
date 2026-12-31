module

public import AG_GUVTower
public import Mod2y1_BinFieldIrred

@[expose] public section


/-!
# AG_GUVConcrete: Zero-Hypothesis Binary-Seed Concrete Outer Strong Extractor

Instantiates `AG_GUVTower.pv_guvTower_strongExt` over `F := BinField k_F` with the explicit
monic irreducible binomial `E := Mod2y1.binFieldBinomial k_F r` (degree `3^r`), eliminating ALL
abstract field, polynomial, equivalence, and `Real.sqrt` hypotheses:

- **Exact binary seed bit-width**: `d_seed = 2 * 3^k_F + 6 * 3^k₀` (`Fin (2 ^ d_seed)`).
- **Exact binary input bit-width**: `n_in = 2 * 3^(k_F + r)` (`Fin (2 ^ n_in)`).
- **Exact binary output bit-width**: any `W_out ≤ 18 * 3^(k₀ + T)` (`Fin (2 ^ W_out)`).
- **Zero-loss binary truncation**: `binTruncProj` preserves `univUniform` and TVD with 0 error.
- **`guvConcrete_hblk_of_exp_bounds`**: reduces the entire `∀ j ≤ T` `Real.sqrt` block condition
  to two purely `ℕ` linear inequalities.
- **`guvConcreteBinaryExt_clean`**: one-stop binary-seed concrete strong extractor ready for
  Codex's `Fin (w * p)` → binary seed conversion and `Mod2y38_Inputs` / `rs_rectangle39` merger.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section BinaryWrappers

/-- Explicit bit-slicing equivalence for a single tower block `TowerBlock k₀ T j`. -/
noncomputable def explicitTowerBlockEquiv (k₀ T j : ℕ) (hj : j ≤ T) :
    Fin (2 ^ (2 * 3 ^ (k₀ + T))) ≃ TowerBlock k₀ T j :=
  (finPow2Cast (by
    have hpow : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * 3 ^ (k₀ + T) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by rw [hpow]
      _ = 3 ^ (T - j) * (2 * 3 ^ (k₀ + j)) := by ring)).trans
    (finPow2BinFieldVecEquiv (k₀ + j) (3 ^ (T - j)))

/-- Explicit bit-slicing equivalence for `TowerInput k₀ T t` (zero `equivOfCardEq`). -/
noncomputable def explicitTowerInputEquiv (k₀ T : ℕ) :
    (t : ℕ) → (t ≤ T) → Fin (2 ^ (18 * (t + 1) * (2 * 3 ^ (k₀ + T)))) ≃ TowerInput k₀ T t
  | 0, h0 =>
      (finPow2Cast (by ring)).trans
        ((finPow2VecEquiv 18 (2 * 3 ^ (k₀ + T))).trans
          (Equiv.arrowCongr (Equiv.refl (Fin 18)) (explicitTowerBlockEquiv k₀ T 0 h0)))
  | t + 1, ht =>
      let eHead : Fin (2 ^ (18 * (2 * 3 ^ (k₀ + T)))) ≃ (Fin 18 → TowerBlock k₀ T (t + 1)) :=
        (finPow2VecEquiv 18 (2 * 3 ^ (k₀ + T))).trans
          (Equiv.arrowCongr (Equiv.refl (Fin 18)) (explicitTowerBlockEquiv k₀ T (t + 1) ht))
      let eTail := explicitTowerInputEquiv k₀ T t (Nat.le_of_succ_le ht)
      (finPow2Cast (by ring)).trans
        ((finPow2ProdEquiv (18 * (2 * 3 ^ (k₀ + T))) (18 * (t + 1) * (2 * 3 ^ (k₀ + T)))).trans
          (Equiv.prodCongr eHead eTail))

/-- Exact explicit bit-slicing equivalence between
`Fin (18 * (T + 1) * 3^(k₀ + T - k_F)) → BinField k_F` and `TowerInput k₀ T T`. -/
noncomputable def binTowerCardEquiv (k_F k₀ T : ℕ) (hkF : k_F ≤ k₀ + T) :
    (Fin (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) → BinField k_F) ≃ TowerInput k₀ T T :=
  (finPow2BinFieldVecEquiv k_F (18 * (T + 1) * 3 ^ (k₀ + T - k_F))).symm.trans
    ((finPow2Cast (by
        have hpow : 3 ^ (k₀ + T - k_F) * 3 ^ k_F = 3 ^ (k₀ + T) := by
          rw [← pow_add]; congr 1; omega
        calc 18 * (T + 1) * 3 ^ (k₀ + T - k_F) * (2 * 3 ^ k_F)
            = 18 * (T + 1) * (2 * (3 ^ (k₀ + T - k_F) * 3 ^ k_F)) := by ring
          _ = 18 * (T + 1) * (2 * 3 ^ (k₀ + T)) := by rw [hpow])).trans
      (explicitTowerInputEquiv k₀ T T le_rfl))

/-- Exact explicit binary seed equivalence: `Fin (2^(2 * 3^k_F + 6 * 3^k₀)) ≃ BinField k_F × BinFieldSeed k₀`. -/
noncomputable def binSeedEquiv (k_F k₀ : ℕ) :
    Fin (2 ^ (2 * 3 ^ k_F + 6 * 3 ^ k₀)) ≃ BinField k_F × BinFieldSeed k₀ :=
  (finPow2ProdEquiv (2 * 3 ^ k_F) (6 * 3 ^ k₀)).trans
    (Equiv.prodCongr (natToBinFieldEquiv k_F) (explicitBinFieldSeedEquiv k₀))

/-- Exact explicit binary input equivalence: `Fin (2^(2 * 3^(k_F + r))) ≃ (Fin (3^r) → BinField k_F)`. -/
noncomputable def binInputEquiv (k_F r : ℕ) :
    Fin (2 ^ (2 * 3 ^ (k_F + r))) ≃ (Fin (3 ^ r) → BinField k_F) :=
  (finPow2Cast (by rw [pow_add]; ring)).trans (finPow2BinFieldVecEquiv k_F (3 ^ r))

/-- Exact explicit binary output equivalence for `BinFieldSeed (k₀ + T + 1)`. -/
noncomputable def binOutputEquiv (k₀ T : ℕ) :
    BinFieldSeed (k₀ + T + 1) ≃ Fin (2 ^ (18 * 3 ^ (k₀ + T))) :=
  (explicitBinFieldSeedEquiv (k₀ + T + 1)).symm.trans (finPow2Cast (by rw [pow_succ]; ring))

/-- Binary truncation `Fin (2^W_full) → Fin (2^W_out)` taking low `W_out` bits (`x % 2^W_out`). -/
def binTruncProj (W_full W_out : ℕ) : Fin (2 ^ W_full) → Fin (2 ^ W_out) :=
  fun x => ⟨x.val % 2 ^ W_out, Nat.mod_lt _ (by positivity)⟩

/-- `binTruncProj W_full W_out` is balanced (exact fiber size `2^(W_full - W_out)`),
so it maps `univUniform` to `univUniform`. -/
lemma binTruncProj_map_univUniform (W_full W_out : ℕ) (hW : W_out ≤ W_full) :
    (FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out) =
      FinDist.univUniform := by
  have hprob : ∀ y : Fin (2 ^ W_out),
      ((FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out)).prob y =
      (FinDist.univUniform (α := Fin (2 ^ W_out))).prob y := by
    intro y
    unfold FinDist.map FinDist.univUniform; dsimp only
    have hpow_eq : 2 ^ W_full = 2 ^ W_out * 2 ^ (W_full - W_out) := by
      rw [← pow_add, Nat.add_sub_of_le hW]
    have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ W_full) => binTruncProj W_full W_out x = y)).card =
        2 ^ (W_full - W_out) := by
      have himg : Finset.univ.filter (fun x : Fin (2 ^ W_full) => binTruncProj W_full W_out x = y) =
          Finset.univ.image (fun q : Fin (2 ^ (W_full - W_out)) =>
            ⟨q.val * 2 ^ W_out + y.val, by
              have h1 : q.val + 1 ≤ 2 ^ (W_full - W_out) := q.isLt
              calc q.val * 2 ^ W_out + y.val
                  < q.val * 2 ^ W_out + 2 ^ W_out := Nat.add_lt_add_left y.isLt _
                _ = (q.val + 1) * 2 ^ W_out := by ring
                _ ≤ 2 ^ (W_full - W_out) * 2 ^ W_out := Nat.mul_le_mul_right _ h1
                _ = 2 ^ W_full := by rw [mul_comm, hpow_eq]⟩) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, binTruncProj]
        constructor
        · intro hmod
          have hmv : x.val % 2 ^ W_out = y.val := congrArg Fin.val hmod
          have hqlt : x.val / 2 ^ W_out < 2 ^ (W_full - W_out) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            rw [mul_comm, ← hpow_eq]; exact x.isLt
          refine ⟨⟨x.val / 2 ^ W_out, hqlt⟩, ?_⟩
          apply Fin.ext; dsimp only
          have hdm := Nat.div_add_mod x.val (2 ^ W_out)
          rw [hmv, mul_comm] at hdm; exact hdm
        · rintro ⟨q, rfl⟩
          apply Fin.ext; dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro q₁ q₂ hEq
        have hv : q₁.val * 2 ^ W_out + y.val = q₂.val * 2 ^ W_out + y.val := congrArg Fin.val hEq
        have hpos : 0 < 2 ^ W_out := by positivity
        have hmul : q₁.val * 2 ^ W_out = q₂.val * 2 ^ W_out := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hmul)
    rw [Finset.sum_const, hfilt, nsmul_eq_mul, Fintype.card_fin, Fintype.card_fin, hpow_eq]
    have h1 : ((2 ^ W_out : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 ^ (W_full - W_out) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]
  cases h1 : (FinDist.univUniform (α := Fin (2 ^ W_full))).map (binTruncProj W_full W_out)
  cases h2 : (FinDist.univUniform (α := Fin (2 ^ W_out)))
  congr; funext y; have := hprob y; rwa [h1, h2] at this

/-- Helper: transporting a strong extractor along seed/input equivalences and a balanced output
projection never increases TVD to `univUniform`. -/
private lemma strongExtDist_transport_trunc_tvd
    {S₁ S₂ X₁ X₂ Z₁ Z₂ : Type*}
    [Fintype S₁] [Nonempty S₁] [DecidableEq S₁]
    [Fintype S₂] [Nonempty S₂] [DecidableEq S₂]
    [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂]
    [Fintype Z₁] [Nonempty Z₁] [DecidableEq Z₁]
    [Fintype Z₂] [Nonempty Z₂] [DecidableEq Z₂]
    (eS : S₂ ≃ S₁) (eX : X₂ ≃ X₁) (proj : Z₁ → Z₂)
    (hproj_unif : (FinDist.univUniform (α := Z₁)).map proj = FinDist.univUniform)
    (B : Finset X₂) (hB : B.Nonempty)
    (ext : S₁ → X₁ → Z₁) :
    let B₁ : Finset X₁ := B.image eX
    have hB₁ : B₁.Nonempty := hB.image eX
    FinDist.tvd
      (strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x))))
      FinDist.univUniform ≤
    FinDist.tvd
      (strongExtDist (FinDist.uniform B₁ hB₁) ext)
      FinDist.univUniform := by
  intro B₁ hB₁
  let f : S₁ × Z₁ → S₂ × Z₂ := fun p => (eS.symm p.1, proj p.2)
  have hreal : (strongExtDist (FinDist.uniform B₁ hB₁) ext).map f =
      strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x))) := by
    have hprob : ∀ q : S₂ × Z₂,
        ((strongExtDist (FinDist.uniform B₁ hB₁) ext).map f).prob q =
        (strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x)))).prob q := by
      rintro ⟨s₂, z₂⟩
      unfold FinDist.map; dsimp only
      rw [strongExtDist_prob]
      have hfilt : Finset.univ.filter (fun p : S₁ × Z₁ => f p = (s₂, z₂)) =
          (Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).image (fun z₁ => (eS s₂, z₁)) := by
        ext ⟨s₁, z₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, hz⟩
          exact ⟨z₁, hz, by rw [← hs, eS.apply_symm_apply], rfl⟩
        · rintro ⟨z₁', hz', rfl, rfl⟩
          exact ⟨eS.symm_apply_apply s₂, hz'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      have hsum : ∑ z₁ ∈ Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂),
          (strongExtDist (FinDist.uniform B₁ hB₁) ext).prob (eS s₂, z₁) =
          (1 / (Fintype.card S₁ : ℝ)) *
            ∑ z₁ ∈ Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂),
              ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X₁ => ext (eS s₂) x₁ = z₁),
                (FinDist.uniform B₁ hB₁).prob x₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z₁ _ => strongExtDist_prob _ _ _ _)
      rw [hsum, Fintype.card_congr eS]
      congr 1
      rw [← Finset.sum_sigma (s := Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂))
        (t := fun z₁ => Finset.univ.filter (fun x₁ : X₁ => ext (eS s₂) x₁ = z₁))
        (f := fun p => (FinDist.uniform B₁ hB₁).prob p.2)]
      refine Finset.sum_bij (fun p _ => eX.symm p.2) ?_ ?_ ?_ ?_
      · intro ⟨z₁, x₁⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [eX.apply_symm_apply, hp.2, hp.1]
      · intro ⟨z₁, x₁⟩ hp₁ ⟨z₁', x₁'⟩ hp₂ hx
        dsimp only at hx
        have hx' : x₁ = x₁' := eX.symm.injective hx
        subst hx'
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hz' : z₁ = z₁' := hp₁.2.symm.trans hp₂.2
        subst hz'; rfl
      · intro x₂ hx₂
        rw [Finset.mem_filter] at hx₂
        refine ⟨⟨ext (eS s₂) (eX x₂), eX x₂⟩, ?_, eX.symm_apply_apply x₂⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx₂.2, trivial⟩
      · intro ⟨z₁, x₁⟩ _
        unfold FinDist.uniform; dsimp only [B₁]
        rw [Finset.card_image_of_injective _ eX.injective]
        by_cases hx : eX.symm x₁ ∈ B
        · have hx1 : x₁ ∈ B.image eX := Finset.mem_image.mpr ⟨eX.symm x₁, hx, eX.apply_symm_apply x₁⟩
          rw [if_pos hx1, if_pos hx]
        · have hx1 : x₁ ∉ B.image eX := by
            intro hmem
            obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_image.mp hmem
            exact hx (by rw [← hEq, eX.symm_apply_apply]; exact hx₂)
          rw [if_neg hx1, if_neg hx]
    cases h1 : (strongExtDist (FinDist.uniform B₁ hB₁) ext).map f
    cases h2 : strongExtDist (FinDist.uniform B hB) (fun s x => proj (ext (eS s) (eX x)))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  have hunif : (FinDist.univUniform (α := S₁ × Z₁)).map f = FinDist.univUniform := by
    have hprob : ∀ q : S₂ × Z₂,
        ((FinDist.univUniform (α := S₁ × Z₁)).map f).prob q =
        (FinDist.univUniform (α := S₂ × Z₂)).prob q := by
      rintro ⟨s₂, z₂⟩
      unfold FinDist.map FinDist.univUniform; dsimp only
      have hfilt : Finset.univ.filter (fun p : S₁ × Z₁ => f p = (s₂, z₂)) =
          (Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).image (fun z₁ => (eS s₂, z₁)) := by
        ext ⟨s₁, z₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, hz⟩
          exact ⟨z₁, hz, by rw [← hs, eS.apply_symm_apply], rfl⟩
        · rintro ⟨z₁', hz', rfl, rfl⟩
          exact ⟨eS.symm_apply_apply s₂, hz'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.sum_const, nsmul_eq_mul]
      have hfib : ((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
          (1 / (Fintype.card Z₁ : ℝ)) = 1 / (Fintype.card Z₂ : ℝ) := by
        have h := congrArg (fun d => d.prob z₂) hproj_unif
        unfold FinDist.map FinDist.univUniform at h; dsimp only at h
        rw [Finset.sum_const, nsmul_eq_mul] at h
        exact h
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr eS.symm]
      have hcS : (Fintype.card S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcZ1 : (Fintype.card Z₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcZ2 : (Fintype.card Z₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      push_cast
      calc ((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
            (1 / ((Fintype.card S₂ : ℝ) * (Fintype.card Z₁ : ℝ)))
          = (1 / (Fintype.card S₂ : ℝ)) *
              (((Finset.univ.filter (fun z₁ : Z₁ => proj z₁ = z₂)).card : ℝ) *
                (1 / (Fintype.card Z₁ : ℝ))) := by ring
        _ = (1 / (Fintype.card S₂ : ℝ)) * (1 / (Fintype.card Z₂ : ℝ)) := by rw [hfib]
        _ = 1 / ((Fintype.card S₂ : ℝ) * (Fintype.card Z₂ : ℝ)) := by field_simp [hcS, hcZ2]
    cases h1 : (FinDist.univUniform (α := S₁ × Z₁)).map f
    cases h2 : (FinDist.univUniform (α := S₂ × Z₂))
    congr; funext q; have := hprob q; rwa [h1, h2] at this
  rw [← hreal, ← hunif]
  exact tvd_map_le _ _ f

end BinaryWrappers

section ConcreteBinaryExtractor

/-- **100% Concrete Binary-Seed Outer Strong Seeded Extractor**:
- Exact binary seed bit-width: `2 * 3^k_F + 6 * 3^k₀`
- Exact binary input bit-width: `2 * 3^(k_F + r)`
- Exact binary output bit-width: `W_out` (for any `W_out ≤ 18 * 3^(k₀ + T)`)
Instantiates `Mod2n` over `F = BinField k_F` with `E = binFieldBinomial k_F r`,
`h = 2^(2 * 3^k_F - gap)`, `m = 18 * (T + 1) * 3^(k₀ + T - k_F)`, composed with `guvTowerExt k₀ T T`
and truncated to `W_out` bits via `binTruncProj`. -/
noncomputable def guvConcreteBinaryExt (k_F r k₀ T gap W_out : ℕ) (hkF : k_F ≤ k₀ + T) :
    Fin (2 ^ (2 * 3 ^ k_F + 6 * 3 ^ k₀)) →
    Fin (2 ^ (2 * 3 ^ (k_F + r))) →
    Fin (2 ^ W_out) :=
  let m := 18 * (T + 1) * 3 ^ (k₀ + T - k_F)
  let h := 2 ^ (2 * 3 ^ k_F - gap)
  let E := binFieldBinomial k_F r
  let toPoly : (Fin (3 ^ r) → BinField k_F) → Polynomial (BinField k_F) :=
    fun coeff => ∑ j : Fin (3 ^ r), Polynomial.C (coeff j) * Polynomial.X ^ j.val
  let eY := binTowerCardEquiv k_F k₀ T hkF
  let rawExt : (BinField k_F × BinFieldSeed k₀) → (Fin (3 ^ r) → BinField k_F) →
      BinFieldSeed (k₀ + T + 1) :=
    fun s x => guvTowerExt k₀ T T s.2 (eY (pvEval E h m (toPoly x) s.1).2)
  fun s x =>
    binTruncProj (18 * 3 ^ (k₀ + T)) W_out
      (binOutputEquiv k₀ T (rawExt (binSeedEquiv k_F k₀ s) (binInputEquiv k_F r x)))

/-- **Purely `ℕ`-Exponent Sufficient Condition for the `∀ j ≤ T` `Real.sqrt` Block Hypothesis**:
Two elementary linear `ℕ` inequalities imply `hblk` for ALL `j ≤ T` simultaneously! -/
theorem guvConcrete_hblk_of_exp_bounds
    (k_F k₀ T gap e_pv e_split e_step e_blk : ℕ)
    (hgap : gap ≤ 2 * 3 ^ k_F)
    (h_ent : 2 * 3 ^ k_F + (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) * gap +
      e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T))
    (h_deg : 2 * T + 2 * e_blk ≤ 3 ^ k₀) :
    let m := 18 * (T + 1) * 3 ^ (k₀ + T - k_F)
    let h := 2 ^ (2 * 3 ^ k_F - gap)
    ∀ j ≤ T,
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
          (((Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
              (((1 * h ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_pv))) /
              (((1 : ℝ) / (2 : ℝ) ^ e_split) ^ T * ((1 : ℝ) / (2 : ℝ) ^ e_step) *
                (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) +
            ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) ≤
        (1 : ℝ) / (2 : ℝ) ^ e_blk := by
  intro m h j hj
  -- Term 1: `2^(3^(k₀+j)) * P_max ≤ 2^(-2*e_blk)`
  have hcardF : (Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) =
      (2 : ℝ) ^ (2 * 3 ^ k_F + m * (2 * 3 ^ k_F)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, binField_card, ← pow_mul, ← pow_add]
    push_cast; congr 1; ring
  have hhm : ((1 * h ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m * (2 * 3 ^ k_F - gap)) := by
    rw [one_mul]; dsimp only [h]; rw [← pow_mul]; push_cast; congr 1; ring
  have hcard_div : (Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
      ((1 * h ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ k_F + m * gap) := by
    rw [hcardF, hhm]
    have hexp : 2 * 3 ^ k_F + m * (2 * 3 ^ k_F) =
        (2 * 3 ^ k_F + m * gap) + m * (2 * 3 ^ k_F - gap) := by
      have hsub : gap + (2 * 3 ^ k_F - gap) = 2 * 3 ^ k_F := Nat.add_sub_of_le hgap
      calc 2 * 3 ^ k_F + m * (2 * 3 ^ k_F)
          = 2 * 3 ^ k_F + m * (gap + (2 * 3 ^ k_F - gap)) := by rw [hsub]
        _ = (2 * 3 ^ k_F + m * gap) + m * (2 * 3 ^ k_F - gap) := by ring
    rw [hexp, pow_add]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m * (2 * 3 ^ k_F - gap)) := by positivity
    field_simp [hpos.ne']
  have hterm1 : (2 : ℝ) ^ (3 ^ (k₀ + j)) *
      (((Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
          (((1 * h ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_pv))) /
          (((1 : ℝ) / (2 : ℝ) ^ e_split) ^ T * ((1 : ℝ) / (2 : ℝ) ^ e_step) *
            (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)))) ≤
      (1 : ℝ) / (2 : ℝ) ^ (2 * e_blk) := by
    have hsimp : (2 : ℝ) ^ (3 ^ (k₀ + j)) *
        (((Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
            (((1 * h ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_pv))) /
            (((1 : ℝ) / (2 : ℝ) ^ e_split) ^ T * ((1 : ℝ) / (2 : ℝ) ^ e_step) *
              (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)))) =
        (2 : ℝ) ^ (3 ^ (k₀ + j) + (2 * 3 ^ k_F + m * gap) + e_pv + T * e_split + e_step) /
          (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by
      have hdiv_eq : (Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
          (((1 * h ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_pv)) =
          (2 : ℝ) ^ (2 * 3 ^ k_F + m * gap) * (2 : ℝ) ^ e_pv := by
        rw [← div_div, hcard_div, div_div_eq_mul_div, div_one]
      rw [hdiv_eq, one_div_pow, ← pow_mul]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (e_split * T) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ e_step := by positivity
      have h3 : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ (k₀ + T)) := by positivity
      rw [show e_split * T = T * e_split by ring]
      field_simp [h1.ne', h2.ne', h3.ne']
      simp only [← pow_add]
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    have hpow_j : 3 ^ (k₀ + j) ≤ 3 ^ (k₀ + T) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp_le : 3 ^ (k₀ + j) + (2 * 3 ^ k_F + m * gap) + e_pv + T * e_split + e_step + 2 * e_blk ≤
        2 * 3 ^ (k₀ + T) := by dsimp only [m]; omega
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  -- Term 2: `2^(3^(k₀+j)) * (3^(T - j) - 1) / 2^(2 * 3^(k₀+j)) ≤ 1 / 2^(2 * e_blk)`
  have hterm2 : (2 : ℝ) ^ (3 ^ (k₀ + j)) *
      (((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j))) ≤
      (1 : ℝ) / (2 : ℝ) ^ (2 * e_blk) := by
    have h3_le : ((3 ^ (T - j) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * T) := by
      have hnat : 3 ^ (T - j) - 1 ≤ 2 ^ (2 * T) := by
        calc 3 ^ (T - j) - 1 ≤ 3 ^ (T - j) := Nat.sub_le _ _
          _ ≤ 3 ^ T := Nat.pow_le_pow_right (by decide) (Nat.sub_le T j)
          _ ≤ 4 ^ T := Nat.pow_le_pow_left (by decide) T
          _ = 2 ^ (2 * T) := by rw [pow_mul]; norm_num
      exact_mod_cast hnat
    have h2pow : (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)) = (2 : ℝ) ^ (3 ^ (k₀ + j)) * (2 : ℝ) ^ (3 ^ (k₀ + j)) := by
      rw [← pow_add]; congr 1; ring
    rw [h2pow]
    have hpj : (0 : ℝ) < (2 : ℝ) ^ (3 ^ (k₀ + j)) := by positivity
    have hsimp2 : (2 : ℝ) ^ (3 ^ (k₀ + j)) *
        (((3 ^ (T - j) - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (3 ^ (k₀ + j)) * (2 : ℝ) ^ (3 ^ (k₀ + j)))) =
        ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (3 ^ (k₀ + j)) := by
      field_simp [hpj.ne']
    rw [hsimp2, div_le_div_iff₀ hpj (by positivity), one_mul]
    have hkj : 3 ^ k₀ ≤ 3 ^ (k₀ + j) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right k₀ j)
    calc ((3 ^ (T - j) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * e_blk)
        ≤ (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (2 * e_blk) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (2 : ℝ) ^ (2 * T + 2 * e_blk) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (3 ^ (k₀ + j)) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  -- Combine: `(1/2) * √(2^(-2*e_blk) + 2^(-2*e_blk)) ≤ 2^(-e_blk)`
  have hsum : (2 : ℝ) ^ (3 ^ (k₀ + j)) *
      (((Fintype.card (BinField k_F × (Fin m → BinField k_F)) : ℝ) /
          (((1 * h ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_pv))) /
          (((1 : ℝ) / (2 : ℝ) ^ e_split) ^ T * ((1 : ℝ) / (2 : ℝ) ^ e_step) *
            (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) +
        ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j))) ≤
      4 * ((1 : ℝ) / (2 : ℝ) ^ e_blk) ^ 2 := by
    rw [mul_add]
    have hsq : ((1 : ℝ) / (2 : ℝ) ^ e_blk) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (2 * e_blk) := by
      rw [one_div_pow, ← pow_mul, mul_comm]
    rw [hsq]
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * e_blk) := by positivity
    linarith
  calc (1 / 2 : ℝ) * Real.sqrt _
      ≤ (1 / 2 : ℝ) * Real.sqrt (4 * ((1 : ℝ) / (2 : ℝ) ^ e_blk) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)
    _ = (1 / 2 : ℝ) * (2 * ((1 : ℝ) / (2 : ℝ) ^ e_blk)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
    _ = (1 : ℝ) / (2 : ℝ) ^ e_blk := by ring

/-- **One-Stop Zero-Hypothesis Binary-Seed Concrete Outer Strong Extractor**:
Given ANY integer parameters `(k_F, r, k₀, T, gap, W_out, e_coll, e_pv, e_split, e_step, e_blk)`
satisfying just the 5 elementary `ℕ` inequalities:
1. `hkF : k_F ≤ k₀ + T`
2. `hgap : gap ≤ 2 * 3 ^ k_F`
3. `hW : W_out ≤ 18 * 3 ^ (k₀ + T)`
4. `h_ent : 2 * 3 ^ k_F + m * gap + e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T)`
5. `h_deg : 2 * T + 2 * e_blk ≤ 3 ^ k₀`

for EVERY nonempty subset `B : Finset (Fin (2 ^ (2 * 3 ^ (k_F + r))))` with
`2 ^ (m * (2 * 3 ^ k_F - gap) + e_coll) ≤ B.card`, the concrete binary-seed extractor
`guvConcreteBinaryExt k_F r k₀ T gap W_out hkF` achieves:
  `tvd (strongExtDist (FinDist.uniform B hB) (guvConcreteBinaryExt ...)) univUniform ≤`
  `2 * (1/2^e_coll + 1/2^(2*3^k_F) + (m * 3^r)/2^gap) + 1/2^e_pv + T/2^e_split + 18*(T+1)*(1/2^e_step + 1/2^e_blk)`. -/
theorem guvConcreteBinaryExt_clean
    (k_F r k₀ T gap W_out e_coll e_pv e_split e_step e_blk : ℕ)
    (hkF : k_F ≤ k₀ + T) (hgap : gap ≤ 2 * 3 ^ k_F) (hW : W_out ≤ 18 * 3 ^ (k₀ + T))
    (h_ent : 2 * 3 ^ k_F + (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) * gap +
      e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T))
    (h_deg : 2 * T + 2 * e_blk ≤ 3 ^ k₀)
    (B : Finset (Fin (2 ^ (2 * 3 ^ (k_F + r))))) (hB : B.Nonempty)
    (hB_card : 2 ^ ((18 * (T + 1) * 3 ^ (k₀ + T - k_F)) * (2 * 3 ^ k_F - gap) + e_coll) ≤ B.card) :
    let m := 18 * (T + 1) * 3 ^ (k₀ + T - k_F)
    FinDist.tvd
      (strongExtDist (FinDist.uniform B hB) (guvConcreteBinaryExt k_F r k₀ T gap W_out hkF))
      FinDist.univUniform ≤
      2 * ((1 : ℝ) / (2 : ℝ) ^ e_coll + (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) +
            ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap) +
        (1 : ℝ) / (2 : ℝ) ^ e_pv + (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) +
        (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk) := by
  intro m
  let h := 2 ^ (2 * 3 ^ k_F - gap)
  let t_hit := 1 + m * h * 3 ^ r
  let E := binFieldBinomial k_F r
  let toPoly : (Fin (3 ^ r) → BinField k_F) → Polynomial (BinField k_F) :=
    fun coeff => ∑ j : Fin (3 ^ r), Polynomial.C (coeff j) * Polynomial.X ^ j.val
  let eY := binTowerCardEquiv k_F k₀ T hkF
  let rawExt : (BinField k_F × BinFieldSeed k₀) → (Fin (3 ^ r) → BinField k_F) →
      BinFieldSeed (k₀ + T + 1) :=
    fun s x => guvTowerExt k₀ T T s.2 (eY (pvEval E h m (toPoly x) s.1).2)
  let proj : BinFieldSeed (k₀ + T + 1) → Fin (2 ^ W_out) :=
    fun z => binTruncProj (18 * 3 ^ (k₀ + T)) W_out (binOutputEquiv k₀ T z)
  have hproj_unif : (FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map proj =
      FinDist.univUniform := by
    have h1 : (FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T) =
        FinDist.univUniform := by
      have hprob : ∀ y : Fin (2 ^ (18 * 3 ^ (k₀ + T))),
          ((FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T)).prob y =
          (FinDist.univUniform (α := Fin (2 ^ (18 * 3 ^ (k₀ + T))))).prob y := by
        intro y
        unfold FinDist.map FinDist.univUniform; dsimp only
        have hfilt : Finset.univ.filter (fun z => binOutputEquiv k₀ T z = y) =
            {(binOutputEquiv k₀ T).symm y} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun heq => by rw [← heq, Equiv.symm_apply_apply],
            fun heq => by rw [heq, Equiv.apply_symm_apply]⟩
        rw [hfilt, Finset.sum_singleton, Fintype.card_congr (binOutputEquiv k₀ T)]
      cases ha : (FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T)
      cases hb : (FinDist.univUniform (α := Fin (2 ^ (18 * 3 ^ (k₀ + T)))))
      congr; funext y; have := hprob y; rwa [ha, hb] at this
    have hcomp_map : (FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map proj =
        ((FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T)).map
          (binTruncProj (18 * 3 ^ (k₀ + T)) W_out) := by
      have hprob : ∀ y : Fin (2 ^ W_out),
          ((FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map proj).prob y =
          (((FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T)).map
            (binTruncProj (18 * 3 ^ (k₀ + T)) W_out)).prob y := by
        intro y
        unfold FinDist.map; dsimp only [proj]
        conv_rhs =>
          rw [Finset.sum_congr rfl (fun a _ => by
            have hfilt : Finset.univ.filter (fun z => binOutputEquiv k₀ T z = a) =
                {(binOutputEquiv k₀ T).symm a} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun heq => by rw [← heq, Equiv.symm_apply_apply],
                fun heq => by rw [heq, Equiv.apply_symm_apply]⟩
            rw [hfilt, Finset.sum_singleton])]
        refine Finset.sum_bij (fun z _ => binOutputEquiv k₀ T z) ?_ ?_ ?_ ?_
        · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨Finset.mem_univ _, hz.2⟩
        · intro _ _ _ _ heq; exact (binOutputEquiv k₀ T).injective heq
        · intro a ha
          rw [Finset.mem_filter] at ha
          refine ⟨(binOutputEquiv k₀ T).symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Equiv.apply_symm_apply _ _⟩
          rw [Equiv.apply_symm_apply]; exact ha.2
        · intro z _; rw [Equiv.symm_apply_apply]
      cases ha : (FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map proj
      cases hb : ((FinDist.univUniform (α := BinFieldSeed (k₀ + T + 1))).map (binOutputEquiv k₀ T)).map
          (binTruncProj (18 * 3 ^ (k₀ + T)) W_out)
      congr; funext y; have := hprob y; rwa [ha, hb] at this
    rw [hcomp_map, h1]
    exact binTruncProj_map_univUniform (18 * 3 ^ (k₀ + T)) W_out hW
  have htr := strongExtDist_transport_trunc_tvd (binSeedEquiv k_F k₀) (binInputEquiv k_F r)
    proj hproj_unif B hB rawExt
  let B₁ : Finset (Fin (3 ^ r) → BinField k_F) := B.image (binInputEquiv k_F r)
  have hB₁ : B₁.Nonempty := hB.image _
  have hB₁_card : B₁.card = B.card := Finset.card_image_of_injective _ (binInputEquiv k_F r).injective
  have hK_card : 1 * h ^ m ≤ Fintype.card (BinField k_F × (Fin m → BinField k_F)) := by
    rw [one_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, binField_card]
    have hh_le : h ≤ 2 ^ (2 * 3 ^ k_F) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc h ^ m ≤ (2 ^ (2 * 3 ^ k_F)) ^ m := Nat.pow_le_pow_left hh_le m
      _ ≤ 2 ^ (2 * 3 ^ k_F) * (2 ^ (2 * 3 ^ k_F)) ^ m :=
          Nat.le_mul_of_pos_left _ (by positivity)
  have ht_le : 1 + m * (h - 1) * 3 ^ r ≤ t_hit := by
    dsimp only [t_hit]
    have : m * (h - 1) * 3 ^ r ≤ m * h * 3 ^ r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    omega
  have h1_le_3r : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  have hδs_le : (1 : ℝ) / (2 : ℝ) ^ e_split ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpv := pv_guvTower_strongExt (n₀ := 3 ^ r) (D := 1) (m := m) (h := h) (t_hit := t_hit)
    (k₀ := k₀) (T := T) E (binFieldBinomial_monic k_F r) (binFieldBinomial_irreducible k_F r)
    (binFieldBinomial_natDegree k_F r) (by decide) h1_le_3r (by positivity) ht_le hK_card
    eY B₁ hB₁
    ((1 : ℝ) / (2 : ℝ) ^ e_pv) ((1 : ℝ) / (2 : ℝ) ^ e_split)
    ((1 : ℝ) / (2 : ℝ) ^ e_step) ((1 : ℝ) / (2 : ℝ) ^ e_blk)
    (by positivity) (by positivity) hδs_le (by positivity) (by positivity)
    (guvConcrete_hblk_of_exp_bounds k_F k₀ T gap e_pv e_split e_step e_blk hgap h_ent h_deg)
  -- Bound `h^m / B₁.card ≤ 1 / 2^e_coll` and `t_hit / |F| ≤ 1 / 2^(2*3^k_F) + (m*3^r) / 2^gap`
  have hcoll : ((h ^ m : ℕ) : ℝ) / (B₁.card : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ e_coll := by
    rw [hB₁_card, div_le_div_iff₀ (Nat.cast_pos.mpr hB.card_pos) (by positivity), one_mul]
    have hhm_nat : h ^ m = 2 ^ (m * (2 * 3 ^ k_F - gap)) := by
      dsimp only [h]; rw [← pow_mul, mul_comm]
    rw [hhm_nat]
    have hnat : 2 ^ (m * (2 * 3 ^ k_F - gap)) * 2 ^ e_coll ≤ B.card := by
      rw [← pow_add]; exact hB_card
    exact_mod_cast hnat
  have hhit : (t_hit : ℝ) / (Fintype.card (BinField k_F) : ℝ) ≤
      (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) + ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap := by
    rw [binField_card]
    dsimp only [t_hit, h]
    push_cast
    rw [add_div]
    refine add_le_add (le_refl _) ?_
    have hexp : 2 * 3 ^ k_F = gap + (2 * 3 ^ k_F - gap) := (Nat.add_sub_of_le hgap).symm
    have hden : (2 : ℝ) ^ (2 * 3 ^ k_F) = (2 : ℝ) ^ gap * (2 : ℝ) ^ (2 * 3 ^ k_F - gap) := by
      rw [← pow_add, ← hexp]
    rw [hden]
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ gap := by positivity
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ k_F - gap) := by positivity
    have heq : ((m : ℝ) * (2 : ℝ) ^ (2 * 3 ^ k_F - gap) * (3 : ℝ) ^ r) /
        ((2 : ℝ) ^ gap * (2 : ℝ) ^ (2 * 3 ^ k_F - gap)) =
        ((m : ℝ) * (3 : ℝ) ^ r) / (2 : ℝ) ^ gap := by
      field_simp [hp1.ne', hp2.ne']
    exact le_of_eq heq
  have hmain : FinDist.tvd
      (strongExtDist (FinDist.uniform B hB) (guvConcreteBinaryExt k_F r k₀ T gap W_out hkF))
      FinDist.univUniform ≤
      2 * (((h ^ m : ℕ) : ℝ) / (B₁.card : ℝ) + (t_hit : ℝ) / (Fintype.card (BinField k_F) : ℝ)) +
        (1 : ℝ) / (2 : ℝ) ^ e_pv +
        ((T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) +
          (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk)) :=
    htr.trans hpv
  linarith

end ConcreteBinaryExtractor

end Erdos78CZ16

end

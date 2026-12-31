module

public import AG_SmallBadSamplers

@[expose] public section


/-!
# AG_PVSampleBridge: Explicit PV-to-`sample` Bridge & Repackaged Condenser-to-`sample` Interface

Completes the Route I (`L = 6 dx`, `Mod2y28_ScaledPoint`) sparse-bad-set sampler analysis:
1. `pv_condenser_sample_of_small_beta`:
   Proves that `Mod2i.pv_condenser_good_y_exists` / `AG_OuterSampler.pv_condenser_good_y_inj_exists`
   directly satisfies Codex's `Mod2y28_ScaledPoint` `sample` interface (injective on `I`,
   `M - bad ≤ I.card`, avoiding every `Bad : Finset Y` of density `≤ β`) via any re-indexing
   `eF : Fin M ≃ F` and packing `pack : F × (Fin m → F) ≃ Y`, whenever:
   - `β * |F|^(m + 1) < D * h^m` (small-`β` / rate condition),
   - `h^m < S.card` (min-entropy condition), and
   - `D + m * (h - 1) * n₀ ≤ bad + 1` (hit-budget condition).
   Together with `AG_SmallBadSamplers.pv_condenser_rate_conflict`, this pins down the EXACT
   necessary and sufficient threshold for single-shot PV: `log₂(1/β)` must exceed
   `(1 - log₂ h / log₂ |F|) * log₂ |Y|`, which fails at Codex's `log₂ |Y| = n^40`,
   `log₂(1/β) = ⌊n/65536⌋`.
2. `condenser_sample_equiv`:
   Mirrors `Mod2y25_Tagged.tagged_sample_equiv` for condensers: given `pack : Fin M × Payload ≃ Y`
   and a condenser `Ext : Fin M → Z → Payload` whose `(r, Ext r y)` distribution on
   `Fin M × Payload` is `ε_cond`-close to min-entropy `k_out`, directly produces Codex's
   `sample` interface whenever `M * (β * (|Y| * 2^(-k_out)) + ε_cond) < bad + 1`.
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

/-! ## Section 1: Explicit PV Condenser → Codex `sample` Interface -/

section PVSample

/-- **Explicit PV-to-`sample` Bridge**:
Given any field `F` with `eF : Fin M ≃ F`, irreducible monic `E : Polynomial F` of degree `n₀`,
packing `pack : F × (Fin m → F) ≃ Y`, and source `S : Finset (Fin n₀ → F)` with `h^m < S.card`:
if `β * |F|^(m + 1) < D * h^m` and `D + m * (h - 1) * n₀ ≤ bad + 1`, then the explicit
Parvaresh–Vardy sampler `samp y r := pack (pvEval E h m (toPoly y) (eF r))` satisfies Codex's
exact `sample` interface (`Mod2y28_ScaledPoint`) for EVERY `Bad : Finset Y` of density `≤ β`! -/
theorem pv_condenser_sample_of_small_beta
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    {M n₀ D m h bad : ℕ}
    (eF : Fin M ≃ F) (pack : F × (Fin m → F) ≃ Y)
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ bad + 1)
    (S : Finset (Fin n₀ → F)) (hS : h ^ m < S.card)
    (β : ℝ)
    (hbeta : β * ((Fintype.card F : ℝ) ^ (m + 1)) < ((D * h ^ m : ℕ) : ℝ)) :
    let samp : (Fin n₀ → F) → Fin M → Y :=
      fun y r => pack (pvEval E h m (∑ j : Fin n₀, Polynomial.C (y j) * Polynomial.X ^ j.val) (eF r))
    ∀ Bad : Finset Y, (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β →
      ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
        M - bad ≤ I.card ∧
        Set.InjOn (samp y₀) (I : Set (Fin M)) ∧
        ∀ r ∈ I, samp y₀ r ∉ Bad := by
  intro samp Bad hdens
  let BadPV : Finset (F × (Fin m → F)) := Bad.image pack.symm
  have hY_card : Fintype.card Y = Fintype.card F ^ (m + 1) := by
    rw [← Fintype.card_congr pack, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      pow_succ', mul_comm]
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    rw [hY_card]
    have hF_pos : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast pow_pos hF_pos (m + 1)
  have hBadPV_card : BadPV.card < D * h ^ m := by
    have heq : BadPV.card = Bad.card :=
      Finset.card_image_of_injective Bad pack.symm.injective
    have hle : (Bad.card : ℝ) ≤ β * (Fintype.card Y : ℝ) := (div_le_iff₀ hY_pos).mp hdens
    rw [hY_card, Nat.cast_pow] at hle
    have hlt : (BadPV.card : ℝ) < ((D * h ^ m : ℕ) : ℝ) := by
      rw [heq]
      exact lt_of_le_of_lt hle hbeta
    exact_mod_cast hlt
  obtain ⟨y₀, hy₀S, I, hIgood, hIinj, hIbad⟩ :=
    pv_condenser_good_y_inj_exists eF E hE_monic hE_irred hE_deg hD hDn hh ht BadPV hBadPV_card S hS
  refine ⟨y₀, hy₀S, I, ?_, ?_, ?_⟩
  · have hsdiff : (Finset.univ \ I).card = M - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hIleM : I.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ I
    omega
  · intro r₁ hr₁ r₂ hr₂ hEq
    exact hIinj hr₁ hr₂ (pack.injective hEq)
  · intro r hr hmem
    exact hIgood r hr (Finset.mem_image.mpr ⟨_, hmem, pack.symm_apply_apply _⟩)

end PVSample

/-! ## Section 2: Repackaged Condenser-to-`sample` Interface (Drop-in for `Mod2y28`) -/

section CondenserEquiv

/-- **Repackaged Condenser-to-`sample` Bridge**:
Mirrors `Mod2y25_Tagged.tagged_sample_equiv` without requiring strong-extractor TVD (`Δ = 0`).
Given `pack : Fin M × Payload ≃ Y` and `Ext : Fin M → Z → Payload` such that
`strongExtDist (uniform S) Ext` on `Fin M × Payload` is `ε_cond`-close in TVD to a distribution
with min-entropy `≥ k_out`, directly yields Codex's `sample` interface whenever
`M * (β * (|Y| * 2^(-k_out)) + ε_cond) < bad + 1`. -/
theorem condenser_sample_equiv {M bad : ℕ} [NeZero M]
    {Z Payload Y : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    [Fintype Y] [DecidableEq Y]
    (S : Finset Z) (hS : S.Nonempty)
    (Ext : Fin M → Z → Payload) (pack : Fin M × Payload ≃ Y)
    (k_out ε_cond β : ℝ)
    (hcond : ∃ ρ' : FinDist (Fin M × Payload),
      (∀ p : Fin M × Payload, ρ'.prob p ≤ (2 : ℝ) ^ (-k_out)) ∧
      FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) ρ' ≤ ε_cond)
    (hbudget : (M : ℝ) * (β * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (-k_out)) + ε_cond) < (bad : ℝ) + 1)
    (Bad : Finset Y) (hdens : (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β) :
    ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
      M - bad ≤ I.card ∧
      Set.InjOn (fun r => pack (r, Ext r y₀)) (I : Set (Fin M)) ∧
      ∀ r ∈ I, pack (r, Ext r y₀) ∉ Bad := by
  let BadP : Finset (Fin M × Payload) := Bad.image pack.symm
  have hcardY : Fintype.card Y = Fintype.card (Fin M × Payload) :=
    (Fintype.card_congr pack).symm
  have hdensP : (BadP.card : ℝ) / (Fintype.card (Fin M × Payload) : ℝ) ≤ β := by
    unfold BadP
    rw [Finset.card_image_of_injective _ pack.symm.injective, ← hcardY]
    exact hdens
  have hbudgetP :
      (M : ℝ) * (β * ((Fintype.card (Fin M × Payload) : ℝ) * (2 : ℝ) ^ (-k_out)) + ε_cond) <
        (bad : ℝ) + 1 := by
    rwa [← hcardY]
  have hinj : ∀ y ∈ S, Function.Injective (fun r : Fin M => (r, Ext r y)) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  obtain ⟨y₀, hy₀S, I, hIcard, hIinj, hIavoid⟩ :=
    condenser_small_bad_sample_exists S hS (fun y r => (r, Ext r y)) hinj
      k_out ε_cond β hcond hbudgetP BadP hdensP
  refine ⟨y₀, hy₀S, I, hIcard, fun r₁ hr₁ r₂ hr₂ hEq => hIinj hr₁ hr₂ (pack.injective hEq), ?_⟩
  intro r hr hmem
  exact hIavoid r hr (Finset.mem_image.mpr ⟨_, hmem, pack.symm_apply_apply _⟩)

end CondenserEquiv

end Erdos78CZ16

end

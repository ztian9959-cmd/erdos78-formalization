module

public import AG_PVSampleBridge

@[expose] public section


/-!
# AG_CondenserBounds: Quantitative Necessary Conditions & Reachable Range for Round 17 (Decoupled `K_ext`)

Directly answers `CODEX_COORDINATION.md` Round 17 ("允许提高外部源最小熵 K_ext，保持输出 n^40、
种子 12 dx，允许增大 L 的固定倍数，确认是否能给出显式构造或新的定量必要条件，写明实际可达范围"):

1. **`pv_condenser_gap_lower_bound`**:
   Proves that for `pv_lossless_condenser_tvd` (`Mod2n_GUV_FullExtractor`) targeting
   `Mod2y32_Condenser` (`|Y| = |F|^(m+1) = 2^W`, `bad^4 ≤ |F|`, `t_hit = D + m*(h-1)*n₀ ≤ bad`,
   output min-entropy `≥ W - Δ`), we MUST have:
     `3 * W ≤ 4 * Δ + 4 * m`!
   This lower bound is **completely independent of `K_ext`** (even `K_ext = n^80` or `n^C`) and
   holds for **every constant multiple `L = c * dx`**. At `W = n^40` and `Δ ≤ ⌊n/65536⌋`, it
   gives an immediate conflict by a factor of `> 3 * n^39`.
2. **`pv_condenser_reachable_range`**:
   Matching **positive** theorem: whenever `2 * h^m / |S| ≤ bad / |F|` and `2 * t_hit ≤ bad`
   and `2^(W - Δ) ≤ D * h^m` (reachable precisely when `W = O(b) = O(n/65536)`), `pvEval`
   explicitly satisfies `Mod2y32_Condenser`'s `hcond` hypothesis and hence `sample`!
3. **`kwise_poly_bitwidth_conflict`**:
   Proves that for any `k`-wise independent polynomial over `Y` (`W` bits per coefficient,
   so `k * W ≤ n_ext`) targeting `k * b ≥ n_ext - K_ext`, one must have
     `n_ext * b ≥ (n_ext - K_ext) * W`.
   Hence whenever `2 * K_ext ≤ n_ext` (true for EVERY polynomial `K_ext = n^C` against
   `n_ext = (n^7/64)·2^dx`), this forces `W ≤ 2 * b` (again `O(n/65536)`, not `n^40`).
-/

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

/-! ## Section 1: Exact Entropy-Gap Lower Bound for PV Condenser (Independent of `K_ext`) -/

section PVGapLowerBound

/-- **Exact Quantitative Necessary Condition for PV Condenser in `affinePart` Regime**:
If `F_card ^ (m + 1) = 2 ^ W`, `bad ^ 4 ≤ F_card` (as in `affinePart`, where `F_card = 2^(2L)`
and `bad = 2^(L/2 - 1)`), `D + m * (h - 1) * n₀ ≤ bad` (needed for `t_hit / |F| ≤ bad / |F|`),
and `2 ^ (W - Δ) ≤ D * h ^ m` (needed for output min-entropy `≥ W - Δ`), then:
  `3 * W ≤ 4 * Δ + 4 * m`.
Completely independent of the external source min-entropy `K_ext`! -/
theorem pv_condenser_gap_lower_bound {F_card n₀ D m h bad W Δ : ℕ}
    (hY : F_card ^ (m + 1) = 2 ^ W)
    (hbad4 : bad ^ 4 ≤ F_card)
    (hm : 1 ≤ m) (hD : 0 < D) (hh : 1 ≤ h) (hn₀ : 1 ≤ n₀) (hΔ : Δ ≤ W)
    (ht : D + m * (h - 1) * n₀ ≤ bad)
    (hent : 2 ^ (W - Δ) ≤ D * h ^ m) :
    3 * W ≤ 4 * Δ + 4 * m := by
  have hD_le : D ≤ bad := by omega
  have hh_le : h ≤ 2 * bad := by
    by_cases h1 : h = 1
    · omega
    · have h2 : 2 ≤ h := by omega
      have hmul : h - 1 ≤ m * (h - 1) * n₀ := by
        have ha : h - 1 ≤ m * (h - 1) := Nat.le_mul_of_pos_left (h - 1) (by omega)
        exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
  have hprod_le : D * h ^ m ≤ 2 ^ m * bad ^ (m + 1) := by
    calc D * h ^ m ≤ bad * (2 * bad) ^ m :=
          Nat.mul_le_mul hD_le (Nat.pow_le_pow_left hh_le m)
      _ = bad * (2 ^ m * bad ^ m) := by rw [Nat.mul_pow]
      _ = 2 ^ m * bad ^ (m + 1) := by rw [pow_succ']; ring
  have h4 : (2 ^ (W - Δ)) ^ 4 ≤ 2 ^ (4 * m + W) := by
    calc (2 ^ (W - Δ)) ^ 4 ≤ (D * h ^ m) ^ 4 := Nat.pow_le_pow_left hent 4
      _ ≤ (2 ^ m * bad ^ (m + 1)) ^ 4 := Nat.pow_le_pow_left hprod_le 4
      _ = (2 ^ m) ^ 4 * (bad ^ (m + 1)) ^ 4 := by rw [Nat.mul_pow]
      _ = 2 ^ (4 * m) * (bad ^ 4) ^ (m + 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm (m + 1) 4]
      _ ≤ 2 ^ (4 * m) * F_card ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbad4 (m + 1))
      _ = 2 ^ (4 * m + W) := by rw [hY, pow_add]
  rw [← pow_mul] at h4
  have hexp : (W - Δ) * 4 ≤ 4 * m + W :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

end PVGapLowerBound

/-! ## Section 2: Positive Reachable Range of PV Condenser into `Mod2y32_Condenser` -/

section PVReachableRange

/-- **Matching Positive Theorem (Reachable Range of PV into `Mod2y32_Condenser`)**:
Under `Mod2n_GUV_FullExtractor.pv_lossless_condenser_tvd`, whenever:
- `2 ^ (W - Δ) ≤ D * h ^ m` (achievable when `W = O(b)`, i.e., `W ≤ O(n / 65536)`),
- `h^m / |S| + t_hit / |F| ≤ bad / |F|`,
the explicit Parvaresh–Vardy map `pvEval` satisfies `Mod2y32_Condenser`'s exact `hcond`
hypothesis (output min-entropy `≥ W - Δ`, TVD `≤ bad / |F|`) and hence `sample`! -/
theorem pv_condenser_reachable_range
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    {M n₀ D m h t_hit bad W Δ : ℕ} [NeZero M]
    (eF : Fin M ≃ F) (pack : F × (Fin m → F) ≃ Y)
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (hK_card : D * h ^ m ≤ Fintype.card (F × (Fin m → F)))
    (S : Finset (Fin n₀ → F)) (hS : S.Nonempty)
    (hent : (2 : ℝ) ^ ((W : ℝ) - Δ) ≤ ((D * h ^ m : ℕ) : ℝ))
    (herr : ((h ^ m : ℕ) : ℝ) / (S.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) ≤
      (bad : ℝ) / (M : ℝ)) :
    let samp : (Fin n₀ → F) → Fin M → Y :=
      fun y r => pack (pvEval E h m (∑ j : Fin n₀, Polynomial.C (y j) * Polynomial.X ^ j.val) (eF r))
    (∀ y ∈ S, Function.Injective (samp y)) ∧
    ∃ ρ : FinDist Y, ρ.HasMinEntropy ((W : ℝ) - Δ) ∧
      FinDist.tvd
        (((FinDist.univUniform (α := Fin M)).prod (FinDist.uniform S hS)).map
          (fun p => samp p.2 p.1))
        ρ ≤ (bad : ℝ) / (M : ℝ) := by
  intro samp
  have hinj : ∀ y ∈ S, Function.Injective (samp y) := fun y _ r₁ r₂ hEq =>
    eF.injective (congrArg Prod.fst (pack.injective hEq))
  refine ⟨hinj, ?_⟩
  obtain ⟨ρ', hρ'_ent, hρ'_tvd⟩ :=
    pv_lossless_condenser_tvd E hE_monic hE_irred hE_deg hD hDn hh ht hK_card S hS
  refine ⟨ρ'.map pack, ?_, ?_⟩
  · -- Min-entropy preserved under bijection `pack`
    intro u
    have hprob : (ρ'.map pack).prob u = ρ'.prob (pack.symm u) := by
      unfold FinDist.map
      dsimp only
      have hfilt : Finset.univ.filter (fun pt : F × (Fin m → F) => pack pt = u) = {pack.symm u} := by
        ext pt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by rw [← h, pack.symm_apply_apply], fun h => by rw [h, pack.apply_symm_apply]⟩
      rw [hfilt, Finset.sum_singleton]
    rw [hprob]
    refine (hρ'_ent (pack.symm u)).trans ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((W : ℝ) - Δ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [show (2 : ℝ) ^ (-((W : ℝ) - Δ)) = 1 / (2 : ℝ) ^ ((W : ℝ) - Δ) by
      rw [Real.rpow_neg (by norm_num), one_div]]
    exact one_div_le_one_div_of_le hpos hent
  · -- TVD preserved under re-indexing `eF` and bijection `pack`
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let ρ_pv : FinDist (F × (Fin m → F)) :=
      ((FinDist.univUniform (α := F)).prod (FinDist.uniform S hS)).map
        (fun p => pvEval E h m (toPoly p.2) p.1)
    have hmap_eq : (((FinDist.univUniform (α := Fin M)).prod (FinDist.uniform S hS)).map
        (fun p => samp p.2 p.1)) = ρ_pv.map pack := by
      have hprob_eq : ∀ u : Y,
          ((((FinDist.univUniform (α := Fin M)).prod (FinDist.uniform S hS)).map
            (fun p => samp p.2 p.1))).prob u = (ρ_pv.map pack).prob u := by
        intro u
        have hM_card : Fintype.card F = M := by
          rw [← Fintype.card_congr eF, Fintype.card_fin]
        unfold FinDist.map ρ_pv FinDist.prod FinDist.univUniform
        dsimp only [samp, toPoly]
        have hfilt1 : Finset.univ.filter (fun pt : F × (Fin m → F) => pack pt = u) = {pack.symm u} := by
          ext pt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by rw [← h, pack.symm_apply_apply], fun h => by rw [h, pack.apply_symm_apply]⟩
        rw [hfilt1, Finset.sum_singleton]
        refine Finset.sum_bij (fun p _ => (eF p.1, p.2)) ?_ ?_ ?_ ?_
        · intro ⟨r, y⟩ hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          exact pack.injective (by rw [hp.2, pack.apply_symm_apply])
        · intro ⟨r₁, y₁⟩ _ ⟨r₂, y₂⟩ _ hEq
          simp only [Prod.mk.injEq] at hEq
          exact Prod.ext (eF.injective hEq.1) hEq.2
        · intro ⟨f, y⟩ hf
          rw [Finset.mem_filter] at hf
          dsimp only at hf
          refine ⟨(eF.symm f, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only
            rw [eF.apply_symm_apply, hf.2, pack.apply_symm_apply]
          · exact Prod.ext (eF.apply_symm_apply f) rfl
        · intro ⟨r, y⟩ _
          dsimp only
          rw [hM_card, Fintype.card_fin]
      cases h1 : (((FinDist.univUniform (α := Fin M)).prod (FinDist.uniform S hS)).map
        (fun p => samp p.2 p.1))
      cases h2 : ρ_pv.map pack
      congr
      funext u
      have := hprob_eq u
      rwa [h1, h2] at this
    rw [hmap_eq]
    exact (tvd_map_le ρ_pv ρ' pack).trans (hρ'_tvd.trans herr)

end PVReachableRange

/-! ## Section 3: Exact Bit-Width Conflict for `k`-wise Independent Polynomials (Decoupled `K_ext`) -/

section KWiseBitwidthConflict

/-- **Exact Quantitative Conflict for Direct `k`-wise Independent Polynomials**:
If a `k`-wise independent polynomial over `Y` (`W` bits per coefficient) fits inside `n_ext`
input bits (`k * W ≤ n_ext`) and achieves `k * b ≥ n_ext - K_ext` (needed to beat
`|Z| / |S| = 2^(n_ext - K_ext)` at bad-set density `2^(-b)`), then:
  `(n_ext - K_ext) * W ≤ n_ext * b`.
In particular, whenever `2 * K_ext ≤ n_ext` (true for EVERY polynomial `K_ext = n^C` against
`n_ext = (n^7/64)·2^dx`), this forces `W ≤ 2 * b` (so `W = O(n / 65536)`, not `n^40`). -/
theorem kwise_poly_bitwidth_conflict {k W n_ext K_ext b : ℕ}
    (hfit : k * W ≤ n_ext)
    (hbeat : n_ext - K_ext ≤ k * b) :
    (n_ext - K_ext) * W ≤ n_ext * b := by
  calc (n_ext - K_ext) * W ≤ (k * b) * W := Nat.mul_le_mul_right W hbeat
    _ = (k * W) * b := by ring
    _ ≤ n_ext * b := Nat.mul_le_mul_right b hfit

theorem kwise_poly_half_entropy_bound {k W n_ext K_ext b : ℕ}
    (hn : 0 < n_ext)
    (hfit : k * W ≤ n_ext)
    (hbeat : n_ext - K_ext ≤ k * b)
    (hhalf : 2 * K_ext ≤ n_ext) :
    W ≤ 2 * b := by
  have h1 := kwise_poly_bitwidth_conflict hfit hbeat
  have h2 : n_ext * W ≤ 2 * ((n_ext - K_ext) * W) := by
    have : n_ext ≤ 2 * (n_ext - K_ext) := by omega
    calc n_ext * W ≤ (2 * (n_ext - K_ext)) * W := Nat.mul_le_mul_right W this
      _ = 2 * ((n_ext - K_ext) * W) := by ring
  have h3 : n_ext * W ≤ n_ext * (2 * b) := by
    calc n_ext * W ≤ 2 * ((n_ext - K_ext) * W) := h2
      _ ≤ 2 * (n_ext * b) := Nat.mul_le_mul_left 2 h1
      _ = n_ext * (2 * b) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hn

end KWiseBitwidthConflict

end Erdos78CZ16

end

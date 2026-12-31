module

public import AG_RSPartBridge

@[expose] public section


/-!
# AG_NonPow2Seed: Non-Power-of-2 Row-Tag Embedding into Binary Seed Space `Fin (2^W)`

Directly answers `CODEX_COORDINATION.md` Round 20:
- When `M = w * p` (odd prime `p`), `M` does not divide `2^W`, so no bijection
  `Fin M × Payload ≃ Y` exists for `|Y| = 2^W`.
- **Minimal-sufficiency solution**: replace the bijection with the explicit bit-concatenation
  injection `packNonPow2 : Fin M × Fin (2^(W - Nat.clog 2 M)) ↪ Fin (2^W)` given by
  `(r, u) ↦ r * 2^(W - Nat.clog 2 M) + u`.
- Because `2^(Nat.clog 2 M) < 2 * M`, pulling back any `Bad : Finset Y` of density `≤ β`
  increases its density by **at most a factor of `2`** (`β ↦ 2 * β`, i.e., 1 single bit!),
  with **ZERO loss in `δ`**, **ZERO change to `Y`**, and **ZERO change to `hcodex`**.

## Main Results
1. `nonPow2_tagged_sample_inj`: general injection `pack : Fin M × Payload ↪ Y` gives `sample`
   with density inflation `|Y| / (M * |Payload|)` (at most `2` when `|Y| ≤ 2 * M * |Payload|`).
2. `packNonPow2` & `packNonPow2_overhead_le_two`: explicit injection
   `Fin M × Fin (2^(W - Nat.clog 2 M)) ↪ Fin (2^W)` with `2^W ≤ 2 * (M * 2^(W - Nat.clog 2 M))`.
3. `nonPow2_binary_tagged_sample`: ready-to-use `sample` for any `eY : Fin (2^W) ≃ Y` and
   `M * (2 * β + δ) < bad + 1`.
4. `cz16_rsPart_binary_seed_disperser`: end-to-end `rsPart` rectangle disperser operating
   directly on a binary seed space `Y` (`eY : Fin (2^W) ≃ Y`) with `hcodex` completely unchanged.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section NonPow2Embedding

/-- **General Injection-Based Tagged Sampler (No Bijection Required)**:
For ANY injection `pack : Fin M × Payload ↪ Y` (no divisibility `M ∣ |Y|` needed!), pulling
back `Bad : Finset Y` of density `≤ β` inflates density by at most `|Y| / (M * |Payload|)`.
If `|Y| ≤ 2 * (M * |Payload|)` and `M * (2 * β + δ) < bad + 1`, yields `y₀ ∈ S` and
`I : Finset (Fin M)` with `M - bad ≤ I.card`, `Set.InjOn (fun r => pack (r, Ext r y₀)) I`,
and `∀ r ∈ I, pack (r, Ext r y₀) ∉ Bad`. -/
theorem nonPow2_tagged_sample_inj {M bad : ℕ} [NeZero M]
    {Z Payload Y : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    [Fintype Y] [DecidableEq Y]
    (S : Finset Z) (hS : S.Nonempty)
    (Ext : Fin M → Z → Payload) (pack : Fin M × Payload ↪ Y)
    (hover : Fintype.card Y ≤ 2 * (M * Fintype.card Payload))
    (β δ : ℝ) (hβ : 0 ≤ β)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform ≤ δ)
    (hcount : (M : ℝ) * (2 * β + δ) < (bad : ℝ) + 1)
    (Bad : Finset Y) (hdens : (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β) :
    ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
      M - bad ≤ I.card ∧
      Set.InjOn (fun r => pack (r, Ext r y₀)) (I : Set (Fin M)) ∧
      ∀ r ∈ I, pack (r, Ext r y₀) ∉ Bad := by
  let BadP : Finset (Fin M × Payload) := Finset.univ.filter (fun p => pack p ∈ Bad)
  have hBadP_le : BadP.card ≤ Bad.card := by
    have hsub : BadP.image pack ⊆ Bad := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hp).2
    rw [← Finset.card_image_of_injective BadP pack.injective]
    exact Finset.card_le_card hsub
  have hMP_pos : (0 : ℝ) < (Fintype.card (Fin M × Payload) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) Fintype.card_pos)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    have hle : Fintype.card (Fin M × Payload) ≤ Fintype.card Y := Fintype.card_le_of_injective pack pack.injective
    have : 0 < Fintype.card (Fin M × Payload) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_pos (NeZero.pos M) Fintype.card_pos
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hle)
  have hdensP : (BadP.card : ℝ) / (Fintype.card (Fin M × Payload) : ℝ) ≤ 2 * β := by
    rw [div_le_iff₀ hMP_pos]
    have hBad_le : (Bad.card : ℝ) ≤ β * (Fintype.card Y : ℝ) := (div_le_iff₀ hY_pos).mp hdens
    have hoverR : (Fintype.card Y : ℝ) ≤ 2 * (Fintype.card (Fin M × Payload) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hover
    calc (BadP.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast hBadP_le
      _ ≤ β * (Fintype.card Y : ℝ) := hBad_le
      _ ≤ β * (2 * (Fintype.card (Fin M × Payload) : ℝ)) :=
          mul_le_mul_of_nonneg_left hoverR hβ
      _ = 2 * β * (Fintype.card (Fin M × Payload) : ℝ) := by ring
  obtain ⟨y₀, hy₀S, I, hIavoid, hIinj, hIbad⟩ :=
    strongExt_tagged_good_y_exists S hS Ext BadP (2 * β) δ bad hExt hdensP hcount
  have hsdiff : (Finset.univ \ I).card = M - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hIleM : I.card ≤ M := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  refine ⟨y₀, hy₀S, I, by omega,
    fun r₁ hr₁ r₂ hr₂ hEq => hIinj hr₁ hr₂ (pack.injective hEq), ?_⟩
  intro r hr hmem
  exact hIavoid r hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)

/-- Explicit bit-concatenation injection `Fin M × Fin (2^(W - Nat.clog 2 M)) ↪ Fin (2^W)`
for ANY `M ≥ 1` (including non-powers-of-2 like `w * p`) and `Nat.clog 2 M ≤ W`. -/
def packNonPow2 (M W : ℕ) (hW : Nat.clog 2 M ≤ W) :
    Fin M × Fin (2 ^ (W - Nat.clog 2 M)) ↪ Fin (2 ^ W) where
  toFun p :=
    ⟨p.1.val * 2 ^ (W - Nat.clog 2 M) + p.2.val, by
      have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide : 1 < 2) M
      have h1 : p.1.val + 1 ≤ 2 ^ Nat.clog 2 M := lt_of_lt_of_le p.1.isLt hM_le
      have hpow_pos : 0 < 2 ^ (W - Nat.clog 2 M) := by positivity
      calc p.1.val * 2 ^ (W - Nat.clog 2 M) + p.2.val
          < p.1.val * 2 ^ (W - Nat.clog 2 M) + 2 ^ (W - Nat.clog 2 M) :=
            Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * 2 ^ (W - Nat.clog 2 M) := by ring
        _ ≤ 2 ^ Nat.clog 2 M * 2 ^ (W - Nat.clog 2 M) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ W := by rw [← pow_add, Nat.add_sub_of_le hW]⟩
  inj' := by
    intro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ hEq
    have hval : r₁.val * 2 ^ (W - Nat.clog 2 M) + u₁.val =
        r₂.val * 2 ^ (W - Nat.clog 2 M) + u₂.val := congrArg Fin.val hEq
    have hpos : 0 < 2 ^ (W - Nat.clog 2 M) := by positivity
    have hu : u₁.val = u₂.val := by
      have h1 := congrArg (· % 2 ^ (W - Nat.clog 2 M)) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at h1
      exact h1
    have hr : r₁.val = r₂.val := by
      have h1 := congrArg (· / 2 ^ (W - Nat.clog 2 M)) hval
      rw [mul_comm r₁.val, mul_comm r₂.val, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt u₁.isLt, Nat.div_eq_of_lt u₂.isLt, add_zero, add_zero] at h1
      exact h1
    exact Prod.ext (Fin.ext hr) (Fin.ext hu)

/-- The bit-slice overhead of `packNonPow2` is strictly at most a factor of `2`. -/
theorem packNonPow2_overhead_le_two (M W : ℕ) [NeZero M] (hW : Nat.clog 2 M ≤ W) :
    2 ^ W ≤ 2 * (M * 2 ^ (W - Nat.clog 2 M)) := by
  have hclog_lt : 2 ^ Nat.clog 2 M ≤ 2 * M := by
    by_cases hM1 : M ≤ 1
    · have hM_eq : M = 1 := by
        have := NeZero.pos M; omega
      subst hM_eq; simp
    · have hclog_pos : 0 < Nat.clog 2 M := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
        by_contra hge
        push Not at hge
        have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
      omega
  calc 2 ^ W = 2 ^ Nat.clog 2 M * 2 ^ (W - Nat.clog 2 M) := by
        rw [← pow_add, Nat.add_sub_of_le hW]
    _ ≤ (2 * M) * 2 ^ (W - Nat.clog 2 M) := Nat.mul_le_mul_right _ hclog_lt
    _ = 2 * (M * 2 ^ (W - Nat.clog 2 M)) := by ring

/-- Ready-to-use `sample` for ANY binary seed space `eY : Fin (2^W) ≃ Y` and ANY `M ≥ 1`
(including `M = w * p` for odd prime `p`), costing only `β ↦ 2 * β` (1 bit) and ZERO in `δ`. -/
theorem nonPow2_binary_tagged_sample {M W bad : ℕ} [NeZero M] (hW : Nat.clog 2 M ≤ W)
    {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (eY : Fin (2 ^ W) ≃ Y)
    (S : Finset Z) (hS : S.Nonempty)
    (Ext : Fin M → Z → Fin (2 ^ (W - Nat.clog 2 M)))
    (β δ : ℝ) (hβ : 0 ≤ β)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform ≤ δ)
    (hcount : (M : ℝ) * (2 * β + δ) < (bad : ℝ) + 1)
    (Bad : Finset Y) (hdens : (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β) :
    let pack : Fin M × Fin (2 ^ (W - Nat.clog 2 M)) ↪ Y := (packNonPow2 M W hW).trans eY.toEmbedding
    ∃ y₀ ∈ S, ∃ I : Finset (Fin M),
      M - bad ≤ I.card ∧
      Set.InjOn (fun r => pack (r, Ext r y₀)) (I : Set (Fin M)) ∧
      ∀ r ∈ I, pack (r, Ext r y₀) ∉ Bad := by
  intro pack
  have : Nonempty (Fin (2 ^ (W - Nat.clog 2 M))) := ⟨⟨0, by positivity⟩⟩
  have hover : Fintype.card Y ≤ 2 * (M * Fintype.card (Fin (2 ^ (W - Nat.clog 2 M)))) := by
    rw [← Fintype.card_congr eY, Fintype.card_fin, Fintype.card_fin]
    exact packNonPow2_overhead_le_two M W hW
  exact nonPow2_tagged_sample_inj S hS Ext pack hover β δ hβ hExt hcount Bad hdens

/-- **End-to-End `rsPart` Rectangle Disperser Directly on Binary Seed Space `Y` (`|Y| = 2^W`)**:
Eliminates the `Fin (w * p) × Payload ≃ Y` bijection requirement completely!
Uses `pack := (packNonPow2 (w * p) W hW).trans eY.toEmbedding` so `nmExt` operates on the
EXACT existing binary seed space `Y` with `hcodex` completely unchanged, at a cost of only
`β₀ ↦ 2 * β₀` (1 bit). -/
theorem cz16_rsPart_binary_seed_disperser
    {α β Y : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype Y] [DecidableEq Y]
    (p d w W s₀ t bad : ℕ) [Fact p.Prime] [NeZero (w * p)]
    (hW : Nat.clog 2 (w * p) ≤ W) (eY : Fin (2 ^ W) ≃ Y)
    (β₀ δ ε : ℝ) (hβ₀ : 0 ≤ β₀)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (hε : 0 ≤ ε) (heven : Even s₀) (ht : (s₀ + 1) * w ≤ t)
    (A : Finset α) (hA : A.Nonempty) (B : Finset β) (hB : B.Nonempty)
    (Ext : Fin (w * p) → β → Fin (2 ^ (W - Nat.clog 2 (w * p))))
    (nmExt : α → Y → Bool)
    (Bad : Finset Y)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform B hB) Ext) FinDist.univUniform ≤ δ)
    (hdens : (Bad.card : ℝ) / (Fintype.card Y : ℝ) ≤ β₀)
    (hcount : ((w * p : ℕ) : ℝ) * (2 * β₀ + δ) < (bad : ℝ) + 1)
    (hbad_rs : bad.choose (d + 1) < p ^ d)
    (hcodex : ∀ (y₀ : β) (G : Finset (Fin (w * p))),
      let pack := (packNonPow2 (w * p) W hW).trans eY.toEmbedding
      (∀ r ∈ G, pack (r, Ext r y₀) ∉ Bad) →
      Set.InjOn (fun r => pack (r, Ext r y₀)) (G : Set (Fin (w * p))) →
      ∀ I : Finset (Fin (w * p)), I ⊆ G → I.card ≤ t →
        FinDist.tvd (((FinDist.uniform A hA).map (fun x r => nmExt x (pack (r, Ext r y₀)))).restrict I)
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
    let pack := (packNonPow2 (w * p) W hW).trans eY.toEmbedding
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B,
      depth3ResilientBool (rsPartIndexed p d w) (fun r => nmExt x (pack (r, Ext r y))) = b := by
  intro pack
  obtain ⟨y₀, hy₀B, G, hGcard, hGinj, hGgood⟩ :=
    nonPow2_binary_tagged_sample hW eY B hB Ext β₀ δ hβ₀ hExt hcount Bad hdens
  have hGbad : (Finset.univ \ G).card ≤ bad := by
    have hsdiff : (Finset.univ \ G).card = w * p - G.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hGle : G.card ≤ w * p := by simpa [Fintype.card_fin] using Finset.card_le_univ G
    omega
  exact cz16_disperser_of_good_inj_rows A hA B (fun y r => pack (r, Ext r y)) nmExt Bad
    (rsPartIndexed p d w) w s₀ t ε hε heven
    (fun r b => le_of_eq (rsPartIndexed_card p d w r b)) ht
    y₀ hy₀B G hGgood hGinj (hcodex y₀ G)
    (rsPart_hlow_of_numeric p d w s₀ bad ε hε G hGbad hlow_num)
    (rsPart_hhigh_of_numeric p d w s₀ bad ε hw1 hdw hw G hGbad hbad_rs hhigh_num)

end NonPow2Embedding

end Erdos78CZ16

end

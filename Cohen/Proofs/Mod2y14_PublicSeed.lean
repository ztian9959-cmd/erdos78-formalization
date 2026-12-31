module

public import Mod2y13_Assemble

@[expose] public section

open Finset
namespace Erdos78CZ16

theorem disclose_projection {Ω H A O : Type} [Fintype Ω] [Fintype H] [Fintype A]
    [Fintype O] [Nonempty O] [DecidableEq H] [DecidableEq A] [DecidableEq O]
    (μ : FinDist Ω) (T : Ω → H) (g : H → A) (r : Ω → O) :
    gapToUniform μ (fun z => (g (T z),r z)) ≤ gapToUniform μ (fun z => (T z,r z)) := by
  have h := FinDist.tvd_map_le (μ.map (fun z => (T z,r z)))
    ((μ.map T).prod (FinDist.univUniform (α := O))) (fun p => (g p.1,p.2))
  rw [map_prod_fst, finDist_map_comp, finDist_map_comp] at h
  exact h

set_option maxHeartbeats 800000
-- Retain the induction and final transcript from Mod2x, before its projection.
theorem cgl_iter_public_seed
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist₀ : Type} {t a : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist₀]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist₀]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (f : Fin t → SrcY → SrcY)
    (adv₀ : Fin a → Bool) (adv : Fin t → Fin a → Bool)
    (hadv : ∀ j : Fin t, adv j ≠ adv₀)
    (T₀ : SrcX × SrcY → Hist₀) (hT₀ : IsRectMap T₀)
    (q₀ : Hist₀ → SrcY → SeedS1 × QRest)
    (qTamp₀ : Hist₀ → SrcY → Fin t → SeedS1 × QRest)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η₀ : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη₀ : 0 ≤ η₀)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ₀ : FinDist.tvd ((μX.prod μY).map (fun p => (T₀ p, q₀ (T₀ p) p.2)))
             (((μX.prod μY).map T₀).prod FinDist.univUniform) ≤ η₀) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    let H_max := Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ a
    let Δ := cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY
    let qHon (p : SrcX × SrcY) : SeedS1 × QRest :=
      cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀ (q₀ (T₀ p) p.2)
    let qTamp (p : SrcX × SrcY) : Fin t → SeedS1 × QRest :=
      fun j => cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (adv j) (qTamp₀ (T₀ p) p.2 j)
    gapToUniform (μX.prod μY) (fun p =>
      ((p.2, fun i => ExtW1 (qTamp p i).1 p.1), ExtW1 (qHon p).1 p.1)) ≤
    (3:ℝ)^a * (η₀ + Δ) + H_max * δ_T + Fintype.card (Fin t → SeedR) * δ_L + εW1 := by
  classical
  intro S1 Q S2 R H_max Δ qHon qTamp
  have hM_pos : 1 ≤ cglRoundHistFactor S1 Q S2 R t := by
    unfold cglRoundHistFactor
    exact Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos) Fintype.card_pos)
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ, cglRoundDelta]
    positivity
  -- Prove by induction on `r ≤ a`!
  have hind : ∀ (r : ℕ) (hr : r ≤ a),
      let adv₀r : Fin r → Bool := fun i => adv₀ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
      let advr : Fin t → Fin r → Bool := fun j i => adv j ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
      let Done_r : Fin t → Bool := fun j => decide (∃ i : Fin r, advr j i ≠ adv₀r i)
      ∃ (Hist_r : Type) (_ : Fintype Hist_r) (_ : DecidableEq Hist_r)
        (T_r : SrcX × SrcY → Hist_r)
        (qBob_r : Hist_r → SrcY → SeedS1 × QRest)
        (qTampBob_r : Hist_r → SrcY → Fin t → SeedS1 × QRest)
        (qDone_r : Hist_r → Fin t → SeedS1 × QRest),
        IsRectMap T_r ∧
        Fintype.card Hist_r ≤ Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ r ∧
        (∀ p, qBob_r (T_r p) p.2 =
          cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀r (q₀ (T₀ p) p.2)) ∧
        (∀ p j, qTampBob_r (T_r p) p.2 j =
          cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (advr j) (qTamp₀ (T₀ p) p.2 j)) ∧
        (∀ p j, Done_r j = true → qTampBob_r (T_r p) p.2 j = qDone_r (T_r p) j) ∧
        FinDist.tvd ((μX.prod μY).map (fun p => (T_r p, qBob_r (T_r p) p.2)))
          (((μX.prod μY).map T_r).prod FinDist.univUniform) ≤
          (3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨Hist₀, inferInstance, inferInstance, T₀, q₀, qTamp₀,
        fun _ _ => (Classical.arbitrary SeedS1, Classical.arbitrary QRest),
        hT₀, by simp, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro p j hj
        obtain ⟨i, _⟩ := of_decide_eq_true hj
        exact absurd i.isLt (Nat.not_lt_zero _)
      · simpa using hQ₀
    | succ r ih =>
      intro hr
      obtain ⟨Hist_r, _, _, T_r, qBob_r, qTampBob_r, qDone_r,
        hTr, hcard_r, hhon_r, htamp_r, hdone_r, htvd_r⟩ := ih (Nat.le_of_succ_le hr)
      have hH_le : Fintype.card Hist_r ≤ H_max :=
        hcard_r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM_pos (Nat.le_of_succ_le hr)))
      have hη_r_nn : 0 ≤ (3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ := by
        have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨Hist', _, _, T', qBob', qTampBob', qDone',
        hT', hcard', hhon', htamp', hdone', htvd'⟩ :=
        cgl_fullRound_tvd μX μY ExtW1 ExtQ ExtW2 ExtY f
          (adv₀ ⟨r, hr⟩) (fun j => adv j ⟨r, hr⟩)
          (fun j => decide (∃ i : Fin r, adv j ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩ ≠
            adv₀ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩))
          T_r hTr qBob_r qTampBob_r qDone_r hdone_r H_max hH_le
          kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY
          ((3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ)
          hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη_r_nn
          hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY htvd_r
      refine ⟨Hist', inferInstance, inferInstance, T', qBob', qTampBob', qDone',
        hT', ?_, ?_, ?_, ?_, ?_⟩
      · calc Fintype.card Hist' ≤ Fintype.card Hist_r * cglRoundHistFactor S1 Q S2 R t := hcard'
          _ ≤ (Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ r) * cglRoundHistFactor S1 Q S2 R t :=
              Nat.mul_le_mul_right _ hcard_r
          _ = Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ (r + 1) := by
              rw [pow_succ, mul_assoc]
      · intro p; rw [hhon' p, hhon_r p]; rfl
      · intro p j; rw [htamp' p j, htamp_r p j]; rfl
      · intro p j hj
        apply hdone' p j
        obtain ⟨i, hi⟩ := of_decide_eq_true hj
        by_cases hlt : i.val < r
        · have hd : decide (∃ i' : Fin r,
              adv j ⟨i'.val, lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hr)⟩ ≠
              adv₀ ⟨i'.val, lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hr)⟩) = true :=
            decide_eq_true ⟨⟨i.val, hlt⟩, hi⟩
          simp [hd]
        · have heq : i.val = r := by omega
          have hne : adv j ⟨r, hr⟩ ≠ adv₀ ⟨r, hr⟩ := by
            convert hi using 2 <;> exact Fin.ext heq.symm
          have hbn : (adv j ⟨r, hr⟩ != adv₀ ⟨r, hr⟩) = true := bne_iff_ne.mpr hne
          simp [hbn]
      · calc FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
              (((μX.prod μY).map T').prod FinDist.univUniform)
            ≤ 3 * ((3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ) + Δ := htvd'
          _ = (3 : ℝ) ^ (r + 1) * η₀ + (((3 : ℝ) ^ (r + 1) - 1) / 2) * Δ := by
              rw [pow_succ']; ring
  -- Instantiate `hind` at `r = a`!
  obtain ⟨Hist_a, _, _, T_a, qBob_a, qTampBob_a, qDone_a,
    hrect, hcard, hhon_a, htamp_a, hdone_a, htvd_a⟩ := hind a (le_refl a)
  -- Since `∀ j, adv j ≠ adv₀`, every `j` is in `Done_a`!
  have hall_done : ∀ p j, qTamp p j = qDone_a (T_a p) j := by
    intro p j
    have hex : ∃ i : Fin a, adv j i ≠ adv₀ i := by
      by_contra hall; push Not at hall
      exact hadv j (funext hall)
    have h1 := hdone_a p j (decide_eq_true hex)
    have h2 := htamp_a p j
    simpa [qTamp] using h2.symm.trans h1
  have hhon_eq : ∀ p, qHon p = qBob_a (T_a p) p.2 := by
    intro p; simpa [qHon] using (hhon_a p).symm
  let η := (3:ℝ)^a * η₀ + (((3:ℝ)^a - 1)/2)*Δ
  let s := fun (h : Hist_a) (y : SrcY) => (qBob_a h y).1
  let leak := fun (h : Hist_a) (x : SrcX) (i : Fin t) => ExtW1 (qDone_a h i).1 x
  have hs := tvd_proj_fst_uniform μX μY T_a qBob_a η htvd_a
  have he := interactive_alice_ext_step μX μY T_a hrect s leak ExtW1
    kX kX' δ_T δ_L εW1 η hkX hδT hδL hεW1 hdropX hExtW1 hs
  let U := fun p : SrcX × SrcY => ((T_a p,s (T_a p) p.2),leak (T_a p) p.1)
  have hu : IsRectMap U := isRectMap_alice (isRectMap_bob hrect s) (fun h x => leak h.1 x)
  have hpub := tvd_append_bob_to_alice_uniform μX μY U hu
    (fun h x => ExtW1 h.1.2 x) (fun _ y => y) _ he
  let U' := fun p : SrcX × SrcY => (U p,p.2)
  have hproj := disclose_projection (μX.prod μY) U' (fun h => (h.2,h.1.2))
    (fun p => ExtW1 (s (T_a p) p.2) p.1)
  have eq : (fun p : SrcX × SrcY =>
      ((p.2, fun i => ExtW1 (qTamp p i).1 p.1), ExtW1 (qHon p).1 p.1)) =
      (fun p => (((U' p).2,(U' p).1.2),ExtW1 (s (T_a p) p.2) p.1)) := by
    funext p
    simp only [hall_done, hhon_eq]
    rfl
  rw [eq]
  refine hproj.trans (le_trans hpub ?_)
  have hh : (Fintype.card Hist_a : ℝ) ≤ H_max := by exact_mod_cast hcard
  have hb : η ≤ (3:ℝ)^a * (η₀+Δ) := by
    unfold η
    have h3 : (0:ℝ) < 3^a := by positivity
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hh hδT.le]

end Erdos78CZ16

end

import Mod2x2_CGL_QStep

/-!
# Module 2x: Complete `a`-Round `t`-Non-Malleable Security of CGL16 Flip-Flop

Proves the complete `a`-round `t`-non-malleable security theorem `cgl_iter_nm_tvd` for
the asymmetric 2-round CGL16 Flip-Flop (`cglIter2`, where `SeedS1` has length `m_1 ≫ t * m_2`,
`SeedS2` has length `m_2`, and `QState = SeedS1 × QRest` has length `n_q ≫ t * m_1`):
- `cgl_fullRound_true_tvd`: one full round when `b₀ = true` (breaks all `j` with `b j = false`).
- `cgl_fullRound_false_tvd`: one full round when `b₀ = false` (breaks all `j` with `b j = true`,
  using `Mod2x1.interactive_alice_ext_step_corr_bob` so `η` has coefficient 1, and
  `Mod2x2.interactive_q_ext_step` for `ExtQ`).
- `cgl_iter_nm_tvd`: `a`-round induction proving that whenever `∀ j : Fin t, adv j ≠ adv₀`,
  the final honest state `q_a` is close to uniform jointly with ALL `t` tampered outputs
  `(q_a^{(j)})_{j ∈ Fin t}`!
-/

open scoped BigOperators
open Finset

set_option synthInstance.maxSize 262144
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

namespace Erdos78CZ16

/-- Single half-step of asymmetric CGL16 Flip-Flop (`2laExt`). -/
def cglHalfStep2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) (b : Bool) (q : SeedS1 × QRest) : SeedS1 × QRest :=
  let r1 := ExtW1 q.1 x
  let r2 := ExtW2 (ExtQ r1 q) x
  ExtY (if b then r2 else r1) y

/-- One full round of asymmetric CGL16 Flip-Flop: `b` followed by `!b`. -/
def cglFullStep2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) (b : Bool) (q : SeedS1 × QRest) : SeedS1 × QRest :=
  cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY x y (!b)
    (cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY x y b q)

/-- `a`-round iterated asymmetric CGL16 Flip-Flop on advice string `adv : Fin a → Bool`. -/
def cglIter2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) : ∀ {a : ℕ}, (Fin a → Bool) → (SeedS1 × QRest) → (SeedS1 × QRest)
  | 0, _, q => q
  | a + 1, adv, q =>
    cglFullStep2 ExtW1 ExtQ ExtW2 ExtY x y (adv ⟨a, Nat.lt_succ_self a⟩)
      (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i => adv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) q)

/-- Projecting the first coordinate `Prod.fst` of a uniform pair preserves TVD (DPI). -/
lemma tvd_proj_fst_uniform
    {α β Hist SeedS1 QRest : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype SeedS1] [Fintype QRest]
    [Nonempty SeedS1] [Nonempty QRest]
    [DecidableEq Hist] [DecidableEq SeedS1] [DecidableEq QRest]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (qBob : Hist → β → SeedS1 × QRest) (η : ℝ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    FinDist.tvd ((μX.prod μY).map (fun p => (T p, (qBob (T p) p.2).1)))
      (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η := by
  classical
  let proj : Hist × (SeedS1 × QRest) → Hist × SeedS1 := fun p => (p.1, p.2.1)
  have hL : ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2))).map proj =
      (μX.prod μY).map (fun p => (T p, (qBob (T p) p.2).1)) := by
    rw [finDist_map_comp]; rfl
  have hR : (((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1 × QRest))).map proj =
      ((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1)) := by
    have hp : ((((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1 × QRest))).map proj).prob =
        (((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1))).prob := by
      funext ⟨τ, s⟩; unfold FinDist.map FinDist.prod FinDist.univUniform proj; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_prod, Nat.cast_mul]
          have hQ_ne : (Fintype.card QRest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hS_ne : (Fintype.card SeedS1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hQ_ne, hS_ne]
        · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
        · intro hm; exact absurd (Finset.mem_univ s) hm
      · intro τ' _ hτ'; refine Finset.sum_eq_zero (fun _ _ => by simp [hτ'])
      · intro hm; exact absurd (Finset.mem_univ τ) hm
    have hfin : ∀ {u v : FinDist (Hist × SeedS1)}, u.prob = v.prob → u = v := by
      intro u v h; cases u; cases v; congr
    exact hfin hp
  rw [← hL, ← hR]
  exact (FinDist.tvd_map_le _ _ proj).trans hQ

/-- Uniform transcript growth upper bound per round of `cglFullStep2`. -/
def cglRoundHistFactor (S1 QRest S2 R t : ℕ) : ℕ :=
  (S1 * QRest * S2 * R) ^ (10 * (t + 1))

/-- Uniform per-round TVD increment when transcript cardinality is bounded by `H_max`. -/
noncomputable def cglRoundDelta (S1 QRest S2 R t H_max : ℕ)
    (δ_T δ_L δ_Q εW1 εQ εW2 εY : ℝ) : ℝ :=
  let M := cglRoundHistFactor S1 QRest S2 R t
  let Qtot := S1 * QRest
  10 * ((H_max * M : ℕ) : ℝ) * δ_T +
  10 * ((S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) + (Qtot : ℝ) ^ t * ((S1 : ℝ) ^ t + (S2 : ℝ) ^ t)) * δ_L +
  (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q +
  (3 + (S2 : ℝ) ^ t) * εW1 + εQ + εW2 + 4 * εY

private lemma nat_pow_le_factor (S1 QRest S2 R t a b c d : ℕ)
    (hS1 : 1 ≤ S1) (hQ : 1 ≤ QRest) (hS2 : 1 ≤ S2) (hR : 1 ≤ R)
    (ha : a ≤ 10 * (t + 1)) (hb : b ≤ 10 * (t + 1))
    (hc : c ≤ 10 * (t + 1)) (hd : d ≤ 10 * (t + 1)) :
    S1 ^ a * QRest ^ b * S2 ^ c * R ^ d ≤ cglRoundHistFactor S1 QRest S2 R t := by
  unfold cglRoundHistFactor
  have h1 : S1 ^ a ≤ S1 ^ (10 * (t + 1)) := Nat.pow_le_pow_right hS1 ha
  have h2 : QRest ^ b ≤ QRest ^ (10 * (t + 1)) := Nat.pow_le_pow_right hQ hb
  have h3 : S2 ^ c ≤ S2 ^ (10 * (t + 1)) := Nat.pow_le_pow_right hS2 hc
  have h4 : R ^ d ≤ R ^ (10 * (t + 1)) := Nat.pow_le_pow_right hR hd
  calc S1 ^ a * QRest ^ b * S2 ^ c * R ^ d
      ≤ S1 ^ (10 * (t + 1)) * QRest ^ (10 * (t + 1)) * S2 ^ (10 * (t + 1)) * R ^ (10 * (t + 1)) := by
        gcongr
    _ = (S1 * QRest * S2 * R) ^ (10 * (t + 1)) := by
        rw [mul_pow, mul_pow, mul_pow]

private abbrev TrueH1 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (Hist × SeedS1) × (Fin t → SeedR)
private abbrev TrueH2 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (TrueH1 Hist SeedS1 SeedR t × SeedR) × (Fin t → SeedS1)
private abbrev TrueH3 (Hist SeedS1 SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH2 Hist SeedS1 SeedR t × SeedS2) × (Fin t → SeedR)
private abbrev TrueH4 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH3 Hist SeedS1 SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2))
private abbrev TrueH5 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  TrueH4 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)
private abbrev TrueH6 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t × SeedS1) × (Fin t → SeedR)
private abbrev TrueH7 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1))
private abbrev TrueH8 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  TrueH7 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)

private abbrev FalseH1 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (Hist × SeedS1) × (Fin t → SeedR)
private abbrev FalseH2 (Hist SeedS1 QRest SeedR : Type) (t : ℕ) :=
  (FalseH1 Hist SeedS1 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1))
private abbrev FalseH3 (Hist SeedS1 QRest SeedR : Type) (t : ℕ) :=
  FalseH2 Hist SeedS1 QRest SeedR t × (Fin t → SeedR)
private abbrev FalseH4 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH3 Hist SeedS1 QRest SeedR t × (SeedS1 × (Fin t → SeedS2))) × ((Fin t → SeedR) × (Fin t → SeedR))
private abbrev FalseH5 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH4 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × (Fin t → SeedS1)
private abbrev FalseH6 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t × SeedS2) × (Fin t → SeedR)
private abbrev FalseH7 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2))
private abbrev FalseH8 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  FalseH7 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)

/-- **One Full Round of CGL16 Flip-Flop (`b₀ = true`)**:
Moves every `j` with `b j = false` into `Done`, preserves `qTampBob` as a pure Bob function
for ALL `j : Fin t`, grows `|Hist|` by at most `cglRoundHistFactor`, and bounds TVD by
`3 * η + cglRoundDelta`. -/
theorem cgl_fullRound_true_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (f : Fin t → SrcY → SrcY) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 true (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || !b j) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  intro S1 Q S2 R
  have s1Def : SeedS1 := Classical.arbitrary SeedS1
  have s2Def : SeedS2 := Classical.arbitrary SeedS2
  have rDef : SeedR := Classical.arbitrary SeedR
  have qDef : SeedS1 × QRest := (s1Def, Classical.arbitrary QRest)
  have hS1_pos : 1 ≤ S1 := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hS2_pos : 1 ≤ S2 := Fintype.card_pos
  have hR_pos : 1 ≤ R := Fintype.card_pos
  let rSelOf (q : SeedS1 × QRest) (bj : Bool) (x : SrcX) : SeedR :=
    let r1 := ExtW1 q.1 x
    if bj then ExtW2 (ExtQ r1 q) x else r1
  -- === HALF-STEP 1 (`b₀ = true`) ===
  -- Step 1 (Alice): `s1 = (qBob τ y).1`, leak `rSel_j` for `j ∈ Done`, extract `r1 = ExtW1 s1 x`
  have hS1 := tvd_proj_fst_uniform μX μY T qBob η hQ
  let gA1 : Hist → SrcX → (Fin t → SeedR) :=
    fun τ x j => if Done j then rSelOf (qDone τ j) (b j) x else rDef
  have hStep1 := interactive_alice_ext_step μX μY T hT (fun τ y => (qBob τ y).1) gA1 ExtW1
    kX kX' δ_T δ_L εW1 η hkX hδT hδL hεW1 hdropX hExtW1 hS1
  dsimp only at hStep1
  let T1 : SrcX × SrcY → TrueH1 Hist SeedS1 SeedR t :=
    fun p => ((T p, (qBob (T p) p.2).1), gA1 (T p) p.1)
  have hT1 : IsRectMap T1 :=
    isRectMap_alice (isRectMap_bob hT (fun τ y => (qBob τ y).1)) (fun hs x => gA1 hs.1 x)
  -- Step 2 (Bob `ExtQ`): extract `s2 = ExtQ r1 q` while leaking `s1_j = (qTampBob τ y j).1` for `j ∉ Done`!
  let lB2 : TrueH1 Hist SeedS1 SeedR t → SrcY → (Fin t → SeedS1) :=
    fun τ1 y j => if Done j then s1Def else (qTampBob τ1.1.1 y j).1
  have hStep2 := interactive_q_ext_step μX μY T hT qBob (fun τ y => (qBob τ y).1)
    (fun τ _ x => gA1 τ x) (fun τ1 x => ExtW1 τ1.1.2 x) lB2 ExtQ
    kQ' δ_Q εQ η (η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card (Fin t → SeedR) : ℝ) * δ_L + εW1)
    hδQ hεQ hdropQ hExtQ hQ hStep1
  let T2 : SrcX × SrcY → TrueH2 Hist SeedS1 SeedR t :=
    fun p => ((T1 p, ExtW1 (T1 p).1.2 p.1), lB2 (T1 p) p.2)
  have hT2 : IsRectMap T2 :=
    isRectMap_bob (isRectMap_alice hT1 (fun τ1 x => ExtW1 τ1.1.2 x)) (fun τ1r y => lB2 τ1r.1 y)
  -- Step 3 (Alice `ExtW2`): `s2 = ExtQ r1 q`, leak `r1_j = ExtW1 s1_j x` for `j ∉ Done`, extract `r2 = ExtW2 s2 x`!
  let gA3 : TrueH2 Hist SeedS1 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ2 x j => if Done j then rDef else ExtW1 (τ2.2 j) x
  have hStep3 := interactive_alice_ext_step μX μY T2 hT2
    (fun τ2 y => ExtQ τ2.1.2 (qBob τ2.1.1.1.1 y)) gA3 ExtW2
    kX kX' δ_T δ_L εW2 _ hkX hδT hδL hεW2 hdropX hExtW2 hStep2
  dsimp only at hStep3
  let T3 : SrcX × SrcY → TrueH3 Hist SeedS1 SeedS2 SeedR t :=
    fun p => ((T2 p, ExtQ (T2 p).1.2 (qBob (T p) p.2)), gA3 (T2 p) p.1)
  have hT3 : IsRectMap T3 :=
    isRectMap_alice (isRectMap_bob hT2 (fun τ2 y => ExtQ τ2.1.2 (qBob τ2.1.1.1.1 y)))
      (fun τ2s x => gA3 τ2s.1 x)
  -- Step 4 (Bob `ExtY`): extract `q_bar = ExtY r2 y`, leak `(q_bar_j for j ∈ Done ∪ {b j = false}, s2_j for j ∉ Done ∧ b j = true)`!
  let DoneMid : Fin t → Bool := fun j => Done j || !b j
  let gB4 : TrueH3 Hist SeedS1 SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS2) :=
    fun τ3 y =>
      (fun j =>
        if Done j then ExtY (τ3.1.1.1.1.2 j) (f j y)
        else if !b j then ExtY (τ3.2 j) (f j y)
        else qDef,
       fun j =>
        if !Done j && b j then ExtQ (τ3.2 j) (qTampBob τ3.1.1.1.1.1.1 y j) else s2Def)
  have hStep4 := interactive_bob_ext_step μX μY T3 hT3
    (fun τ3 x => ExtW2 τ3.1.2 x) gB4 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep3
  dsimp only at hStep4
  let T4 : SrcX × SrcY → TrueH4 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T3 p, ExtW2 (T3 p).1.2 p.1), gB4 (T3 p) p.2)
  have hT4 : IsRectMap T4 :=
    isRectMap_bob (isRectMap_alice hT3 (fun τ3 x => ExtW2 τ3.1.2 x)) (fun τ3r y => gB4 τ3r.1 y)
  -- Step 5 (Alice append): append `r2_j = ExtW2 s2_j x` for `j ∉ DoneMid` (0 TVD cost!)
  let gA5 : TrueH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ4 x j => if !Done j && b j then ExtW2 (τ4.2.2 j) x else rDef
  have hStep5 := tvd_append_alice_to_bob_uniform μX μY T4 hT4
    (fun τ4 y => ExtY τ4.1.2 y) gA5 _ hStep4
  let T5 : SrcX × SrcY → TrueH5 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T4 p, gA5 (T4 p) p.1)
  have hT5 : IsRectMap T5 := isRectMap_alice hT4 gA5
  -- Now define `qBarBob`, `qBarTampBob`, `qBarDone`!
  let qBarBob : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → SeedS1 × QRest := fun τ5 y => ExtY τ5.1.1.2 y
  let qBarDone : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → Fin t → SeedS1 × QRest := fun τ5 j => τ5.1.2.1 j
  let qBarTampBob : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → Fin t → SeedS1 × QRest :=
    fun τ5 y j => if DoneMid j then qBarDone τ5 j else ExtY (τ5.2 j) (f j y)
  have hBar_hon : ∀ p, qBarBob (T5 p) p.2 =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 true (qBob (T p) p.2) := fun _ => rfl
  have hBar_tamp : ∀ p j, qBarTampBob (T5 p) p.2 j =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (b j) (qTampBob (T p) p.2 j) := by
    intro p j
    unfold qBarTampBob qBarDone DoneMid cglHalfStep2
    by_cases hd : Done j = true
    · simp only [hd, Bool.true_or, ↓reduceIte, T5, T4, gB4, T3, T2, T1, gA1, rSelOf]
      rw [hDone_eq p j hd]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, hbj, Bool.not_false, Bool.false_or, ↓reduceIte,
          T5, T4, gB4, T3, gA3, T2, lB2, T1, Bool.false_eq_true]
      · simp only [hdf, hbj, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          T5, gA5, Bool.not_false, Bool.true_and, T4, gB4, T3, gA3, T2, lB2, T1]
  -- === HALF-STEP 2 (`!true = false`) ===
  -- Notice: for EVERY `j ∉ DoneMid`, `b j = true`, so `!b j = false`!
  -- Step 6 (Alice `ExtW1`): `s1_bar = (qBarBob τ5 y).1`, leak `rSel_bar_j` for `j ∈ DoneMid`, extract `r1_bar = ExtW1 s1_bar x`!
  have hS1_bar := tvd_proj_fst_uniform μX μY T5 qBarBob _ hStep5
  let gA6 : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ5 x j => if DoneMid j then rSelOf (qBarDone τ5 j) (!b j) x else rDef
  have hStep6 := interactive_alice_ext_step μX μY T5 hT5 (fun τ5 y => (qBarBob τ5 y).1) gA6 ExtW1
    kX kX' δ_T δ_L εW1 _ hkX hδT hδL hεW1 hdropX hExtW1 hS1_bar
  dsimp only at hStep6
  let T6 : SrcX × SrcY → TrueH6 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T5 p, (qBarBob (T5 p) p.2).1), gA6 (T5 p) p.1)
  have hT6 : IsRectMap T6 :=
    isRectMap_alice (isRectMap_bob hT5 (fun τ5 y => (qBarBob τ5 y).1)) (fun hs x => gA6 hs.1 x)
  -- Step 7 (Bob `ExtY`): extract `q_next = ExtY r1_bar y`, leak `(q_next_j for j ∈ DoneMid, s1_bar_j for j ∉ DoneMid)`!
  let gB7 : TrueH6 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS1) :=
    fun τ6 y =>
      (fun j => if DoneMid j then ExtY (τ6.2 j) (f j y) else qDef,
       fun j => if DoneMid j then s1Def else (qBarTampBob τ6.1.1 y j).1)
  have hStep7 := interactive_bob_ext_step μX μY T6 hT6
    (fun τ6 x => ExtW1 τ6.1.2 x) gB7 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep6
  dsimp only at hStep7
  let T7 : SrcX × SrcY → TrueH7 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T6 p, ExtW1 (T6 p).1.2 p.1), gB7 (T6 p) p.2)
  have hT7 : IsRectMap T7 :=
    isRectMap_bob (isRectMap_alice hT6 (fun τ6 x => ExtW1 τ6.1.2 x)) (fun τ6r y => gB7 τ6r.1 y)
  -- Step 8 (Alice append): append `r1_bar_j = ExtW1 s1_bar_j x` for `j ∉ DoneMid` (0 TVD cost!)
  let gA8 : TrueH7 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ7 x j => if DoneMid j then rDef else ExtW1 (τ7.2.2 j) x
  have hStep8 := tvd_append_alice_to_bob_uniform μX μY T7 hT7
    (fun τ7 y => ExtY τ7.1.2 y) gA8 _ hStep7
  let T8 : SrcX × SrcY → TrueH8 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T7 p, gA8 (T7 p) p.1)
  have hT8 : IsRectMap T8 := isRectMap_alice hT7 gA8
  -- Assemble return witness!
  refine ⟨TrueH8 Hist SeedS1 QRest SeedS2 SeedR t, inferInstance, inferInstance, T8,
    fun τ8 y => ExtY τ8.1.1.2 y,
    fun τ8 y j => if DoneMid j then τ8.1.2.1 j else ExtY (τ8.2 j) (f j y),
    fun τ8 j => τ8.1.2.1 j,
    hT8, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cardinality bound `|Hist'| ≤ |Hist| * cglRoundHistFactor S1 Q S2 R t`
    simp only [TrueH8, TrueH7, TrueH6, TrueH5, TrueH4, TrueH3, TrueH2, TrueH1,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Fintype.card Hist)
      (nat_pow_le_factor S1 Q S2 R t (4 * t + 2) (2 * t) (t + 1) (5 * t + 3)
        hS1_pos hQ_pos hS2_pos hR_pos (by omega) (by omega) (by omega) (by omega)))
    rw [mul_pow]; ring
  · intro p; rfl
  · intro p j
    dsimp only
    unfold cglFullStep2
    rw [← hBar_tamp p j]
    unfold cglHalfStep2
    by_cases hdm : DoneMid j = true
    · have hqeq : qBarTampBob (T5 p) p.2 j = qBarDone (T5 p) j := by
        unfold qBarTampBob; simp [hdm]
      rw [hqeq]
      simp only [hdm, ↓reduceIte, T8, T7, gB7, T6, gA6, rSelOf]
    · have hdmf : DoneMid j = false := Bool.eq_false_iff.mpr hdm
      have hbj : b j = true := by
        unfold DoneMid at hdmf
        cases h : b j <;> simp [h] at hdmf ⊢
      simp only [hdmf, hbj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        T8, gA8, T7, gB7, T6]
  · intro p j hj; simp [DoneMid, hj]
  · -- TVD arithmetic bound!
    have hcard_le : ∀ (a b c d : ℕ), a ≤ 10 * (t + 1) → b ≤ 10 * (t + 1) →
        c ≤ 10 * (t + 1) → d ≤ 10 * (t + 1) →
        ((Fintype.card Hist * (S1 ^ a * Q ^ b * S2 ^ c * R ^ d) : ℕ) : ℝ) ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      intro a b c d ha hb hc hd
      exact_mod_cast Nat.mul_le_mul hH (nat_pow_le_factor S1 Q S2 R t a b c d hS1_pos hQ_pos hS2_pos hR_pos ha hb hc hd)
    have hM1 : (Fintype.card Hist : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have := hcard_le 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
      simpa using this
    have hM2 : (Fintype.card (TrueH2 Hist SeedS1 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH2 Hist SeedS1 SeedR t) = Fintype.card Hist * (S1 ^ (t + 1) * Q ^ 0 * S2 ^ 0 * R ^ (t + 1)) := by
        simp only [TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM3 : (Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (t + 1) * Q ^ 0 * S2 ^ 1 * R ^ (2 * t + 1)) := by
        simp only [TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM5 : (Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 1) * Q ^ t * S2 ^ (t + 1) * R ^ (3 * t + 2)) := by
        simp only [TrueH5, TrueH4, TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM6 : (Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 2) * Q ^ t * S2 ^ (t + 1) * R ^ (4 * t + 2)) := by
        simp only [TrueH6, TrueH5, TrueH4, TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hS1_ge1 : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1_pos
    have hS2_ge1 : (1 : ℝ) ≤ (S2 : ℝ) := by exact_mod_cast hS2_pos
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
    have hS2t : (1 : ℝ) ≤ (S2 : ℝ) ^ t := one_le_pow₀ hS2_ge1
    have hRt : (R : ℝ) ^ t ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) := by
      have h1 : (R : ℝ) ^ t ≤ (R : ℝ) ^ (2 * t) :=
        pow_le_pow_right₀ hR_ge1 (by omega)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (R : ℝ) by positivity) (2 * t)]
    have hS1t1 : (S1 : ℝ) * (S1 : ℝ) ^ t ≤ (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t := by
      rw [← pow_succ']
      exact le_mul_of_one_le_right (by positivity) hS2t
    have hM2' : (Fintype.card (TrueH2 Hist SeedS1 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM2 hδT.le
    have hM3' : (Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM3 hδT.le
    have hM5' : (Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM5 hδT.le
    have hM6' : (Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM6 hδT.le
    have hM1' := mul_le_mul_of_nonneg_right hM1 hδT.le
    have hRt' := mul_le_mul_of_nonneg_right hRt hδL.le
    have hS1t1' := mul_le_mul_of_nonneg_right hS1t1 hδQ.le
    have hS2t' := mul_le_mul_of_nonneg_right hS2t hεW1
    have hHM_nn : (0 : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := by positivity
    have hL1_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t * δ_L := by positivity
    have hL2_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t * δ_L := by positivity
    have hL3_nn : (0 : ℝ) ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by positivity
    have hC1 : (Fintype.card (Fin t → SeedR) : ℝ) = (R : ℝ) ^ t := by simp [R]
    have hC2 : (Fintype.card (Fin t → SeedS1) : ℝ) = (S1 : ℝ) ^ t := by simp [S1]
    have hC3 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t := by simp [S1, Q, S2]
    have hC4 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t := by simp [S1, Q]
    simp only [cglRoundDelta]
    rw [hC1, hC2, hC3, hC4] at hStep8
    have hQtot : ((S1 * Q : ℕ) : ℝ) = (S1 : ℝ) * (Q : ℝ) := Nat.cast_mul S1 Q
    rw [hQtot]
    have hS1_eq : (Fintype.card SeedS1 : ℝ) = (S1 : ℝ) := rfl
    rw [hS1_eq] at hStep8
    refine le_trans hStep8 ?_
    linarith only [hM1', hM2', hM3', hM5', hM6', hRt', hS1t1', hS2t',
      hHM_nn, hL1_nn, hL2_nn, hL3_nn, hη, hεW1, hεQ, hεW2, hεY]

/-- **One Full Round of CGL16 Flip-Flop (`b₀ = false`)**:
Moves every `j` with `b j = true` into `Done`, preserves `qTampBob` as a pure Bob function
for ALL `j : Fin t`, grows `|Hist|` by at most `cglRoundHistFactor`, and bounds TVD by
`3 * η + cglRoundDelta` using `Mod2x1.interactive_alice_ext_step_corr_bob`! -/
theorem cgl_fullRound_false_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (f : Fin t → SrcY → SrcY) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 false (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || b j) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  intro S1 Q S2 R
  have s1Def : SeedS1 := Classical.arbitrary SeedS1
  have s2Def : SeedS2 := Classical.arbitrary SeedS2
  have rDef : SeedR := Classical.arbitrary SeedR
  have qDef : SeedS1 × QRest := (s1Def, Classical.arbitrary QRest)
  have hS1_pos : 1 ≤ S1 := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hS2_pos : 1 ≤ S2 := Fintype.card_pos
  have hR_pos : 1 ≤ R := Fintype.card_pos
  let rSelOf (q : SeedS1 × QRest) (bj : Bool) (x : SrcX) : SeedR :=
    let r1 := ExtW1 q.1 x
    if bj then ExtW2 (ExtQ r1 q) x else r1
  -- === HALF-STEP 1 (`b₀ = false`) ===
  -- Step 1 (Alice `ExtW1`): `s1 = (qBob τ y).1`, leak `rSel_j` for `j ∈ Done`, extract `r1 = ExtW1 s1 x`!
  have hS1 := tvd_proj_fst_uniform μX μY T qBob η hQ
  let gA1 : Hist → SrcX → (Fin t → SeedR) :=
    fun τ x j => if Done j then rSelOf (qDone τ j) (b j) x else rDef
  have hStep1 := interactive_alice_ext_step μX μY T hT (fun τ y => (qBob τ y).1) gA1 ExtW1
    kX kX' δ_T δ_L εW1 η hkX hδT hδL hεW1 hdropX hExtW1 hS1
  dsimp only at hStep1
  let T1 : SrcX × SrcY → FalseH1 Hist SeedS1 SeedR t :=
    fun p => ((T p, (qBob (T p) p.2).1), gA1 (T p) p.1)
  have hT1 : IsRectMap T1 :=
    isRectMap_alice (isRectMap_bob hT (fun τ y => (qBob τ y).1)) (fun hs x => gA1 hs.1 x)
  -- Step 2 (Bob `ExtY`): extract `q_bar = ExtY r1 y`, leak `(q_bar_j for j ∈ Done, s1_j for j ∉ Done)`!
  let gB2 : FalseH1 Hist SeedS1 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS1) :=
    fun τ1 y =>
      (fun j => if Done j then ExtY (τ1.2 j) (f j y) else qDef,
       fun j => if Done j then s1Def else (qTampBob τ1.1.1 y j).1)
  have hStep2 := interactive_bob_ext_step μX μY T1 hT1
    (fun τ1 x => ExtW1 τ1.1.2 x) gB2 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep1
  dsimp only at hStep2
  let T2 : SrcX × SrcY → FalseH2 Hist SeedS1 QRest SeedR t :=
    fun p => ((T1 p, ExtW1 (T1 p).1.2 p.1), gB2 (T1 p) p.2)
  have hT2 : IsRectMap T2 :=
    isRectMap_bob (isRectMap_alice hT1 (fun τ1 x => ExtW1 τ1.1.2 x)) (fun τ1r y => gB2 τ1r.1 y)
  -- Step 3 (Alice append): append `r1_j = ExtW1 s1_j x` for `j ∉ Done` (0 TVD cost!)
  let gA3 : FalseH2 Hist SeedS1 QRest SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ2 x j => if Done j then rDef else ExtW1 (τ2.2.2 j) x
  have hStep3 := tvd_append_alice_to_bob_uniform μX μY T2 hT2
    (fun τ2 y => ExtY τ2.1.2 y) gA3 _ hStep2
  let T3 : SrcX × SrcY → FalseH3 Hist SeedS1 QRest SeedR t := fun p => (T2 p, gA3 (T2 p) p.1)
  have hT3 : IsRectMap T3 := isRectMap_alice hT2 gA3
  let qBarBob : FalseH3 Hist SeedS1 QRest SeedR t → SrcY → SeedS1 × QRest := fun τ3 y => ExtY τ3.1.1.2 y
  let qBarDone : FalseH3 Hist SeedS1 QRest SeedR t → Fin t → SeedS1 × QRest := fun τ3 j => τ3.1.2.1 j
  -- === HALF-STEP 2 (`!false = true`) ===
  -- Step 4 (Alice `ExtW1` WITH CORRELATED BOB LEAK `lB4 = (s2_j)_{j ∉ Done, b j = true}`!):
  -- Uses `Mod2x1.interactive_alice_ext_step_corr_bob` so `η_mid` has coefficient **1**!
  have hS1_bar := tvd_proj_fst_uniform μX μY T3 qBarBob _ hStep3
  let lB4 : FalseH3 Hist SeedS1 QRest SeedR t → SrcY → (Fin t → SeedS2) :=
    fun τ3 y j => if !Done j && b j then ExtQ (τ3.2 j) (qTampBob τ3.1.1.1.1.1 y j) else s2Def
  let gA4 : FalseH3 Hist SeedS1 QRest SeedR t → (Fin t → SeedS2) → SrcX → (Fin t → SeedR) × (Fin t → SeedR) :=
    fun τ3 l4 x =>
      (fun j => if Done j then rSelOf (qBarDone τ3 j) (!b j) x else rDef,
       fun j => if !Done j && b j then ExtW2 (l4 j) x else rDef)
  have hStep4 := interactive_alice_ext_step_corr_bob μX μY T3 hT3
    (fun τ3 y => (qBarBob τ3 y).1) lB4 gA4 ExtW1
    kX kX' δ_T δ_L εW1 _ hkX hδT hδL hεW1 hdropX hExtW1 hS1_bar
  dsimp only at hStep4
  let T4 : SrcX × SrcY → FalseH4 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T3 p, ((qBarBob (T3 p) p.2).1, lB4 (T3 p) p.2)), gA4 (T3 p) (lB4 (T3 p) p.2) p.1)
  have hT4 : IsRectMap T4 :=
    isRectMap_alice (isRectMap_bob hT3 (fun τ3 y => ((qBarBob τ3 y).1, lB4 τ3 y)))
      (fun τ3b x => gA4 τ3b.1 τ3b.2.2 x)
  -- Now `r2_j` IS in `T4.2.2` for every `j ∉ Done ∧ b j = true`, so `qBarTampBob` is a pure Bob function!
  let qBarTampBob : FalseH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → Fin t → SeedS1 × QRest :=
    fun τ4 y j =>
      if Done j then qBarDone τ4.1.1 j
      else if b j then ExtY (τ4.2.2 j) (f j y)
      else ExtY (τ4.1.1.2 j) (f j y)
  have hBar_tamp : ∀ p j, qBarTampBob (T4 p) p.2 j =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (b j) (qTampBob (T p) p.2 j) := by
    intro p j
    unfold qBarTampBob qBarDone cglHalfStep2
    by_cases hd : Done j = true
    · simp only [hd, ↓reduceIte, T4, T3, T2, gB2, T1, gA1, rSelOf]
      rw [hDone_eq p j hd]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, Bool.false_eq_true, ↓reduceIte, T4, T3, gA3, T2, gB2, T1]
      · simp only [hdf, hbj, Bool.false_eq_true, ↓reduceIte,
          T4, gA4, Bool.not_false, Bool.true_and, lB4, T3, gA3, T2, gB2, T1]
  -- Step 5 (Bob `ExtQ`): extract `s2_bar = ExtQ r1_bar q_bar`, leak `s1_bar_j = (qBarTampBob τ4 y j).1` for `j ∉ Done`!
  let lB5 : FalseH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1) :=
    fun τ4 y j => if Done j then s1Def else (qBarTampBob τ4 y j).1
  have hStep5 := interactive_q_ext_step μX μY T3 hT3 qBarBob
    (fun τ3 y => ((qBarBob τ3 y).1, lB4 τ3 y))
    (fun τ3 lb x => gA4 τ3 lb.2 x)
    (fun τ4 x => ExtW1 τ4.1.2.1 x) lB5 ExtQ
    kQ' δ_Q εQ _ _ hδQ hεQ hdropQ hExtQ hStep3 hStep4
  dsimp only at hStep5
  let T5 : SrcX × SrcY → FalseH5 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T4 p, ExtW1 (T4 p).1.2.1 p.1), lB5 (T4 p) p.2)
  have hT5 : IsRectMap T5 :=
    isRectMap_bob (isRectMap_alice hT4 (fun τ4 x => ExtW1 τ4.1.2.1 x)) (fun τ4r y => lB5 τ4r.1 y)
  -- Step 6 (Alice `ExtW2`): `s2_bar = ExtQ r1_bar q_bar`, leak `r1_bar_j = ExtW1 s1_bar_j x` for `j ∉ Done`, extract `r2_bar`!
  let gA6 : FalseH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ5 x j => if Done j then rDef else ExtW1 (τ5.2 j) x
  have hStep6 := interactive_alice_ext_step μX μY T5 hT5
    (fun τ5 y => ExtQ τ5.1.2 (qBarBob τ5.1.1.1.1 y)) gA6 ExtW2
    kX kX' δ_T δ_L εW2 _ hkX hδT hδL hεW2 hdropX hExtW2 hStep5
  dsimp only at hStep6
  let T6 : SrcX × SrcY → FalseH6 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T5 p, ExtQ (T5 p).1.2 (qBarBob (T3 p) p.2)), gA6 (T5 p) p.1)
  have hT6 : IsRectMap T6 :=
    isRectMap_alice (isRectMap_bob hT5 (fun τ5 y => ExtQ τ5.1.2 (qBarBob τ5.1.1.1.1 y)))
      (fun τ5s x => gA6 τ5s.1 x)
  -- Step 7 (Bob `ExtY`): extract `q_next = ExtY r2_bar y`, leak:
  --   `q_next_j` for `j ∈ Done` OR `b j = true` (`!b j = false`, ENTERING `Done'`!),
  --   `s2_bar_j = ExtQ r1_bar_j q_bar_j` for `j ∉ Done ∧ b j = false` (`!b j = true`)!
  let DoneNext : Fin t → Bool := fun j => Done j || b j
  let gB7 : FalseH6 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS2) :=
    fun τ6 y =>
      (fun j =>
        if Done j then ExtY (τ6.1.1.1.1.2.1 j) (f j y)
        else if b j then ExtY (τ6.2 j) (f j y)
        else qDef,
       fun j =>
        if !Done j && !b j then ExtQ (τ6.2 j) (qBarTampBob τ6.1.1.1.1 y j) else s2Def)
  have hStep7 := interactive_bob_ext_step μX μY T6 hT6
    (fun τ6 x => ExtW2 τ6.1.2 x) gB7 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep6
  dsimp only at hStep7
  let T7 : SrcX × SrcY → FalseH7 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T6 p, ExtW2 (T6 p).1.2 p.1), gB7 (T6 p) p.2)
  have hT7 : IsRectMap T7 :=
    isRectMap_bob (isRectMap_alice hT6 (fun τ6 x => ExtW2 τ6.1.2 x)) (fun τ6r y => gB7 τ6r.1 y)
  -- Step 8 (Alice append): append `r2_bar_j = ExtW2 s2_bar_j x` for `j ∉ DoneNext` (0 TVD cost!)
  let gA8 : FalseH7 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ7 x j => if !Done j && !b j then ExtW2 (τ7.2.2 j) x else rDef
  have hStep8 := tvd_append_alice_to_bob_uniform μX μY T7 hT7
    (fun τ7 y => ExtY τ7.1.2 y) gA8 _ hStep7
  let T8 : SrcX × SrcY → FalseH8 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T7 p, gA8 (T7 p) p.1)
  have hT8 : IsRectMap T8 := isRectMap_alice hT7 gA8
  -- Assemble return witness!
  refine ⟨FalseH8 Hist SeedS1 QRest SeedS2 SeedR t, inferInstance, inferInstance, T8,
    fun τ8 y => ExtY τ8.1.1.2 y,
    fun τ8 y j => if DoneNext j then τ8.1.2.1 j else ExtY (τ8.2 j) (f j y),
    fun τ8 j => τ8.1.2.1 j,
    hT8, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cardinality bound `|Hist'| ≤ |Hist| * cglRoundHistFactor S1 Q S2 R t`
    simp only [FalseH8, FalseH7, FalseH6, FalseH5, FalseH4, FalseH3, FalseH2, FalseH1,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Fintype.card Hist)
      (nat_pow_le_factor S1 Q S2 R t (4 * t + 2) (2 * t) (2 * t + 1) (6 * t + 3)
        hS1_pos hQ_pos hS2_pos hR_pos (by omega) (by omega) (by omega) (by omega)))
    rw [mul_pow]; ring
  · intro p; rfl
  · intro p j
    dsimp only
    unfold cglFullStep2
    rw [← hBar_tamp p j]
    unfold cglHalfStep2 DoneNext
    by_cases hd : Done j = true
    · have hqeq : qBarTampBob (T4 p) p.2 j = qBarDone (T3 p) j := by
        unfold qBarTampBob; simp [hd]; rfl
      rw [hqeq]
      simp only [hd, Bool.true_or, ↓reduceIte, T8, T7, gB7, T6, T5, T4, gA4, rSelOf]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, hbj, Bool.false_or, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          ↓reduceIte, T8, gA8, T7, gB7, T6, gA6, T5, lB5]
      · simp only [hdf, hbj, Bool.false_or, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, T8, T7, gB7, T6, gA6, T5, lB5]
  · intro p j hj; simp [DoneNext, hj]
  · -- TVD arithmetic bound!
    have hcard_le : ∀ (a b c d : ℕ), a ≤ 10 * (t + 1) → b ≤ 10 * (t + 1) →
        c ≤ 10 * (t + 1) → d ≤ 10 * (t + 1) →
        ((Fintype.card Hist * (S1 ^ a * Q ^ b * S2 ^ c * R ^ d) : ℕ) : ℝ) ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      intro a b c d ha hb hc hd
      exact_mod_cast Nat.mul_le_mul hH (nat_pow_le_factor S1 Q S2 R t a b c d hS1_pos hQ_pos hS2_pos hR_pos ha hb hc hd)
    have hM0 : (Fintype.card Hist : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have := hcard_le 0 0 0 0 (by omega) (by omega) (by omega) (by omega); simpa using this
    have hM1 : (Fintype.card (FalseH1 Hist SeedS1 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH1 Hist SeedS1 SeedR t) = Fintype.card Hist * (S1 ^ 1 * Q ^ 0 * S2 ^ 0 * R ^ t) := by
        simp only [FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM3 : (Fintype.card (FalseH3 Hist SeedS1 QRest SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH3 Hist SeedS1 QRest SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 1) * Q ^ t * S2 ^ 0 * R ^ (2 * t + 1)) := by
        simp only [FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM5 : (Fintype.card (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (3 * t + 2) * Q ^ t * S2 ^ t * R ^ (4 * t + 2)) := by
        simp only [FalseH5, FalseH4, FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM6 : (Fintype.card (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (3 * t + 2) * Q ^ t * S2 ^ (t + 1) * R ^ (5 * t + 2)) := by
        simp only [FalseH6, FalseH5, FalseH4, FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hS2_ge1 : (1 : ℝ) ≤ (S2 : ℝ) := by exact_mod_cast hS2_pos
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
    have hS2t : (1 : ℝ) ≤ (S2 : ℝ) ^ t := one_le_pow₀ hS2_ge1
    have hRt : (R : ℝ) ^ t ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) := by
      have h1 : (R : ℝ) ^ t ≤ (R : ℝ) ^ (2 * t) := pow_le_pow_right₀ hR_ge1 (by omega)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (R : ℝ) by positivity) (2 * t)]
    have hR2t : (R : ℝ) ^ t * (R : ℝ) ^ t = (R : ℝ) ^ (2 * t) := by rw [← pow_add, two_mul]
    have hS1t1 : (S1 : ℝ) * (S2 : ℝ) ^ t * (S1 : ℝ) ^ t = (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t := by
      rw [pow_succ']; ring
    have hM0' := mul_le_mul_of_nonneg_right hM0 hδT.le
    have hM1' := mul_le_mul_of_nonneg_right hM1 hδT.le
    have hM3' := mul_le_mul_of_nonneg_right hM3 hδT.le
    have hM5' := mul_le_mul_of_nonneg_right hM5 hδT.le
    have hM6' := mul_le_mul_of_nonneg_right hM6 hδT.le
    have hRt' := mul_le_mul_of_nonneg_right hRt hδL.le
    have hR2t' : (S2 : ℝ) ^ t * ((R : ℝ) ^ t * (R : ℝ) ^ t * δ_L) =
        (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by rw [hR2t]; ring
    have hS1t1' : (S1 : ℝ) * (S2 : ℝ) ^ t * (S1 : ℝ) ^ t * δ_Q =
        (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q := by rw [hS1t1]
    have hHM_nn : (0 : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := by positivity
    have hL1_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t * δ_L := by positivity
    have hL2_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t * δ_L := by positivity
    have hL3_nn : (0 : ℝ) ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by positivity
    have hC1 : (Fintype.card (Fin t → SeedR) : ℝ) = (R : ℝ) ^ t := by simp [R]
    have hC2 : (Fintype.card (Fin t → SeedS1) : ℝ) = (S1 : ℝ) ^ t := by simp [S1]
    have hC3 : (Fintype.card (Fin t → SeedS2) : ℝ) = (S2 : ℝ) ^ t := by simp [S2]
    have hC4 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t := by simp [S1, Q]
    have hC5 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t := by simp [S1, Q, S2]
    have hC6 : (Fintype.card ((Fin t → SeedR) × (Fin t → SeedR)) : ℝ) =
        (R : ℝ) ^ t * (R : ℝ) ^ t := by simp [R]
    have hC7 : (Fintype.card (SeedS1 × (Fin t → SeedS2)) : ℝ) =
        (S1 : ℝ) * (S2 : ℝ) ^ t := by simp [S1, S2]
    simp only [cglRoundDelta]
    rw [hC1, hC2, hC3, hC4, hC5, hC6, hC7] at hStep8
    have hQtot : ((S1 * Q : ℕ) : ℝ) = (S1 : ℝ) * (Q : ℝ) := Nat.cast_mul S1 Q
    rw [hQtot]
    refine le_trans hStep8 ?_
    linarith only [hM0', hM1', hM3', hM5', hM6', hRt', hR2t', hS1t1',
      hHM_nn, hL1_nn, hL2_nn, hL3_nn, hη, hεW1, hεQ, hεW2, hεY]

/-- **Unified Single-Round CGL16 Flip-Flop Lemma** (for arbitrary `b₀ : Bool`). -/
theorem cgl_fullRound_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (f : Fin t → SrcY → SrcY) (b₀ : Bool) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 b₀ (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || (b j != b₀)) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  cases b₀
  · simpa using cgl_fullRound_false_tvd μX μY ExtW1 ExtQ ExtW2 ExtY f b Done T hT
      qBob qTampBob qDone hDone_eq H_max hH kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η
      hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY hQ
  · simpa using cgl_fullRound_true_tvd μX μY ExtW1 ExtQ ExtW2 ExtY f b Done T hT
      qBob qTampBob qDone hDone_eq H_max hH kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η
      hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY hQ

/-- **Main `a`-Round `t`-Non-Malleable Security Theorem of CGL16 Flip-Flop (`cglIter2`)**:
Starting from an initial Bob-computed state `q₀` (`η₀`-close to uniform given `T₀`) and
initial Bob-computed tampered states `qTamp₀ j` (for `j : Fin t`), if `∀ j : Fin t, adv j ≠ adv₀`,
then after `a` rounds of `cglIter2`, the honest final state `q_a` is within TVD
`3^a * (η₀ + cglRoundDelta ...)` of uniform jointly with ALL `t` tampered final states
`(q_a^{(j)})_{j ∈ Fin t}`!! -/
theorem cgl_iter_nm_tvd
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
    FinDist.tvd
      ((μX.prod μY).map (fun p => (qTamp p, qHon p)))
      (((μX.prod μY).map qTamp).prod FinDist.univUniform) ≤
    (3 : ℝ) ^ a * (η₀ + Δ) := by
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
    _, _, hhon_a, htamp_a, hdone_a, htvd_a⟩ := hind a (le_refl a)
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
  -- Apply Data Processing Inequality (`FinDist.tvd_map_le`) via `proj (τ, q) = (qDone_a τ, q)`!
  let proj : Hist_a × (SeedS1 × QRest) → (Fin t → SeedS1 × QRest) × (SeedS1 × QRest) :=
    fun p => (qDone_a p.1, p.2)
  have hL : ((μX.prod μY).map (fun p => (T_a p, qBob_a (T_a p) p.2))).map proj =
      (μX.prod μY).map (fun p => (qTamp p, qHon p)) := by
    rw [finDist_map_comp]
    congr 1; funext p; simp only [Function.comp_apply, proj]
    exact Prod.ext (funext (fun j => (hall_done p j).symm)) (hhon_eq p).symm
  have hR : (((μX.prod μY).map T_a).prod (FinDist.univUniform (α := SeedS1 × QRest))).map proj =
      ((μX.prod μY).map qTamp).prod (FinDist.univUniform (α := SeedS1 × QRest)) := by
    have h1 := map_prod_fst ((μX.prod μY).map T_a) (FinDist.univUniform (α := SeedS1 × QRest)) qDone_a
    have h2 : ((μX.prod μY).map T_a).map qDone_a = (μX.prod μY).map qTamp := by
      rw [finDist_map_comp]
      congr 1; funext p; exact funext (fun j => (hall_done p j).symm)
    rw [← h2]; exact h1
  calc FinDist.tvd ((μX.prod μY).map (fun p => (qTamp p, qHon p)))
        (((μX.prod μY).map qTamp).prod FinDist.univUniform)
      = FinDist.tvd (((μX.prod μY).map (fun p => (T_a p, qBob_a (T_a p) p.2))).map proj)
          ((((μX.prod μY).map T_a).prod FinDist.univUniform).map proj) := by rw [hL, hR]
    _ ≤ FinDist.tvd ((μX.prod μY).map (fun p => (T_a p, qBob_a (T_a p) p.2)))
          (((μX.prod μY).map T_a).prod FinDist.univUniform) := FinDist.tvd_map_le _ _ proj
    _ ≤ (3 : ℝ) ^ a * η₀ + (((3 : ℝ) ^ a - 1) / 2) * Δ := htvd_a
    _ ≤ (3 : ℝ) ^ a * (η₀ + Δ) := by
        have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ a := by positivity
        nlinarith

end Erdos78CZ16

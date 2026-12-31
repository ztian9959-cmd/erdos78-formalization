module

public import AG_FullRectangle
public import AG_FullScale
public import AG_ExplicitEquiv

@[expose] public section


/-!
# AG_ExplicitColor: 100% Explicit Coloring `explicitColor` & Adjacency `explicitAdj`

Eliminates ALL remaining `Fintype.equivOfCardEq` and existential `∃ color` witnesses from
`Mod2y31_SharedSpaces`..`AG_FullRectangle`, producing:
1. `explicitPrime P`: least prime `p` with `2^P < p ≤ 2 * 2^P`.
2. `explicitFourExt`: explicit Trevisan extractors `W, Q, V, G` over `Fin (2^...)` using bit-slicing.
3. `explicitRow`: explicit inner row function `Fin (2^WX) → Fin (2^(n^40)) → Bool` (LSB of `publicOutput`).
4. `explicitColor`: explicit two-source rectangle disperser `Fin (2^WX) → Fin (2^Z_bits) → Bool`.
5. `explicitAdj : List Bool × ℕ × ℕ → Bool`: single uniform total adjacency function for all `N`.
6. `explicitAdj_instances`: `∀ᶠ N in atTop, Nonempty (GraphInstance N ⌈2^(log(log N))^140⌉₊ explicitAdj)`.
-/

open scoped BigOperators
open Filter Real

namespace Erdos78CZ16

section ExplicitPrime

/-- Least prime strictly greater than `2^P` (guaranteed `≤ 2 * 2^P` by Bertrand's postulate). -/
noncomputable def explicitPrime (P : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (2 ^ P) (by positivity))

lemma explicitPrime_spec (P : ℕ) :
    (explicitPrime P).Prime ∧ 2 ^ P < explicitPrime P ∧ explicitPrime P ≤ 2 * 2 ^ P :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ P) (by positivity))

end ExplicitPrime

section ExplicitInnerExtractors

/-- Explicit bit-slicing transport of `trevisanExt` to concrete `Fin (2^...)` spaces
(zero `Fintype.equivOfCardEq`). -/
noncomputable def explicitTrevisanBitExt (i w m : ℕ) (hw : 0 < w) (hd : 2 * 3 ^ i ∣ w)
    (hm : m ≤ (2 ^ (2 * 3 ^ designIndex (2 * 3 ^ i))) ^ (32 + 1)) :
    Fin (2 ^ seedWidth (2 * 3 ^ i)) → Fin (2 ^ w) → Fin (2 ^ m) :=
  let D := w / (2 * 3 ^ i) - 1
  have hD_eq : w = (D + 1) * (2 * 3 ^ i) := by
    have hdiv := Nat.div_mul_cancel hd
    have hq_pos : 0 < w / (2 * 3 ^ i) := by
      rcases hd with ⟨q, hq⟩
      have hpos : 0 < 2 * 3 ^ i := by positivity
      rw [hq, Nat.mul_div_cancel_left _ hpos]
      cases q with
      | zero => simp at hq; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D]
    rw [Nat.sub_add_cancel hq_pos, hdiv]
  let eS := natToBitsEquiv (seedWidth (2 * 3 ^ i))
  let eX := (finPow2Cast hD_eq).trans (finPow2BinFieldVecEquiv i (D + 1))
  let eO := (finPow2BoolEquiv m).symm
  fun s x => eO (trevisanExt i D m _
    (trevisanDesignBinField (designIndex (2 * 3 ^ i)) 32 m _ (design_lower _) hm)
    (eS s) (eX x))

lemma explicitTrevisanBitExt_strong (k i w m K g : ℕ)
    (hw : 0 < w) (hd : 2 * 3 ^ i ∣ w)
    (hl : outerN k ≤ 2 * 3 ^ i)
    (hm_le : m ≤ (outerN k) ^ 32)
    (hD_le : w / (2 * 3 ^ i) - 1 ≤ 2 ^ (2 * outerDx k))
    (hc : 2 * outerDx k + 5 + 4 * g ≤ 2 * 3 ^ i)
    (he : m * 2 ^ 32 + 5 + 5 * g ≤ K) :
    IsStrongSeededExt
      (explicitTrevisanBitExt i w m hw hd (block_capacity _ _ _ hl hm_le))
      (K : ℝ) (bitError m g) := by
  unfold explicitTrevisanBitExt bitError
  let D := w / (2 * 3 ^ i) - 1
  have hreal : (D : ℝ) ≤ (2 : ℝ) ^ (((2 * 3 ^ i : ℕ) : ℝ) - 5 - 4 * (g : ℝ)) := by
    have h1 : (D : ℝ) ≤ (2 : ℝ) ^ (2 * outerDx k) := by exact_mod_cast hD_le
    have h2 : ((2 * outerDx k : ℕ) : ℝ) + 5 + 4 * (g : ℝ) ≤ ((2 * 3 ^ i : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [← Real.rpow_natCast] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hbase := trevisan_bits i D m (designIndex (2 * 3 ^ i)) 32
    (design_lower _) (block_capacity _ _ _ hl hm_le) (K : ℝ) (g : ℝ)
    (by exact_mod_cast he) hreal
  exact strong_relabel _ _ _ hbase

lemma seedWidth_le_pow32 (k : ℕ) (hk : 46 ≤ k) :
    seedWidth (outerN k) ≤ (outerN k) ^ 32 := by
  have hn : 2 ^ 33 ≤ outerN k := inner_large k hk
  have hp : 0 < outerN k := by omega
  have h4 : 16 * (outerN k) ^ 4 ≤ (outerN k) ^ 5 := by
    rw [show 5 = 4 + 1 by decide, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (inner_seed_sizes k).2.2.trans (h4.trans (Nat.pow_le_pow_right hp (by decide)))

/-- Explicit `W` extractor: `Fin (2^a) → Fin (2^WX) → Fin (2^r)`. -/
noncomputable def explicitW (k : ℕ) (hk : 46 ≤ k) :
    Fin (2 ^ seedWidth (wideField k)) →
    Fin (2 ^ (wideField k * 2 ^ (outerDx k))) →
    Fin (2 ^ seedWidth (outerN k)) :=
  explicitTrevisanBitExt (7 * k) (wideField k * 2 ^ (outerDx k)) (seedWidth (outerN k))
    (by unfold wideField; positivity) (dvd_mul_right _ _)
    (block_capacity _ _ _ (wide_ge k) (seedWidth_le_pow32 k hk))

/-- Explicit `V` extractor: `Fin (2^r) → Fin (2^WX) → Fin (2^r)`. -/
noncomputable def explicitV (k : ℕ) (hk : 46 ≤ k) :
    Fin (2 ^ seedWidth (outerN k)) →
    Fin (2 ^ (wideField k * 2 ^ (outerDx k))) →
    Fin (2 ^ seedWidth (outerN k)) :=
  explicitTrevisanBitExt k (wideField k * 2 ^ (outerDx k)) (seedWidth (outerN k))
    (by unfold wideField; positivity) (inner_spaces k hk).2.1
    (block_capacity _ _ _ le_rfl (seedWidth_le_pow32 k hk))

/-- Explicit bit-slicing equivalence `Fin (2^a) × Fin (2^(n^32 - a)) ≃ Fin (2^(n^32))`. -/
noncomputable def explicitPDEquiv (k : ℕ) (hk : 46 ≤ k) :
    Fin (2 ^ seedWidth (wideField k)) × Fin (2 ^ ((outerN k) ^ 32 - seedWidth (wideField k))) ≃
      Fin (2 ^ ((outerN k) ^ 32)) :=
  (finPow2ProdEquiv _ _).symm.trans (finPow2Cast (Nat.add_sub_of_le (inner_spaces k hk).1))

/-- Explicit `Q` extractor: `Fin (2^r) → (Fin (2^a) × Fin (2^(n^32 - a))) → Fin (2^r)`. -/
noncomputable def explicitQ (k : ℕ) (hk : 46 ≤ k) :
    Fin (2 ^ seedWidth (outerN k)) →
    (Fin (2 ^ seedWidth (wideField k)) × Fin (2 ^ ((outerN k) ^ 32 - seedWidth (wideField k)))) →
    Fin (2 ^ seedWidth (outerN k)) :=
  fun s pd =>
    explicitTrevisanBitExt k ((outerN k) ^ 32) (seedWidth (outerN k))
      (by unfold outerN; positivity) (inner_spaces k hk).2.2.1
      (block_capacity _ _ _ le_rfl (seedWidth_le_pow32 k hk))
      s (explicitPDEquiv k hk pd)

/-- Explicit `G` extractor: `Fin (2^r) → Fin (2^(n^40)) → (Fin (2^a) × Fin (2^(n^32 - a)))`. -/
noncomputable def explicitG (k : ℕ) (hk : 46 ≤ k) :
    Fin (2 ^ seedWidth (outerN k)) →
    Fin (2 ^ ((outerN k) ^ 40)) →
    (Fin (2 ^ seedWidth (wideField k)) × Fin (2 ^ ((outerN k) ^ 32 - seedWidth (wideField k)))) :=
  fun s y =>
    (explicitPDEquiv k hk).symm
      (explicitTrevisanBitExt k ((outerN k) ^ 40) ((outerN k) ^ 32)
        (by unfold outerN; positivity) (inner_spaces k hk).2.2.2
        (block_capacity _ _ _ le_rfl le_rfl) s y)

lemma explicitFourExt_strong (k : ℕ) (hk : 46 ≤ k) :
    let n := outerN k
    let r := seedWidth n
    let g := n / 10
    IsStrongSeededExt (explicitW k hk) ((n ^ 38 : ℕ) : ℝ) (bitError r (g + r * n + 2)) ∧
    IsStrongSeededExt (explicitQ k hk) ((n ^ 10 : ℕ) : ℝ) (bitError r g) ∧
    IsStrongSeededExt (explicitV k hk) ((n ^ 38 : ℕ) : ℝ) (bitError r g) ∧
    IsStrongSeededExt (explicitG k hk) ((n ^ 38 : ℕ) : ℝ) (bitError (n ^ 32) g) := by
  intro n r g
  obtain ⟨ha, hxdiv, hqdiv, hydiv⟩ := inner_spaces k hk
  obtain ⟨h1, h2, h3⟩ := four_entropy k hk
  obtain ⟨hs, hw_deg⟩ := inner_degree_bits k hk
  have hn : 2 ^ 33 ≤ n := inner_large k hk
  have hp : 0 < n := by omega
  have hr : r ≤ n ^ 32 := seedWidth_le_pow32 k hk
  have hdeg1 := (le_max_left _ _).trans (degree_envelope k hk)
  have hdeg2 := (le_max_right _ _).trans (degree_envelope k hk)
  have hdeg3 := (Nat.pow_le_pow_right hp (by decide : 32 ≤ 40)).trans hdeg2
  have hdiv_le : ∀ a b : ℕ, a / b - 1 ≤ a := fun a b => (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact explicitTrevisanBitExt_strong k (7 * k) _ r (n ^ 38) (g + r * n + 2)
      (by positivity) (dvd_mul_right _ _)
      (wide_ge k) hr ((hdiv_le _ _).trans hdeg1) hw_deg h1
  · have hq_base := explicitTrevisanBitExt_strong k k ((outerN k) ^ 32) r (n ^ 10) g
      (by unfold outerN; positivity) hqdiv le_rfl hr
      ((hdiv_le _ _).trans hdeg3) hs h2
    have hq_rel := strong_relabel (Equiv.refl _) (explicitPDEquiv k hk) (Equiv.refl _) hq_base
    exact hq_rel
  · exact explicitTrevisanBitExt_strong k k _ r (n ^ 38) g
      (by unfold wideField; positivity) hxdiv
      le_rfl hr ((hdiv_le _ _).trans hdeg1) hs
      (h2.trans (Nat.pow_le_pow_right hp (by decide)))
  · have hg_base := explicitTrevisanBitExt_strong k k ((outerN k) ^ 40) (n ^ 32) (n ^ 38) g
      (by unfold outerN; positivity) hydiv le_rfl le_rfl
      ((hdiv_le _ _).trans hdeg2) hs h3
    have hg_rel := strong_relabel (Equiv.refl _) (Equiv.refl _) (explicitPDEquiv k hk).symm hg_base
    exact hg_rel

end ExplicitInnerExtractors

section ExplicitRow

/-- Explicit injective encoding `Fin (2^(n^40)) ↪ (Fin (n^40 + 1) → BinField i)`:
embeds the `j`-th bit of `y` as `0` or `1` in `BinField i` (and `0` at index `n^40`). -/
noncomputable def explicitEnc (i n : ℕ) :
    Fin (2 ^ (n ^ 40)) ↪ (Fin (n ^ 40 + 1) → BinField i) where
  toFun y j :=
    if j.val < n ^ 40 then
      if (y.val / 2 ^ j.val) % 2 = 1 then (1 : BinField i) else 0
    else 0
  inj' := by
    intro y1 y2 heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n ^ 40
    · have h := congrFun heq ⟨j, by omega⟩
      dsimp only at h
      rw [if_pos hj, if_pos hj] at h
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      by_cases h1 : (y1.val / 2 ^ j) % 2 = 1 <;> by_cases h2 : (y2.val / 2 ^ j) % 2 = 1
      · simp [h1, h2]
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp [h1, h2]
    · push Not at hj
      have hlt1 : y1.val < 2 ^ j := lt_of_lt_of_le y1.isLt (Nat.pow_le_pow_right (by norm_num) hj)
      have hlt2 : y2.val < 2 ^ j := lt_of_lt_of_le y2.isLt (Nat.pow_le_pow_right (by norm_num) hj)
      rw [Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]

/-- Explicit injective advice bit-packing
`PublicTriple (i + 1) × BinField i ↪ (Fin (outerN (i + 8) / 256) → Bool)`. -/
noncomputable def explicitAdviceCode (i : ℕ) :
    PublicTriple (i + 1) × BinField i ↪ (Fin (outerN (i + 8) / 256) → Bool) :=
  let w1 := 2 * 3 ^ (i + 1)
  let w0 := 2 * 3 ^ i
  let hfit : 3 * w1 + w0 ≤ outerN (i + 8) / 256 := advice_fits i
  { toFun := fun ⟨⟨u1, u2, u3⟩, v⟩ idx =>
      if h1 : idx.val < w1 then
        zmod2BoolEquiv ((bitsToBinFieldEquiv (i + 1)).symm u1 ⟨idx.val, h1⟩)
      else if h2 : idx.val < 2 * w1 then
        zmod2BoolEquiv ((bitsToBinFieldEquiv (i + 1)).symm u2 ⟨idx.val - w1, by omega⟩)
      else if h3 : idx.val < 3 * w1 then
        zmod2BoolEquiv ((bitsToBinFieldEquiv (i + 1)).symm u3 ⟨idx.val - 2 * w1, by omega⟩)
      else if h4 : idx.val < 3 * w1 + w0 then
        zmod2BoolEquiv ((bitsToBinFieldEquiv i).symm v ⟨idx.val - 3 * w1, by omega⟩)
      else false
    inj' := by
      rintro ⟨⟨u1, u2, u3⟩, v⟩ ⟨⟨u1', u2', u3'⟩, v'⟩ heq
      have hU1 : u1 = u1' := (bitsToBinFieldEquiv (i + 1)).symm.injective (funext fun j => by
        have h := congrFun heq ⟨j.val, by omega⟩
        dsimp only at h
        rw [dif_pos j.isLt, dif_pos j.isLt] at h
        exact zmod2BoolEquiv.injective h)
      have hU2 : u2 = u2' := (bitsToBinFieldEquiv (i + 1)).symm.injective (funext fun j => by
        have h := congrFun heq ⟨w1 + j.val, by omega⟩
        dsimp only at h
        have ha : ¬ (w1 + j.val < w1) := by omega
        have hb : w1 + j.val < 2 * w1 := by omega
        rw [dif_neg ha, dif_neg ha, dif_pos hb, dif_pos hb] at h
        have hsub : (⟨w1 + j.val - w1, by omega⟩ : Fin w1) = j := Fin.ext (by dsimp; omega)
        rw [hsub] at h
        exact zmod2BoolEquiv.injective h)
      have hU3 : u3 = u3' := (bitsToBinFieldEquiv (i + 1)).symm.injective (funext fun j => by
        have h := congrFun heq ⟨2 * w1 + j.val, by omega⟩
        dsimp only at h
        have ha : ¬ (2 * w1 + j.val < w1) := by omega
        have hb : ¬ (2 * w1 + j.val < 2 * w1) := by omega
        have hc : 2 * w1 + j.val < 3 * w1 := by omega
        rw [dif_neg ha, dif_neg ha, dif_neg hb, dif_neg hb, dif_pos hc, dif_pos hc] at h
        have hsub : (⟨2 * w1 + j.val - 2 * w1, by omega⟩ : Fin w1) = j := Fin.ext (by dsimp; omega)
        rw [hsub] at h
        exact zmod2BoolEquiv.injective h)
      have hV : v = v' := (bitsToBinFieldEquiv i).symm.injective (funext fun j => by
        have h := congrFun heq ⟨3 * w1 + j.val, by omega⟩
        dsimp only at h
        have ha : ¬ (3 * w1 + j.val < w1) := by omega
        have hb : ¬ (3 * w1 + j.val < 2 * w1) := by omega
        have hc : ¬ (3 * w1 + j.val < 3 * w1) := by omega
        have hd : 3 * w1 + j.val < 3 * w1 + w0 := by omega
        rw [dif_neg ha, dif_neg ha, dif_neg hb, dif_neg hb, dif_neg hc, dif_neg hc,
          dif_pos hd, dif_pos hd] at h
        have hsub : (⟨3 * w1 + j.val - 3 * w1, by omega⟩ : Fin w0) = j := Fin.ext (by dsimp; omega)
        rw [hsub] at h
        exact zmod2BoolEquiv.injective h)
      subst hU1 hU2 hU3 hV; rfl }

/-- Explicit inner row function `explicitRow i hi : Fin (2^WX) → Fin (2^(n^40)) → Bool`
(LSB of `publicOutput` using purely explicit bit-slicing bijections). -/
noncomputable def explicitRow (i : ℕ) (hi : 46 ≤ i + 8) :
    Fin (2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8)))) →
    Fin (2 ^ ((outerN (i + 8)) ^ 40)) → Bool :=
  let k := i + 8
  let n := outerN k
  let a := seedWidth (wideField k)
  let p_pref : Fin (2 ^ (n ^ 40)) → Fin (2 ^ a) := binTruncProj (n ^ 40) a
  have ht : 6 * 3 ^ (i + 1) ≤ n ^ 40 := by
    have hn : 0 < n := by unfold n outerN; positivity
    apply le_trans _ ((pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (by decide : 1 ≤ 40)))
    unfold n outerN; rw [pow_add, pow_add]; omega
  let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (i + 1) :=
    fun y => explicitBinFieldSeedEquiv (i + 1) (binTruncProj (n ^ 40) (6 * 3 ^ (i + 1)) y)
  have hw : 2 * 3 ^ (i + 1) ∣ wideField k * 2 ^ (outerDx k) :=
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega : i + 1 ≤ 7 * k))) _
  let D := (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i + 1)) - 1
  have hD_eq : wideField k * 2 ^ (outerDx k) = (D + 1) * (2 * 3 ^ (i + 1)) := by
    have hdiv := Nat.div_mul_cancel hw
    have hq_pos : 0 < (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i + 1)) := by
      rcases hw with ⟨q, hq⟩
      have hpos : 0 < 2 * 3 ^ (i + 1) := by positivity
      rw [hq, Nat.mul_div_cancel_left _ hpos]
      cases q with
      | zero =>
        have hposX : 0 < wideField k * 2 ^ (outerDx k) := by unfold wideField; positivity
        rw [mul_zero] at hq; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D]; rw [Nat.sub_add_cancel hq_pos, hdiv]
  let eX := (finPow2Cast hD_eq).trans (finPow2BinFieldVecEquiv (i + 1) (D + 1))
  have hle : 2 * 3 ^ i ≤ 2 * 3 ^ (i + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  let point : PublicTriple (i + 1) → Fin (2 ^ (wideField k * 2 ^ (outerDx k))) → BinField i :=
    fun u z => shortPoint (i + 1) i D hle u (eX z)
  let W := explicitW k hi
  let Q := explicitQ k hi
  let V := explicitV k hi
  let G := explicitG k hi
  let enc := explicitEnc i n
  let code := explicitAdviceCode i
  fun x y => decide ((publicOutput p_pref W Q V G x y (code (pointAdvice pub point enc x y))).val % 2 = 1)

set_option maxHeartbeats 1200000 in
theorem explicitRow_good (i : ℕ) (hi : 46 ≤ i + 8) :
    let k := i + 8
    let n := outerN k
    let β := 1 / (2 : ℝ) ^ (n / 65536)
    ∀ μ : FinDist (Fin (2 ^ (wideField k * 2 ^ (outerDx k)))),
      μ.HasMinEntropy ((n ^ 40 : ℕ) : ℝ) →
      ∃ Bad : Finset (Fin (2 ^ (n ^ 40))),
        (Bad.card : ℝ) / Fintype.card (Fin (2 ^ (n ^ 40))) ≤ β ∧
        ∀ (M : ℕ) (s : Fin M → Fin (2 ^ (n ^ 40))) (G : Finset (Fin M)),
          Set.InjOn s (G : Set (Fin M)) →
          (∀ j ∈ G, s j ∉ Bad) →
          ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ n + 1 →
          ((μ.map (fun x j => explicitRow i hi x (s j))).restrict I).tvd FinDist.univUniform ≤
            ((n + 1 : ℕ) : ℝ) * β := by
  intro k n β μ hμ
  let a := seedWidth (wideField k)
  let r := seedWidth n
  let P := Fin (2 ^ a)
  let Dsp := Fin (2 ^ (n ^ 32 - a))
  let R := Fin (2 ^ r)
  have hP : Fintype.card P = 2 ^ a := Fintype.card_fin _
  have hD : Fintype.card Dsp = 2 ^ (n ^ 32 - a) := Fintype.card_fin _
  have hR : Fintype.card R = 2 ^ r := Fintype.card_fin _
  have hY : Fintype.card (Fin (2 ^ (n ^ 40))) = 2 ^ (n ^ 40) := Fintype.card_fin _
  have hn : 2 ^ 33 ≤ n := inner_large k hi
  have ha' : a ≤ n ^ 32 := (inner_spaces k hi).1
  have ha : a ≤ 16 * n ^ 28 := (inner_seed_sizes k).1
  have hl : 4 * n ^ 2 ≤ r := (inner_seed_sizes k).2.1
  have hr : r ≤ 16 * n ^ 4 := (inner_seed_sizes k).2.2
  have hr0 : 1 ≤ r := by
    have : 0 < n := by omega
    have : 0 < n ^ 2 := by positivity
    omega
  have hr' := (step_width n a r hn ha hr).1
  have ha40 : a ≤ n ^ 40 := ha'.trans (Nat.pow_le_pow_right (by omega) (by decide))
  let p_pref : Fin (2 ^ (n ^ 40)) → P := binTruncProj (n ^ 40) a
  have hp_unif : ∀ u : P, ((FinDist.univUniform (α := Fin (2 ^ (n ^ 40)))).map p_pref).prob u =
      1 / (Fintype.card P : ℝ) := by
    intro u
    rw [binTruncProj_map_univUniform (n ^ 40) a ha40]
    rfl
  have ht_pub : 6 * 3 ^ (i + 1) ≤ n ^ 40 := by
    have hn0 : 0 < n := by omega
    apply le_trans _ ((pow_one n).symm.le.trans (Nat.pow_le_pow_right hn0 (by decide : 1 ≤ 40)))
    unfold n outerN; rw [pow_add, pow_add]; omega
  let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (i + 1) :=
    fun y => explicitBinFieldSeedEquiv (i + 1) (binTruncProj (n ^ 40) (6 * 3 ^ (i + 1)) y)
  have hw : 2 * 3 ^ (i + 1) ∣ wideField k * 2 ^ (outerDx k) :=
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega : i + 1 ≤ 7 * k))) _
  let D := (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i + 1)) - 1
  have hD_eq : wideField k * 2 ^ (outerDx k) = (D + 1) * (2 * 3 ^ (i + 1)) := by
    have hdiv := Nat.div_mul_cancel hw
    have hq_pos : 0 < (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i + 1)) := by
      rcases hw with ⟨q, hq⟩
      have hpos : 0 < 2 * 3 ^ (i + 1) := by positivity
      rw [hq, Nat.mul_div_cancel_left _ hpos]
      cases q with
      | zero =>
        have hposX : 0 < wideField k * 2 ^ (outerDx k) := by unfold wideField; positivity
        rw [mul_zero] at hq; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D]; rw [Nat.sub_add_cancel hq_pos, hdiv]
  let eX := (finPow2Cast hD_eq).trans (finPow2BinFieldVecEquiv (i + 1) (D + 1))
  have hle : 2 * 3 ^ i ≤ 2 * 3 ^ (i + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  let point : PublicTriple (i + 1) → Fin (2 ^ (wideField k * 2 ^ (outerDx k))) → BinField i :=
    fun u z => shortPoint (i + 1) i D hle u (eX z)
  have hpoint : IsStrongSeededExt (fun y => point (pub y)) ((n ^ 40 : ℕ) : ℝ)
      ((1 / (2 : ℝ) ^ (n / 32768)) / 4) := by
    let eY_split : Fin (2 ^ (n ^ 40)) ≃
        Fin (2 ^ (n ^ 40 - 6 * 3 ^ (i + 1))) × PublicTriple (i + 1) :=
      (finPow2Cast (Nat.sub_add_cancel ht_pub).symm).trans
        ((finPow2ProdEquiv (n ^ 40 - 6 * 3 ^ (i + 1)) (6 * 3 ^ (i + 1))).trans
          (Equiv.prodCongr (Equiv.refl _) (explicitBinFieldSeedEquiv (i + 1))))
    have hpub_eq : ∀ y, pub y = (eY_split y).2 := by
      intro y
      simp only [pub, eY_split, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
        finPow2ProdEquiv, Equiv.coe_fn_mk, binTruncProj, finPow2Cast, finCongr_apply, Fin.val_cast]
    have hdeg : D ≤ wideField k * 2 ^ (outerDx k) :=
      (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    intro ν hν
    have hrel := strong_relabel eY_split eX (Equiv.refl _)
      (short_point_full (Z := Fin (2 ^ (n ^ 40 - 6 * 3 ^ (i + 1)))) (i + 1) i D hle ((n ^ 40 : ℕ) : ℝ))
      ν hν
    have hfun : (fun y x => (Equiv.refl _) (shortPoint (i + 1) i D hle (eY_split y).2 (eX x))) =
        (fun y => point (pub y)) := by
      funext y x; simp [point, hpub_eq]
    rw [hfun] at hrel
    exact hrel.trans (native_point_cost i D hi hdeg)
  obtain ⟨hW, hQ, hV, hG⟩ := explicitFourExt_strong k hi
  let W := explicitW k hi
  let Q := explicitQ k hi
  let V := explicitV k hi
  let G := explicitG k hi
  let enc := explicitEnc i n
  let code := explicitAdviceCode i
  let out : Fin (2 ^ (wideField k * 2 ^ (outerDx k))) → Fin (2 ^ (n ^ 40)) → R :=
    fun x y => publicOutput p_pref W Q V G x y (code (pointAdvice pub point enc x y))
  have hout : ∀ f : Fin n → Fin (2 ^ (n ^ 40)) → Fin (2 ^ (n ^ 40)), (∀ j y, f j y ≠ y) →
      gapToUniform (μ.prod FinDist.univUniform)
        (fun z => ((z.2, fun j => out z.1 (f j z.2)), out z.1 z.2)) ≤
          1 / (2 : ℝ) ^ (n / 32768) := by
    intro f hne
    let prec := ((n / 32 : ℕ) : ℝ)
    let E := (2 : ℝ) ^ (-prec)
    let K := ((n ^ 40 : ℕ) : ℝ)
    let kk := ((n ^ 39 : ℕ) : ℝ)
    let kk' := ((n ^ 38 : ℕ) : ℝ)
    have hk : kk' ≤ kk := by
      unfold kk' kk
      exact_mod_cast (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 38 ≤ 39))
    have hν : (FinDist.univUniform (α := Fin (2 ^ (n ^ 40)))).HasMinEntropy K := by
      intro y
      change 1 / (Fintype.card (Fin (2 ^ (n ^ 40))) : ℝ) ≤ (2 : ℝ) ^ (-((n ^ 40 : ℕ) : ℝ))
      rw [hY, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp [n]
    obtain ⟨ht, hinit⟩ := tau_init P n r hn hr' prec le_rfl
    obtain ⟨hdx, hxy⟩ := tau_entropy n r hn hr' K le_rfl
    have hrefresh := tau_refresh P n a hn ha' hP prec le_rfl
    obtain ⟨w, hu, hw_pos, hq, hstep⟩ := joint_step P Dsp R n a r (n / 256) (by omega) hn ha hr
      hP hD hR prec le_rfl
    have herr := tau_final P Dsp R (PublicTriple (i + 1)) (BinField i) n a r (n ^ 40) (2 * 3 ^ i)
      hn ha hr hl hP hD hR (binField_card i) le_rfl
      (by unfold n outerN; rw [pow_add]; omega) code _ le_rfl
    exact (point_public_bound p_pref W Q V G f μ pub point enc enc.injective code code.injective hne
      kk kk kk' kk' ((n ^ 10 : ℕ) : ℝ) (smooth35 n) (smooth35 n) w
      (bitError r (n / 10 + r * n + 2)) (bitError r (n / 10)) (bitError r (n / 10)) (bitError (n ^ 32) (n / 10))
      (1 / tau37 n r) (E / 4 / Fintype.card P) (E / 4 / Fintype.card (Fin n → P))
      (by positivity) (by unfold E; positivity) (by unfold E; positivity) hu hu hw_pos
      (by unfold bitError; positivity) (by unfold bitError; positivity)
      (by unfold bitError; positivity) (by unfold bitError; positivity)
      hk hrefresh hxy hxy hq hW hQ hV hG K K (tau37 n r) prec ht rfl hμ hν hdx hdx hp_unif hinit
      (hstep.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) _ hpoint).trans herr
  -- Balanced LSB projection on R = Fin (2^r)
  let bit : R → Bool := fun z => decide (z.val % 2 = 1)
  have hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform := by
    let eR : R ≃ Bool × Fin (2 ^ (r - 1)) :=
      ((finPow2Cast (Nat.sub_add_cancel hr0).symm).trans
        (finPow2ProdEquiv (r - 1) 1)).trans
        ((Equiv.prodComm _ _).trans
          (Equiv.prodCongr
            { toFun := fun b : Fin (2 ^ 1) => decide (b.val = 1)
              invFun := fun b : Bool => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
              left_inv := fun b => by fin_cases b <;> decide
              right_inv := fun b => by cases b <;> decide }
            (Equiv.refl _)))
    have hbit_eq : bit = fun z => (eR z).1 := by
      funext z
      simp only [bit, eR, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
        Prod.swap, Prod.map_fst, finPow2ProdEquiv, Equiv.coe_fn_mk, finPow2Cast, pow_one]
      rfl
    rw [hbit_eq]
    exact balanced_bit eR
  have hNontrivY : Nontrivial (Fin (2 ^ (n ^ 40))) := by
    have h2 : 2 ≤ 2 ^ (n ^ 40) := by
      have : 1 ≤ n ^ 40 := Nat.one_le_pow 40 n (by omega)
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n ^ 40) := Nat.pow_le_pow_right (by decide) this
    exact Fin.nontrivial_iff_two_le.mpr h2
  obtain ⟨Bad, hb, hg⟩ := good_seed_bits μ out bit hbit n _ β (by unfold β; positivity) hout
  refine ⟨Bad, hb.trans (outer_density n _ le_rfl), ?_⟩
  intro M s Gset hinj havoid
  exact good_rows_restrict μ (explicitRow i hi) s Gset hinj β
    (by unfold β; positivity) (fun j hj => hg _ (havoid j hj))

end ExplicitRow

section ExplicitColorAndAdj

/-- Explicit two-source rectangle disperser `explicitColorOf i hi` for every scale `k = i + 8 ≥ 210`
(zero `Fintype.equivOfCardEq`, zero `Classical.choose` over colorings). -/
lemma explicitColorOf_hW (P l p w n : ℕ) (hn : 0 < n)
    (hw : w ≤ 2 ^ Nat.clog 2 P) (hp : p < 2 ^ (P + 2))
    (hr : Nat.clog 2 (n + 1) + (P + 3) * (32 * 2 ^ l + 1) ≤ n / 65536) :
    Nat.clog 2 (w * p) ≤ n ^ 40 := by
  have h1 : (P + 3) * (32 * 2 ^ l + 1) ≤ n / 65536 := le_trans (Nat.le_add_left _ _) hr
  have h2_le : 2 ≤ 32 * 2 ^ l + 1 := by
    have hpow : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    omega
  have h2n : (P + 3) * 2 ≤ n := (Nat.mul_le_mul_left (P + 3) h2_le).trans (h1.trans (Nat.div_le_self n 65536))
  have h3 : n ≤ n ^ 40 :=
    (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (by norm_num))
  have hclog : Nat.clog 2 P ≤ P :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hfit : Nat.clog 2 P + P + 2 ≤ n ^ 40 := by
    clear hr h1 h2_le
    omega
  apply (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr
  refine (Nat.mul_le_mul hw hp.le).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hfit

noncomputable def explicitColorOf (i : ℕ) (hi : 210 ≤ i + 8) :
    Fin (2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8)))) →
    Fin (2 ^ guvInputBits (fullNMin (i + 8)) ((outerN (i + 8)) ^ 40) (fullE (i + 8))) → Bool :=
  let k := i + 8
  have hk46 : 46 ≤ i + 8 := by omega
  let n := outerN k
  let P := fullP k
  let d := fullD k
  let l := loss45 P d
  let w := P - l
  let p := explicitPrime P
  let e := fullE k
  let N_min := fullNMin k
  have hok := full_params_ok k hi
  have hsl : guvSlackCond N_min (n ^ 40) e := hok.2.1
  have hprime := explicitPrime_spec P
  haveI : Fact p.Prime := ⟨hprime.1⟩
  have hw_pos : 0 < w := by
    have hgap : gap45 P d ≤ P := hok.2.2.2.2.1
    have hl_le : l + d + 3 ≤ gap45 P d := Nat.le_add_right _ _
    omega
  have hp_lt : p < 2 ^ (P + 2) := by rw [pow_add]; omega
  have ha_le : w ≤ 2 ^ Nat.clog 2 P := (Nat.sub_le P l).trans (Nat.le_pow_clog (by decide) P)
  have hW : Nat.clog 2 (w * p) ≤ n ^ 40 :=
    explicitColorOf_hW P l p w n (by unfold n outerN; positivity) ha_le hp_lt hok.2.2.2.2.2.2
  let L := n ^ 40 - Nat.clog 2 (w * p)
  let S := 2 ^ guvSeedBits N_min (n ^ 40) e
  haveI : NeZero S := ⟨by positivity⟩
  let E := guvTargetExt N_min (n ^ 40) e hsl
  let Ext : Fin (w * p) → Fin (2 ^ guvInputBits N_min (n ^ 40) e) → Fin (2 ^ L) :=
    fun r y => binTruncProj (n ^ 40) L (E (rowSeed40 S r.val) y)
  let pack := packNonPow2 (w * p) (n ^ 40) hW
  let row := explicitRow i hk46
  fun x y => depth3ResilientBool (rsPartIndexed p d w) (fun r => row x (pack (r, Ext r y)))

set_option maxHeartbeats 1500000 in
theorem explicitColorOf_disperses (i : ℕ) (hi : 210 ≤ i + 8) :
    let k := i + 8
    let n := outerN k
    let Z_bits := guvInputBits (fullNMin k) (n ^ 40) (fullE k)
    wideField k * 2 ^ (outerDx k) ≤ Z_bits ∧
    ∀ A : Finset (Fin (2 ^ (wideField k * 2 ^ (outerDx k)))), 2 ^ (n ^ 40) ≤ A.card →
    ∀ B : Finset (Fin (2 ^ Z_bits)), 2 ^ (n ^ 42) ≤ B.card → ∀ c : Bool,
    ∃ x ∈ A, ∃ y ∈ B, explicitColorOf i hi x y = c := by
  intro k n Z_bits
  have hok := full_params_ok k hi
  refine ⟨hok.1, ?_⟩
  have hk46 : 46 ≤ i + 8 := by omega
  let P := fullP k
  let d := fullD k
  let l := loss45 P d
  let g := gap45 P d
  let w := P - l
  let b := P - g
  let s₀ := 32 * 2 ^ l
  let e := fullE k
  let N_min := fullNMin k
  let K := n ^ 42
  let p := explicitPrime P
  obtain ⟨prime, hp, hu⟩ := explicitPrime_spec P
  have : Fact p.Prime := ⟨prime⟩
  have hgP : g ≤ P := hok.2.2.2.2.1
  have hbound : l + d + 3 ≤ g := Nat.le_add_right _ _
  have hw : 1 ≤ w := by omega
  have hdw : d ≤ w := by omega
  have : NeZero (w * p) := ⟨by have := prime.pos; positivity⟩
  have hpu : p < 2 ^ (P + 2) := by rw [pow_add]; omega
  have hwp : w ≤ p := by have : P < 2 ^ P := Nat.lt_two_pow_self; omega
  have ha : w ≤ 2 ^ Nat.clog 2 P := (Nat.sub_le P l).trans (Nat.le_pow_clog (by decide) P)
  have hr : Nat.clog 2 (n + 1) + (P + 3) * (s₀ + 1) ≤ n / 65536 := hok.2.2.2.2.2.2
  have h1 : (P + 3) * (s₀ + 1) ≤ n / 65536 := by omega
  have h2 : P + 3 ≤ n / 65536 := (Nat.le_mul_of_pos_right _ (by omega)).trans h1
  have hn_pos : 0 < n := by unfold n outerN; positivity
  have h3 : n ≤ n ^ 40 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn_pos (by decide))
  have hW : Nat.clog 2 (w * p) ≤ n ^ 40 := by
    have hclog : Nat.clog 2 P ≤ P :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    refine (Nat.mul_le_mul ha hpu.le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : (P + 2) * d + 3 ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  have hq : 4 * (2 ^ d * 2 ^ b) ≤ 2 ^ w := by
    rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : ((P + 2) * d + 2) * 2 ^ w + 2 ^ d * 2 ^ b ≤ p := by
    have h : ((P + 2) * d + 3) * 2 ^ w ≤ 2 ^ P := by
      refine (Nat.mul_le_mul_right _ hlo).trans ?_
      rw [← pow_add, show l + w = P by omega]
    rw [show (P + 2) * d + 3 = (P + 2) * d + 2 + 1 by omega, Nat.succ_mul] at h
    omega
  have hm : 16 * p ≤ (s₀ + 1) * 2 ^ w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 32 * 2 ^ l ≤ s₀ + 1 by unfold s₀; omega))
    rw [mul_assoc, ← pow_add, show l + w = P by omega]; omega
  have hr_pow : p ^ d ≤ 2 ^ ((P + 2) * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hpu.le _
  have herr_rs : Nat.clog 2 (n + 1) + (P + 2) * (s₀ + 1) + (s₀ + 1) ≤ n / 65536 := by
    rw [show P + 3 = P + 2 + 1 by omega, Nat.succ_mul] at hr; omega
  obtain ⟨low, high⟩ := rs_tails43 p d w (s₀ + 1) (2 ^ b) ((P + 2) * d)
    (((n + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (n / 65536)))
    (by positivity) hw hdw (by omega) (by omega) hr_pow hc hm hq (rs_error43 n p _ _ hpu herr_rs)
  have h4 : P < g * (d + 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)).mp (by unfold g gap45; omega)
  have h5 : b * (d + 1) < P * d := by
    have h6 : b + g = P := Nat.sub_add_cancel hgP
    have h7 : b * (d + 1) + g * (d + 1) = P * d + P := by rw [← add_mul, h6]; ring
    omega
  have heven : Even s₀ := ⟨16 * 2 ^ l, by unfold s₀; ring⟩
  have ht : (s₀ + 1) * w ≤ n :=
    (Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right (s₀ + 1)
      (show w ≤ P + 3 by omega)).trans (h1.trans (Nat.div_le_self _ _)))
  have hcount : ((w * p : ℕ) : ℝ) * (2 * (1 / (2 : ℝ) ^ (n / 65536)) + 2 * (1 / (2 : ℝ) ^ e)) <
      ((2 ^ b : ℕ) : ℝ) + 1 :=
    rs_count43 n p w (P + 2) (Nat.clog 2 P) b e hpu.le ha hok.2.2.2.2.2.1 (by
      have he_eq : e = Nat.clog 2 P + 4 + g := rfl
      omega)
  have hbad : (2 ^ b).choose (d + 1) < p ^ d := rs_choose43 p P b d hp.le h5
  let L := n ^ 40 - Nat.clog 2 (w * p)
  let S := 2 ^ guvSeedBits N_min (n ^ 40) e
  have : NeZero S := ⟨by positivity⟩
  have hS : S ≤ w * p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hok.2.2.1).trans
      (hp.le.trans (Nat.le_mul_of_pos_left _ hw))
  let E := guvTargetExt N_min (n ^ 40) e hok.2.1
  let Ext : Fin (w * p) → Fin (2 ^ Z_bits) → Fin (2 ^ L) :=
    fun r y => binTruncProj (n ^ 40) L (E (rowSeed40 S r.val) y)
  have hExt : ∀ B : Finset (Fin (2 ^ Z_bits)), ∀ hB : B.Nonempty, 2 ^ K ≤ B.card →
      (strongExtDist (FinDist.uniform B hB) Ext).tvd FinDist.univUniform ≤ 2 * (1 / (2 : ℝ) ^ e) := by
    intro B hB hcard
    exact adapt40 _ S hS (Equiv.refl _) (binTruncProj (n ^ 40) L)
      (binTruncProj_map_univUniform (n ^ 40) L (Nat.sub_le _ _)) _ E _
      (guvTargetExt_strongExt N_min (n ^ 40) e hok.2.1 B hB
        ((Nat.pow_le_pow_right (by decide) hok.2.2.2.1).trans hcard))
  intro A hA B hB
  have hA_ne := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hA)
  have hB_ne := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hB)
  have hμA : (FinDist.uniform A hA_ne).HasMinEntropy ((n ^ 40 : ℕ) : ℝ) :=
    flat_entropy39 A hA_ne (n ^ 40) hA
  obtain ⟨Bad, hden, hgood⟩ := explicitRow_good i hk46 (FinDist.uniform A hA_ne) hμA
  have hNontrivY : Nontrivial (Fin (2 ^ (n ^ 40))) := by
    have h2 : 2 ≤ 2 ^ (n ^ 40) := by
      have : 1 ≤ n ^ 40 := Nat.one_le_pow 40 n hn_pos
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n ^ 40) := Nat.pow_le_pow_right (by decide) this
    exact Fin.nontrivial_iff_two_le.mpr h2
  have hdisp := cz16_rsPart_binary_seed_disperser p d w (n ^ 40) s₀ n (2 ^ b) hW
    (Equiv.refl (Fin (2 ^ (n ^ 40))))
    (1 / (2 : ℝ) ^ (n / 65536)) (2 * (1 / (2 : ℝ) ^ e))
    (((n + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (n / 65536)))
    (by positivity) hw hdw hwp (by positivity) heven ht A hA_ne B hB_ne Ext (explicitRow i hk46) Bad
    (hExt B hB_ne hB) hden hcount hbad ?_ low high
  · intro c
    exact hdisp c
  · intro y Gset pack' havoid hinj I hsub hcard
    exact hgood (w * p) (fun r => pack' (r, Ext r y)) Gset hinj havoid I hsub (Nat.le_succ_of_le hcard)

/-- Scale index `i = scaleK N - 8` so that `i + 8 = scaleK N` when `68 ≤ scaleM N`. -/
def scaleI (N : ℕ) : ℕ := 3 * scaleM N - 1

lemma scaleI_add_eight {N : ℕ} (hm : 68 ≤ scaleM N) : scaleI N + 8 = scaleK N := by
  unfold scaleI scaleK; omega

/-- Core numeric adjacency function `explicitAdjCore N u v`.
Truncates `v` modulo `2^(Nat.clog 2 N)` (an identity for all valid vertices `v < N`) so that a
fixed RAM program can decode `encodeNat v` in `O(log N)` steps without knowing input length. -/
noncomputable def explicitAdjCore (N u v : ℕ) : Bool :=
  let m := scaleM N
  let i := scaleI N
  let v' := v % 2 ^ Nat.clog 2 N
  if h : 68 ≤ m ∧ u < N ∧ v' < N ∧ u ≠ v' then
    have hik : i + 8 = scaleK N := scaleI_add_eight h.1
    have hi : 210 ≤ i + 8 := hik ▸ scaleK_ge_210 h.1
    have hcapX : N ≤ 2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8))) := hik ▸ scale_left_cap N
    have hcapZ : N ≤ 2 ^ guvInputBits (fullNMin (i + 8)) ((outerN (i + 8)) ^ 40) (fullE (i + 8)) :=
      hcapX.trans (Nat.pow_le_pow_right (by decide) (explicitColorOf_disperses i hi).1)
    let x := min u v'
    let y := max u v'
    explicitColorOf i hi ⟨x, lt_of_lt_of_le (by omega) hcapX⟩ ⟨y, lt_of_lt_of_le (by omega) hcapZ⟩
  else false

/-- Single uniform total adjacency function `explicitAdj : List Bool × ℕ × ℕ → Bool` for ALL `N`. -/
noncomputable def explicitAdj : List Bool × ℕ × ℕ → Bool :=
  fun ⟨l, u, v⟩ => explicitAdjCore l.length u v

/-- **Unconditional `GraphInstance` Family for `explicitAdj` (with `C = 140`)**:
For all sufficiently large `N`, `explicitAdj` defines a valid Ramsey `GraphInstance` with
clique/independent-set threshold `⌈2 ^ (log (log N)) ^ 140⌉₊`. -/
theorem explicitAdj_instances :
    ∀ᶠ N : ℕ in atTop,
      Nonempty (GraphInstance N ⌈(2 : ℝ) ^ (Real.log (Real.log (N : ℝ))) ^ (140 : ℝ)⌉₊ explicitAdj) := by
  filter_upwards [eventually_scaleM_ge_68] with N hm
  let i := scaleI N
  have hik : i + 8 = scaleK N := scaleI_add_eight hm
  have hi : 210 ≤ i + 8 := hik ▸ scaleK_ge_210 hm
  have hcapX : N ≤ 2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8))) := hik ▸ scale_left_cap N
  obtain ⟨hZ_ge, hdisp⟩ := explicitColorOf_disperses i hi
  have hcapZ : N ≤ 2 ^ guvInputBits (fullNMin (i + 8)) ((outerN (i + 8)) ^ 40) (fullE (i + 8)) :=
    hcapX.trans (Nat.pow_le_pow_right (by decide) hZ_ge)
  let left : Fin N ↪ Fin (2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8)))) :=
    ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hcapX⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let right : Fin N ↪ Fin (2 ^ guvInputBits (fullNMin (i + 8)) ((outerN (i + 8)) ^ 40) (fullE (i + 8))) :=
    ⟨fun y => ⟨y.val, lt_of_lt_of_le y.isLt hcapZ⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hram : 2 ^ ((outerN (i + 8)) ^ 40) + 2 ^ ((outerN (i + 8)) ^ 42) ≤
      ⌈(2 : ℝ) ^ (Real.log (Real.log (N : ℝ))) ^ (140 : ℝ)⌉₊ := by
    rw [hik]; exact scale_ramsey_size hm
  refine graph_of_rectangle39 left right (explicitColorOf i hi) hdisp hram explicitAdj ?_
  intro x y hxy
  have hlt : x.val < y.val := hxy
  have hne1 : x.val ≠ y.val := ne_of_lt hlt
  have hne2 : y.val ≠ x.val := ne_of_gt hlt
  have hx_mod : x.val % 2 ^ Nat.clog 2 N = x.val :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.le_pow_clog (by decide) N))
  have hy_mod : y.val % 2 ^ Nat.clog 2 N = y.val :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt (Nat.le_pow_clog (by decide) N))
  constructor
  · change explicitAdjCore (List.replicate N true).length x.val y.val = _
    rw [List.length_replicate]
    unfold explicitAdjCore
    simp only [hy_mod]
    rw [dif_pos ⟨hm, x.isLt, y.isLt, hne1⟩]
    simp only [min_eq_left hlt.le, max_eq_right hlt.le, left, right]
    rfl
  · change explicitAdjCore (List.replicate N true).length y.val x.val = _
    rw [List.length_replicate]
    unfold explicitAdjCore
    simp only [hx_mod]
    rw [dif_pos ⟨hm, y.isLt, x.isLt, hne2⟩]
    simp only [min_eq_right hlt.le, max_eq_left hlt.le, left, right]
    rfl

end ExplicitColorAndAdj

end Erdos78CZ16

end

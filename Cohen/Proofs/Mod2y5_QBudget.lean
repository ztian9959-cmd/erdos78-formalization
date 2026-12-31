module

public import Mod2y4_Transport

@[expose] public section


namespace Erdos78CZ16

/-- Least admissible smoothing parameter for hdropQ. -/
noncomputable def qMin (s q : ℕ) (K : ℝ) : ℝ :=
  2 / (((s : ℝ) * q) * (2 : ℝ) ^ (-K))

theorem qDrop_iff {s q : ℕ} (hs : 0 < s) (hq : 0 < q)
    {K δ : ℝ} (hd : 0 < δ) :
    2 / (((s * q : ℕ) : ℝ) * δ) ≤ (2 : ℝ) ^ (-K) ↔ qMin s q K ≤ δ := by
  unfold qMin
  rw [Nat.cast_mul, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  ring_nf

/-- Exact elimination of δ_Q with all other error terms held fixed. -/
theorem cgl_q_feasible_iff (s q u r t H : ℕ) (hs : 0 < s) (hq : 0 < q)
    (K dt dl w x z y budget : ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ 2 / (((s * q : ℕ) : ℝ) * δ) ≤ (2 : ℝ) ^ (-K) ∧
      cglRoundDelta s q u r t H dt dl δ w x z y < budget) ↔
    cglRoundDelta s q u r t H dt dl (qMin s q K) w x z y < budget := by
  have hp : 0 < qMin s q K := by unfold qMin; positivity
  constructor
  · rintro ⟨δ,hd,hk,h⟩
    have hle := (qDrop_iff hs hq hd).mp hk
    refine lt_of_le_of_lt ?_ h
    unfold cglRoundDelta
    dsimp only
    gcongr
  · exact fun h => ⟨_,hp,(qDrop_iff hs hq hp).mpr le_rfl,h⟩

theorem qCost_identity (s q u t : ℕ) (hs : 0 < s) (hq : 0 < q) (K : ℝ) :
    (s : ℝ) ^ (t+1) * (u : ℝ) ^ t * qMin s q K =
      2 * ((s : ℝ) * u) ^ t * (2 : ℝ) ^ K / q := by
  unfold qMin
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), pow_succ, mul_pow]
  have hp : 0 < (2 : ℝ) ^ K := by positivity
  field_simp

/-- The isolated Q cost fits a binary budget exactly when the rest
register covers entropy, transcript loss and the target precision. -/
theorem qCost_bits (a b c t : ℕ) (K p : ℝ) :
    ((2^a : ℕ) : ℝ) ^ (t+1) * ((2^b : ℕ) : ℝ) ^ t *
      qMin (2^a) (2^c) K < (2 : ℝ) ^ (-p) ↔
    1 + (a + (b : ℝ)) * t + K + p < c := by
  rw [qCost_identity _ _ _ _ (by positivity) (by positivity)]
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  have h : (0 : ℝ) < 2 := by norm_num
  rw [← pow_add, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) c,
      ← Real.rpow_add h]
  nth_rw 1 [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add h, ← Real.rpow_add h, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  push_cast
  constructor <;> intro he <;> linarith

/-- Choose a whole number of field symbols for ExtQ, with exactly
the same width at ExtY output. The overhead is at most one symbol. -/
theorem qAlignedWidth (a b t K p L : ℕ) (hl : 0 < L) :
    let N := a + (1 + (a+b)*t + K + p)
    ∃ d c : ℕ, a + c = (d+1)*L ∧ a + c ≤ N + L ∧
      ((2^a : ℕ) : ℝ) ^ (t+1) * ((2^b : ℕ) : ℝ) ^ t *
        qMin (2^a) (2^c) K < (2 : ℝ) ^ (-(p : ℝ)) := by
  intro N
  let d := N / L
  have h₁ : d * L ≤ N := Nat.div_mul_le_self _ _
  have h₂ : N < (d+1)*L := by
    exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self d)
  refine ⟨d, (d+1)*L - a, by omega, ?_, ?_⟩
  · rw [Nat.succ_mul]
    omega
  · rw [qCost_bits]
    exact_mod_cast (show 1 + (a+b)*t + K + p < (d+1)*L - a by omega)

end Erdos78CZ16

end

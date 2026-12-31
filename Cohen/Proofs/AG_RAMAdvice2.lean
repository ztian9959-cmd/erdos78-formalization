module

public import AG_RAMAdvice

@[expose] public section


/-!
# AG_RAMAdvice2: Verified `evalRAMB` Implementation of `explicitAdviceCode (pointAdvice ...)`

Clean 2-stage composition `progPointAdvice = .seq progPointAdvice1 progPointAdvice2`:
1. `progPointAdvice1`: copies `u3, u2, u1` from `y_base` into `adv_base` and evaluates
   `shortPoint` into `scr + 2 * h1`.
2. `progPointAdvice2`: evaluates `fieldPolyEval (explicitEnc i n y) pt` into `adv_base + 6 * h1`
   and zeroes the tail `[adv_base + 6 * h1 + 2 * h0 .. adv_base + n / 256)`.
3. `progPointAdvice_spec`: 15-line composition proving `m'[adv_base + idx] = explicitAdviceCode ... idx`.
-/

open scoped BigOperators
open Polynomial Finset

namespace Erdos78CZ16

section PointAdviceRAM

/-- Fuel bound for `progCopyPub` (copy `u3, u2, u1` from `y_base` into `adv_base`). -/
def copyPubFuel (h1 : ℕ) : ℕ :=
  42 * h1 + 15

/-- Fuel bound for `progShortPoint` (Horner + Mul + Xor into `scr + 2 * h1`). -/
def shortPointFuel (h1 D1 : ℕ) : ℕ :=
  D1 * (72 * h1 * h1 + 108 * h1 + 22) + 72 * h1 * h1 + 118 * h1 + 35

/-- Fuel bound for stage 1 (copy `u1, u2, u3` + `shortPoint`). -/
def pointAdvice1Fuel (h1 D1 : ℕ) : ℕ :=
  copyPubFuel h1 + shortPointFuel h1 D1

/-- Fuel bound for stage 2 (`progEvalBitsPoly` + tail `progMemZero`). -/
def pointAdvice2Fuel (h0 n40 n256 : ℕ) : ℕ :=
  n40 * evalBitsPolyStepFuel h0 + 14 * h0 + 6 * n256 + 20

lemma advice_hw (i_idx : ℕ) :
    2 * 3 ^ (i_idx + 1) ∣ wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) :=
  dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega : i_idx + 1 ≤ 7 * (i_idx + 8)))) _

lemma advice_hD_eq (i_idx : ℕ) :
    wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) =
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) - 1 + 1) *
        (2 * 3 ^ (i_idx + 1)) := by
  have hw := advice_hw i_idx
  have hdiv := Nat.div_mul_cancel hw
  have hq_pos : 0 < (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) := by
    rcases hw with ⟨q, hq⟩
    have hpos : 0 < 2 * 3 ^ (i_idx + 1) := by positivity
    rw [hq, Nat.mul_div_cancel_left _ hpos]
    cases q with
    | zero =>
      have hposX : 0 < wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) := by unfold wideField; positivity
      rw [mul_zero] at hq; omega
    | succ _ => exact Nat.succ_pos _
  rw [Nat.sub_add_cancel hq_pos, hdiv]

lemma advice_hle (i_idx : ℕ) : 2 * 3 ^ i_idx ≤ 2 * 3 ^ (i_idx + 1) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Total fuel bound for `progPointAdvice`. -/
def pointAdviceFuel (h0 h1 D1 n40 n256 : ℕ) : ℕ :=
  pointAdvice1Fuel h1 D1 + pointAdvice2Fuel h0 n40 n256

/-- Stage 1a: copy `u3, u2, u1` from `y_base` into `adv_base + 4*h1, + 2*h1, + 0`. -/
def progCopyPub : RAMProg :=
  .seq (progAdd 26 41 41)
    (.seq (progAdd 23 39 26)
      (.seq (progAdd 24 23 26)
        (.seq (progAdd 33 26 28)
          (.seq (progMemCopy 24 19 33 34 35 3)
            (.seq (progAdd 25 19 26)
              (.seq (progAdd 33 26 28)
                (.seq (progMemCopy 23 25 33 34 35 3)
                  (.seq (progAdd 25 25 26)
                    (.seq (progAdd 33 26 28)
                      (progMemCopy 39 25 33 34 35 3))))))))))

/-- Stage 1b: compute `shortPoint` into `scr + 2 * h1` reading `u1, u2, u3` from `adv_base`. -/
def progShortPoint : RAMProg :=
  .seq (progAdd 26 41 41)
    (.seq (progAdd 22 38 28)
      (.seq (progAdd 23 22 26)
        (.seq (progAdd 24 23 26)
          (.seq (progAdd 30 42 28)
            (.seq (progHornerEval 22 18 39 23 24 41 30 31 32 33 34 35 36 37 28 3 21)
              (.seq (progAdd 25 39 26)
                (.seq (progBinFieldMul 23 22 25 24 41 32 33 34 35 36 37 28 3 21)
                  (.seq (progAdd 25 25 26)
                    (.seq (progAdd 33 26 28)
                      (progMemXor 23 25 33 34 35 21 3))))))))))

/-- Stage 1: copy `u3, u2, u1` into `adv_base` and compute `shortPoint` into `scr + 2 * h1`.
Preserves `0..19`, `21`, `28`, `38..R`. -/
def progPointAdvice1 : RAMProg :=
  .seq progCopyPub progShortPoint

/-- Stage 2: evaluate `explicitEnc i n y` at `scr + 2 * h1` into `adv_base + 6 * h1`,
then zero tail `[adv_base + 6 * h1 + 2 * h0 .. adv_base + n / 256)`.
Preserves `0..19`, `21`, `28`, `38..R`. -/
def progPointAdvice2 : RAMProg :=
  .seq (progAdd 26 41 41)
    (.seq (progAdd 20 19 28)
      (.seq (progAdd 22 38 26)
        (.seq (progAdd 24 22 26)
          (.seq (progAdd 25 24 26)
            (.seq (progAdd 23 39 26)
              (.seq (progAdd 23 23 26)
                (.seq (progAdd 23 23 26)
                  (.seq (progAdd 26 40 28)
                    (.seq (progAdd 30 43 28)
                      (.seq progEvalBitsPoly
                        (.seq (progAdd 26 40 40)
                          (.seq (progAdd 23 23 26)
                            (.seq (progAdd 33 39 44)
                              (.seq (progSub 33 33 23)
                                (progMemZero 23 33 28 3)))))))))))))))

/-- Full advice computation: `explicitAdviceCode i (pointAdvice pub point enc x y)`. -/
def progPointAdvice : RAMProg :=
  .seq progPointAdvice1 progPointAdvice2

set_option maxHeartbeats 600000 in
theorem progCopyPub_spec
    (R B i_idx f : ℕ)
    (hR : 44 ≤ R)
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (y_base adv_base : ℕ)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 19 0 = y_base ∧ rs.getD 39 0 = adv_base ∧ rs.getD 41 0 = 3 ^ (i_idx + 1))
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hf : copyPubFuel (3 ^ (i_idx + 1)) ≤ f) :
    let n := outerN (i_idx + 8)
    let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (i_idx + 1) :=
      fun z => explicitBinFieldSeedEquiv (i_idx + 1) (binTruncProj (n ^ 40) (6 * 3 ^ (i_idx + 1)) z)
    ∃ rem rs' m',
      evalRAMB R B progCopyPub f inp rs m = some (rem, rs', m') ∧
      f - copyPubFuel (3 ^ (i_idx + 1)) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' adv_base (i_idx + 1) (pub y).1 ∧
      MemBinField m' (adv_base + 2 * 3 ^ (i_idx + 1)) (i_idx + 1) (pub y).2.1 ∧
      MemBinField m' (adv_base + 4 * 3 ^ (i_idx + 1)) (i_idx + 1) (pub y).2.2 ∧
      (∀ addr, (addr < adv_base ∨ adv_base + 6 * 3 ^ (i_idx + 1) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  intro n pub
  let h0 := 3 ^ i_idx
  let h1 := 3 ^ (i_idx + 1)
  let n40 := n ^ 40
  let n256 := n / 256
  have hfit : 6 * h1 + 2 * h0 ≤ n256 := by
    have := advice_fits i_idx
    dsimp only [n256, n, outerN, h0, h1]; omega
  have h6_le_n40 : 6 * h1 ≤ n40 := by
    have hn_pos : 0 < n := by dsimp only [n, outerN]; positivity
    have h1_le : n ≤ n40 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn_pos (by decide : 1 ≤ 40))
    have h3 : 3 ^ (i_idx + 8) = 3 ^ (i_idx + 1) * 2187 := by
      rw [show i_idx + 8 = (i_idx + 1) + 7 by omega, pow_add]; norm_num
    have : 6 * h1 ≤ n := by dsimp only [h1, n, outerN]; rw [h3]; omega
    omega
  rcases hB_all with ⟨hB_y, hB_a, hB2⟩
  rcases hr_in with ⟨hr3, hr28, hr19, hr39, hr41⟩
  change adv_base + n256 ≤ y_base ∨ y_base + n40 ≤ adv_base at hdisj_ay
  change y_base + n40 ≤ B at hB_y
  change adv_base + n256 ≤ B at hB_a
  change rs.getD 41 0 = h1 at hr41
  change MemBits m y_base n40 y.val at hm_y
  change copyPubFuel h1 ≤ f at hf
  let KeepAll : ℕ → Prop := fun j => j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j
  have hm_y6 : MemBits m y_base (6 * h1) (binTruncProj n40 (6 * h1) y).val := by
    intro j hj
    have hbit : (binTruncProj n40 (6 * h1) y).val.testBit j = y.val.testBit j := by
      dsimp only [binTruncProj]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    rw [hbit]; exact hm_y j (by omega)
  have ⟨hm_u1, hm_u2, hm_u3⟩ := explicitBinFieldSeedEquiv_mem m y_base (i_idx + 1)
    (binTruncProj n40 (6 * h1) y) hm_y6
  -- Copy u3, u2, u1
  let s1 := rs.set 26 (2 * h1)
  have hst1 : evalRAMB R B (progAdd 26 41 41) f inp rs m = some (f - 1, s1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB, hr41]; simp [s1, h1, two_mul]
  have hBs1 : RegsBound R B s1 := regsBound_set hB 26 (2 * h1) (by omega)
  let s2 := s1.set 23 (adv_base + 2 * h1)
  have hst2 : evalRAMB R B (progAdd 23 39 26) (f - 1) inp s1 m = some (f - 2, s2, m) := by
    conv_lhs => rw [show f - 1 = (f - 2) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs1,
      getD_set_ne_of_ne rs 26 39 _ (by decide), hr39, getD_set_eq_of_lt rs 26 _ (by omega)]
  have hBs2 : RegsBound R B s2 := regsBound_set hBs1 23 _ (by omega)
  let s3 := s2.set 24 (adv_base + 4 * h1)
  have hst3 : evalRAMB R B (progAdd 24 23 26) (f - 2) inp s2 m = some (f - 3, s3, m) := by
    conv_lhs => rw [show f - 2 = (f - 3) + 1 by dsimp only [copyPubFuel] at hf; omega]
    have hl1 : s1.length = R + 1 := by simp [s1, hlen]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs2,
      getD_set_eq_of_lt s1 23 _ (by omega), getD_set_ne_of_ne s1 23 26 _ (by decide),
      getD_set_eq_of_lt rs 26 _ (by omega)]
    simp [s3]; ring_nf
  have hBs3 : RegsBound R B s3 := regsBound_set hBs2 24 _ (by omega)
  let s4 := s3.set 33 (2 * h1)
  have hst4 : evalRAMB R B (progAdd 33 26 28) (f - 3) inp s3 m = some (f - 4, s4, m) := by
    conv_lhs => rw [show f - 3 = (f - 4) + 1 by dsimp only [copyPubFuel] at hf; omega]
    dsimp only [s3, s2]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs3,
      getD_set_ne_of_ne _ 24 26 _ (by decide), getD_set_ne_of_ne _ 23 26 _ (by decide),
      getD_set_eq_of_lt rs 26 _ (by omega),
      getD_set_ne_of_ne _ 24 28 _ (by decide), getD_set_ne_of_ne _ 23 28 _ (by decide),
      getD_set_ne_of_ne _ 26 28 _ (by decide), hr28, add_zero]
  have hBs4 : RegsBound R B s4 := regsBound_set hBs3 33 _ (by omega)
  have hlen4 : s4.length = R + 1 := by simp [s4, s3, s2, s1, hlen]
  have hpres4 : ∀ j, KeepAll j → s4.getD j 0 = rs.getD j 0 := by
    intro j hj
    dsimp only [s4, s3, s2, s1]
    rw [getD_set_ne_of_ne _ 33 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 24 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 26 j _ (by simp only [KeepAll] at hj; omega)]
  let KeepC1 : ℕ → Prop := fun j => j < 33 ∨ 36 ≤ j
  obtain ⟨f5, r5, m5, hst5, hf5, hlen5, hB5, _, hpres5, hm5_cp, hm5_o⟩ :=
    progMemCopy_spec R B 24 19 33 34 35 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      KeepC1 (by simp [KeepC1]) (by simp [KeepC1]) (by simp [KeepC1])
      (adv_base + 4 * h1) y_base (2 * h1) (f - 4)
      (by rcases hdisj_ay with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      inp s4 m hlen4 hBs4 (max_le (by omega) (by omega)) (by omega)
      (by have hl2 : s2.length = R + 1 := by simp [s2, s1, hlen]
          rw [getD_set_ne_of_ne s3 33 24 _ (by decide), getD_set_eq_of_lt s2 24 _ (by omega)])
      (by rw [hpres4 19 (by simp [KeepAll]), hr19])
      (by have hl3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen]
          exact getD_set_eq_of_lt s3 33 _ (by omega))
      (by rw [hpres4 3 (by simp [KeepAll]), hr3])
      (by dsimp only [copyPubFuel] at hf; omega)
  have hr5_26 : r5.getD 26 0 = 2 * h1 := by
    rw [hpres5 26 (by simp [KeepC1])]; dsimp only [s4, s3, s2]
    rw [getD_set_ne_of_ne _ 33 26 _ (by decide), getD_set_ne_of_ne _ 24 26 _ (by decide),
      getD_set_ne_of_ne _ 23 26 _ (by decide), getD_set_eq_of_lt rs 26 _ (by omega)]
  have hr5_23 : r5.getD 23 0 = adv_base + 2 * h1 := by
    rw [hpres5 23 (by simp [KeepC1])]; dsimp only [s4, s3]
    have hl1 : s1.length = R + 1 := by simp [s1, hlen]
    rw [getD_set_ne_of_ne _ 33 23 _ (by decide), getD_set_ne_of_ne _ 24 23 _ (by decide),
      getD_set_eq_of_lt s1 23 _ (by omega)]
  have hpres5_all : ∀ j, KeepAll j → r5.getD j 0 = rs.getD j 0 := by
    intro j hj; rw [hpres5 j (by simp only [KeepAll, KeepC1] at hj ⊢; omega), hpres4 j hj]
  -- Copy u2
  let r6 := r5.set 25 (y_base + 2 * h1)
  have hst6 : evalRAMB R B (progAdd 25 19 26) f5 inp r5 m5 = some (f5 - 1, r6, m5) := by
    conv_lhs => rw [show f5 = (f5 - 1) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB5,
      hpres5_all 19 (by simp [KeepAll]), hr19, hr5_26]
  have hBr6 : RegsBound R B r6 := regsBound_set hB5 25 _ (by omega)
  let r7 := r6.set 33 (2 * h1)
  have hst7 : evalRAMB R B (progAdd 33 26 28) (f5 - 1) inp r6 m5 = some (f5 - 2, r7, m5) := by
    conv_lhs => rw [show f5 - 1 = (f5 - 2) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr6,
      getD_set_ne_of_ne r5 25 26 _ (by decide), hr5_26,
      getD_set_ne_of_ne r5 25 28 _ (by decide), hpres5_all 28 (by simp [KeepAll]), hr28, add_zero]
  have hBr7 : RegsBound R B r7 := regsBound_set hBr6 33 _ (by omega)
  have hlen7 : r7.length = R + 1 := by simp [r7, r6, hlen5]
  obtain ⟨f8, r8, m8, hst8, hf8, hlen8, hB8, _, hpres8, hm8_cp, hm8_o⟩ :=
    progMemCopy_spec R B 23 25 33 34 35 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      KeepC1 (by simp [KeepC1]) (by simp [KeepC1]) (by simp [KeepC1])
      (adv_base + 2 * h1) (y_base + 2 * h1) (2 * h1) (f5 - 2)
      (by rcases hdisj_ay with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      inp r7 m5 hlen7 hBr7 (max_le (by omega) (by omega)) (by omega)
      (by rw [getD_set_ne_of_ne r6 33 23 _ (by decide), getD_set_ne_of_ne r5 25 23 _ (by decide), hr5_23])
      (by rw [getD_set_ne_of_ne r6 33 25 _ (by decide), getD_set_eq_of_lt r5 25 _ (by omega)])
      (by have hl6 : r6.length = R + 1 := by simp [r6, hlen5]
          exact getD_set_eq_of_lt r6 33 _ (by omega))
      (by rw [getD_set_ne_of_ne r6 33 3 _ (by decide), getD_set_ne_of_ne r5 25 3 _ (by decide),
            hpres5_all 3 (by simp [KeepAll]), hr3])
      (by dsimp only [copyPubFuel] at hf; omega)
  have hr8_26 : r8.getD 26 0 = 2 * h1 := by
    rw [hpres8 26 (by simp [KeepC1]), getD_set_ne_of_ne r6 33 26 _ (by decide),
      getD_set_ne_of_ne r5 25 26 _ (by decide), hr5_26]
  have hr8_25 : r8.getD 25 0 = y_base + 2 * h1 := by
    rw [hpres8 25 (by simp [KeepC1]), getD_set_ne_of_ne r6 33 25 _ (by decide),
      getD_set_eq_of_lt r5 25 _ (by omega)]
  have hpres8_all : ∀ j, KeepAll j → r8.getD j 0 = rs.getD j 0 := by
    intro j hj
    rw [hpres8 j (by simp only [KeepAll, KeepC1] at hj ⊢; omega),
      getD_set_ne_of_ne r6 33 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne r5 25 j _ (by simp only [KeepAll] at hj; omega), hpres5_all j hj]
  -- Copy u1
  let r9 := r8.set 25 (y_base + 4 * h1)
  have hst9 : evalRAMB R B (progAdd 25 25 26) f8 inp r8 m8 = some (f8 - 1, r9, m8) := by
    conv_lhs => rw [show f8 = (f8 - 1) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB8, hr8_25, hr8_26]; simp [r9]; ring_nf
  have hBr9 : RegsBound R B r9 := regsBound_set hB8 25 _ (by omega)
  let r10 := r9.set 33 (2 * h1)
  have hst10 : evalRAMB R B (progAdd 33 26 28) (f8 - 1) inp r9 m8 = some (f8 - 2, r10, m8) := by
    conv_lhs => rw [show f8 - 1 = (f8 - 2) + 1 by dsimp only [copyPubFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr9,
      getD_set_ne_of_ne r8 25 26 _ (by decide), hr8_26,
      getD_set_ne_of_ne r8 25 28 _ (by decide), hpres8_all 28 (by simp [KeepAll]), hr28, add_zero]
  have hBr10 : RegsBound R B r10 := regsBound_set hBr9 33 _ (by omega)
  have hlen10 : r10.length = R + 1 := by simp [r10, r9, hlen8]
  obtain ⟨f11, r11, m11, hst11, hf11, hlen11, hB11, _, hpres11, hm11_cp, hm11_o⟩ :=
    progMemCopy_spec R B 39 25 33 34 35 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      KeepC1 (by simp [KeepC1]) (by simp [KeepC1]) (by simp [KeepC1])
      adv_base (y_base + 4 * h1) (2 * h1) (f8 - 2)
      (by rcases hdisj_ay with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      inp r10 m8 hlen10 hBr10 (max_le (by omega) (by omega)) (by omega)
      (by rw [getD_set_ne_of_ne r9 33 39 _ (by decide), getD_set_ne_of_ne r8 25 39 _ (by decide),
            hpres8_all 39 (by simp [KeepAll]), hr39])
      (by rw [getD_set_ne_of_ne r9 33 25 _ (by decide), getD_set_eq_of_lt r8 25 _ (by omega)])
      (by have hl9 : r9.length = R + 1 := by simp [r9, hlen8]
          exact getD_set_eq_of_lt r9 33 _ (by omega))
      (by rw [getD_set_ne_of_ne r9 33 3 _ (by decide), getD_set_ne_of_ne r8 25 3 _ (by decide),
            hpres8_all 3 (by simp [KeepAll]), hr3])
      (by dsimp only [copyPubFuel] at hf; omega)
  have h6_11 := evalRAMB_seq hst6 (evalRAMB_seq hst7 (evalRAMB_seq hst8
    (evalRAMB_seq hst9 (evalRAMB_seq hst10 hst11))))
  have h1_11 := evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3
    (evalRAMB_seq hst4 (evalRAMB_seq hst5 h6_11))))
  refine ⟨f11, r11, m11, h1_11,
    by show f - copyPubFuel h1 ≤ f11; dsimp only [copyPubFuel] at hf ⊢; omega,
    hlen11, hB11, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hpres11 j (by simp only [KeepC1]; omega),
      getD_set_ne_of_ne r9 33 j _ (by omega),
      getD_set_ne_of_ne r8 25 j _ (by omega), hpres8_all j hj]
  · intro j
    rw [hm11_cp j.val j.isLt,
      hm8_o _ (by rcases hdisj_ay with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
      hm5_o _ (by rcases hdisj_ay with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
    exact hm_u1 j
  · intro j
    rw [hm11_o _ (by omega), hm8_cp j.val j.isLt,
      hm5_o _ (by rcases hdisj_ay with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
    exact hm_u2 j
  · intro j
    rw [hm11_o _ (by omega), hm8_o _ (by omega), hm5_cp j.val j.isLt]
    exact hm_u3 j
  · intro addr ha
    rw [hm11_o addr (by omega), hm8_o addr (by omega), hm5_o addr (by omega)]

set_option maxHeartbeats 600000 in
theorem progShortPoint_spec
    (R B i_idx f : ℕ)
    (hR : 44 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (u : PublicTriple (i_idx + 1))
    (x_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_wx : scr + 8 * 3 ^ (i_idx + 1) ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = x_base ∧ rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)))
    (hm_x : MemBits m x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_u1 : MemBinField m adv_base (i_idx + 1) u.1)
    (hm_u2 : MemBinField m (adv_base + 2 * 3 ^ (i_idx + 1)) (i_idx + 1) u.2.1)
    (hm_u3 : MemBinField m (adv_base + 4 * 3 ^ (i_idx + 1)) (i_idx + 1) u.2.2)
    (hf : shortPointFuel (3 ^ (i_idx + 1))
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1))) ≤ f) :
    let k := i_idx + 8
    let D := (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1)) - 1
    let eX := (finPow2Cast (advice_hD_eq i_idx)).trans (finPow2BinFieldVecEquiv (i_idx + 1) (D + 1))
    let pt := shortPoint (i_idx + 1) i_idx D (advice_hle i_idx) u (eX x)
    ∃ rem rs' m',
      evalRAMB R B progShortPoint f inp rs m = some (rem, rs', m') ∧
      f - shortPointFuel (3 ^ (i_idx + 1))
        ((wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1))) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' (scr + 2 * 3 ^ (i_idx + 1)) i_idx pt ∧
      (∀ addr, (addr < scr ∨ scr + 6 * 3 ^ (i_idx + 1) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  intro k D eX pt
  have hw := advice_hw i_idx
  have hD_eq := advice_hD_eq i_idx
  have hle := advice_hle i_idx
  let h0 := 3 ^ i_idx
  let h1 := 3 ^ (i_idx + 1)
  let WX := wideField k * 2 ^ (outerDx k)
  let D1 := WX / (2 * h1)
  let n256 := outerN k / 256
  have hfit : 6 * h1 + 2 * h0 ≤ n256 := by
    have := advice_fits i_idx
    change 6 * 3 ^ (i_idx + 1) + 2 * 3 ^ i_idx ≤ 2 * 3 ^ (i_idx + 8) / 256
    omega
  have hD1_eq : D + 1 = D1 := by
    have hpos : 0 < 2 * h1 := by positivity
    have hq_pos : 0 < D1 := by
      rcases hw with ⟨c, hc⟩
      dsimp only [D1, WX, h1]; rw [hc, Nat.mul_div_cancel_left _ hpos]
      cases c with
      | zero =>
        have hposX : 0 < wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) := by unfold wideField; positivity
        rw [mul_zero] at hc; omega
      | succ _ => exact Nat.succ_pos _
    dsimp only [D, D1, WX, h1]; exact Nat.sub_add_cancel hq_pos
  rcases hB_all with ⟨hB_x, hB_a, hB_w, hB2⟩
  rcases hr_in with ⟨hr3, hr21, hr28, hr18, hr38, hr39, hr41, hr42⟩
  change adv_base + n256 ≤ scr ∨ scr + 8 * h1 ≤ adv_base at hdisj_aw
  change scr + 8 * h1 ≤ x_base ∨ x_base + WX ≤ scr at hdisj_wx
  change x_base + WX ≤ B at hB_x
  change adv_base + n256 ≤ B at hB_a
  change scr + 8 * h1 ≤ B at hB_w
  change rs.getD 41 0 = h1 at hr41
  change rs.getD 42 0 = D1 at hr42
  change MemBits m x_base WX x.val at hm_x
  change shortPointFuel h1 D1 ≤ f at hf
  let KeepAll : ℕ → Prop := fun j => j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j
  have hm_x_vec : ∀ j : Fin (D + 1), MemBinField m (x_base + j.val * (2 * h1)) (i_idx + 1) (eX x j) := by
    have hm_xc : MemBits m x_base ((D + 1) * (2 * h1)) ((finPow2Cast hD_eq) x).val := by
      intro j hj
      have hvc : ((finPow2Cast hD_eq) x).val = x.val := by simp [finPow2Cast]
      rw [hvc]; exact hm_x j (by dsimp only [WX]; rw [hD_eq]; exact hj)
    exact memBinFieldVec_of_memBits m x_base (i_idx + 1) (D + 1) ((finPow2Cast hD_eq) x) hm_xc
  -- r26 := 2*h1, r22 := scr, r23 := scr+2*h1, r24 := scr+4*h1, r30 := D1
  let r11 := rs.set 26 (2 * h1)
  have hst11 : evalRAMB R B (progAdd 26 41 41) f inp rs m = some (f - 1, r11, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by dsimp only [shortPointFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB, hr41]; simp [r11, h1, two_mul]
  have hBr11 : RegsBound R B r11 := regsBound_set hB 26 _ (by omega)
  have hlen11 : r11.length = R + 1 := by simp [r11, hlen]
  have hr11_26 : r11.getD 26 0 = 2 * h1 := getD_set_eq_of_lt rs 26 _ (by omega)
  have hpres11_all : ∀ j, KeepAll j → r11.getD j 0 = rs.getD j 0 := by
    intro j hj; exact getD_set_ne_of_ne rs 26 j _ (by simp only [KeepAll] at hj; omega)
  let r12 := r11.set 22 scr
  have hst12 : evalRAMB R B (progAdd 22 38 28) (f - 1) inp r11 m = some (f - 2, r12, m) := by
    conv_lhs => rw [show f - 1 = (f - 2) + 1 by dsimp only [shortPointFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr11,
      hpres11_all 38 (by simp [KeepAll]), hr38, hpres11_all 28 (by simp [KeepAll]), hr28, add_zero]
  have hBr12 : RegsBound R B r12 := regsBound_set hBr11 22 scr (by omega)
  let r13 := r12.set 23 (scr + 2 * h1)
  have hst13 : evalRAMB R B (progAdd 23 22 26) (f - 2) inp r12 m = some (f - 3, r13, m) := by
    conv_lhs => rw [show f - 2 = (f - 3) + 1 by dsimp only [shortPointFuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr12,
      getD_set_eq_of_lt r11 22 _ (by omega), getD_set_ne_of_ne r11 22 26 _ (by decide), hr11_26]
  have hBr13 : RegsBound R B r13 := regsBound_set hBr12 23 _ (by omega)
  let r14 := r13.set 24 (scr + 4 * h1)
  have hst14 : evalRAMB R B (progAdd 24 23 26) (f - 3) inp r13 m = some (f - 4, r14, m) := by
    conv_lhs => rw [show f - 3 = (f - 4) + 1 by dsimp only [shortPointFuel] at hf; omega]
    have hl12 : r12.length = R + 1 := by simp [r12, hlen11]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr13,
      getD_set_eq_of_lt r12 23 _ (by omega), getD_set_ne_of_ne r12 23 26 _ (by decide),
      getD_set_ne_of_ne r11 22 26 _ (by decide), hr11_26]
    simp [r14]; ring_nf
  have hBr14 : RegsBound R B r14 := regsBound_set hBr13 24 _ (by omega)
  let r15 := r14.set 30 D1
  have hst15 : evalRAMB R B (progAdd 30 42 28) (f - 4) inp r14 m = some (f - 5, r15, m) := by
    conv_lhs => rw [show f - 4 = (f - 5) + 1 by dsimp only [shortPointFuel] at hf; omega]
    dsimp only [r14, r13, r12]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr14,
      getD_set_ne_of_ne _ 24 42 _ (by decide), getD_set_ne_of_ne _ 23 42 _ (by decide),
      getD_set_ne_of_ne _ 22 42 _ (by decide), hpres11_all 42 (by simp [KeepAll]), hr42,
      getD_set_ne_of_ne _ 24 28 _ (by decide), getD_set_ne_of_ne _ 23 28 _ (by decide),
      getD_set_ne_of_ne _ 22 28 _ (by decide), hpres11_all 28 (by simp [KeepAll]), hr28, add_zero]
  have hBr15 : RegsBound R B r15 := regsBound_set hBr14 30 D1 (by
    have hleD : D1 ≤ WX := Nat.div_le_self _ _; omega)
  have hlen15 : r15.length = R + 1 := by simp [r15, r14, r13, r12, hlen11]
  have hpres15_all : ∀ j, KeepAll j → r15.getD j 0 = rs.getD j 0 := by
    intro j hj
    dsimp only [r15, r14, r13, r12]
    rw [getD_set_ne_of_ne _ 30 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 24 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 22 j _ (by simp only [KeepAll] at hj; omega), hpres11_all j hj]
  let KeepH : ℕ → Prop := fun j => j < 30 ∨ 38 ≤ j
  obtain ⟨f16, r16, m16, hst16, hf16, hlen16, hB16, hpres16, hm16_ev, hm16_o⟩ :=
    progHornerEval_spec R B 22 18 39 23 24 41 30 31 32 33 34 35 36 37 28 3 21
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (by decide) KeepH
      ⟨by simp [KeepH], by simp [KeepH], by simp [KeepH], by simp [KeepH],
       by simp [KeepH], by simp [KeepH], by simp [KeepH], by simp [KeepH]⟩
      scr x_base adv_base (scr + 2 * h1) (scr + 4 * h1) (i_idx + 1) (D + 1) (f - 5)
      (eX x) u.1
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      (by show scr + 2 * h1 ≤ x_base ∨ x_base + (D + 1) * (2 * h1) ≤ scr
          rw [show (D + 1) * (2 * h1) = WX from hD_eq.symm]
          rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by show scr + 2 * h1 + 2 * h1 ≤ x_base ∨ x_base + (D + 1) * (2 * h1) ≤ scr + 2 * h1
          rw [show (D + 1) * (2 * h1) = WX from hD_eq.symm]
          rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by show scr + 4 * h1 + 2 * h1 ≤ x_base ∨ x_base + (D + 1) * (2 * h1) ≤ scr + 4 * h1
          rw [show (D + 1) * (2 * h1) = WX from hD_eq.symm]
          rcases hdisj_wx with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      inp r15 m hlen15 hBr15
      ⟨by omega, by rw [show (D + 1) * (2 * h1) = WX from hD_eq.symm]; exact hB_x, by omega, by omega, by omega⟩ hB2
      ⟨by dsimp only [r15, r14, r13]; rw [getD_set_ne_of_ne _ 30 22 _ (by decide),
            getD_set_ne_of_ne _ 24 22 _ (by decide), getD_set_ne_of_ne _ 23 22 _ (by decide),
            getD_set_eq_of_lt r11 22 _ (by omega)],
       by rw [hpres15_all 18 (by simp [KeepAll]), hr18],
       by rw [hpres15_all 39 (by simp [KeepAll]), hr39],
       by have hl12 : r12.length = R + 1 := by simp [r12, hlen11]
          dsimp only [r15, r14]; rw [getD_set_ne_of_ne _ 30 23 _ (by decide),
            getD_set_ne_of_ne _ 24 23 _ (by decide), getD_set_eq_of_lt r12 23 _ (by omega)],
       by have hl13 : r13.length = R + 1 := by simp [r13, r12, hlen11]
          rw [getD_set_ne_of_ne r14 30 24 _ (by decide), getD_set_eq_of_lt r13 24 _ (by omega)],
       by rw [hpres15_all 41 (by simp [KeepAll]), hr41],
       by have hl14 : r14.length = R + 1 := by simp [r14, r13, r12, hlen11]
          rw [getD_set_eq_of_lt r14 30 _ (by omega), hD1_eq],
       by rw [hpres15_all 28 (by simp [KeepAll]), hr28],
       by rw [hpres15_all 3 (by simp [KeepAll]), hr3],
       by rw [hpres15_all 21 (by simp [KeepAll]), hr21]⟩
      hm_x_vec hm_u1
      (by show (D + 1) * (72 * h1 * h1 + 108 * h1 + 22) + 14 * h1 + 4 ≤ f - 5
          rw [hD1_eq]; dsimp only [shortPointFuel] at hf; omega)
  change f - 5 - ((D + 1) * (72 * h1 * h1 + 108 * h1 + 22) + 14 * h1 + 4) ≤ f16 at hf16
  rw [hD1_eq] at hf16
  have hf16_ge : 72 * h1 * h1 + 96 * h1 + 20 ≤ f16 := by
    dsimp only [shortPointFuel] at hf; omega
  have hr16_26 : r16.getD 26 0 = 2 * h1 := by
    rw [hpres16 26 (by simp [KeepH])]; dsimp only [r15, r14, r13, r12]
    rw [getD_set_ne_of_ne _ 30 26 _ (by decide), getD_set_ne_of_ne _ 24 26 _ (by decide),
      getD_set_ne_of_ne _ 23 26 _ (by decide), getD_set_ne_of_ne _ 22 26 _ (by decide), hr11_26]
  have hr16_22 : r16.getD 22 0 = scr := by
    rw [hpres16 22 (by simp [KeepH])]; dsimp only [r15, r14, r13]
    rw [getD_set_ne_of_ne _ 30 22 _ (by decide), getD_set_ne_of_ne _ 24 22 _ (by decide),
      getD_set_ne_of_ne _ 23 22 _ (by decide), getD_set_eq_of_lt r11 22 _ (by omega)]
  have hr16_23 : r16.getD 23 0 = scr + 2 * h1 := by
    rw [hpres16 23 (by simp [KeepH])]; have hl12 : r12.length = R + 1 := by simp [r12, hlen11]
    dsimp only [r15, r14]
    rw [getD_set_ne_of_ne _ 30 23 _ (by decide), getD_set_ne_of_ne _ 24 23 _ (by decide),
      getD_set_eq_of_lt r12 23 _ (by omega)]
  have hr16_24 : r16.getD 24 0 = scr + 4 * h1 := by
    rw [hpres16 24 (by simp [KeepH])]; have hl13 : r13.length = R + 1 := by simp [r13, r12, hlen11]
    rw [getD_set_ne_of_ne r14 30 24 _ (by decide), getD_set_eq_of_lt r13 24 _ (by omega)]
  have hpres16_all : ∀ j, KeepAll j → r16.getD j 0 = rs.getD j 0 := by
    intro j hj; rw [hpres16 j (by simp only [KeepAll, KeepH] at hj ⊢; omega), hpres15_all j hj]
  -- Mul by u2
  let r17 := r16.set 25 (adv_base + 2 * h1)
  have hst17 : evalRAMB R B (progAdd 25 39 26) f16 inp r16 m16 = some (f16 - 1, r17, m16) := by
    conv_lhs => rw [show f16 = (f16 - 1) + 1 by omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB16,
      hpres16_all 39 (by simp [KeepAll]), hr39, hr16_26]
  have hBr17 : RegsBound R B r17 := regsBound_set hB16 25 _ (by omega)
  have hlen17 : r17.length = R + 1 := by simp [r17, hlen16]
  have hm16_u2 : MemBinField m16 (adv_base + 2 * h1) (i_idx + 1) u.2.1 := by
    intro j
    rw [hm16_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
    exact hm_u2 j
  let KeepM : ℕ → Prop := fun j => j < 32 ∨ 38 ≤ j
  obtain ⟨f18, r18, m18, hst18, hf18, hlen18, hB18, hpres18, hm18_mul, hm18_o⟩ :=
    progBinFieldMul_spec R B 23 22 25 24 41 32 33 34 35 36 37 28 3 21
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
       by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (by decide) KeepM
      ⟨by simp [KeepM], by simp [KeepM], by simp [KeepM],
       by simp [KeepM], by simp [KeepM], by simp [KeepM]⟩
      (scr + 2 * h1) scr (adv_base + 2 * h1) (scr + 4 * h1) (i_idx + 1) (f16 - 1)
      (∑ j : Fin (D + 1), eX x j * u.1 ^ j.val) u.2.1
      (Or.inr (by omega))
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      (Or.inl (by omega)) (Or.inr (by omega))
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      inp r17 m16 hlen17 hBr17 ⟨by omega, by omega, by omega, by omega⟩ hB2
      ⟨by rw [getD_set_ne_of_ne r16 25 23 _ (by decide), hr16_23],
       by rw [getD_set_ne_of_ne r16 25 22 _ (by decide), hr16_22],
       getD_set_eq_of_lt r16 25 _ (by omega),
       by rw [getD_set_ne_of_ne r16 25 24 _ (by decide), hr16_24],
       by rw [getD_set_ne_of_ne r16 25 41 _ (by decide), hpres16_all 41 (by simp [KeepAll]), hr41],
       by rw [getD_set_ne_of_ne r16 25 28 _ (by decide), hpres16_all 28 (by simp [KeepAll]), hr28],
       by rw [getD_set_ne_of_ne r16 25 3 _ (by decide), hpres16_all 3 (by simp [KeepAll]), hr3],
       by rw [getD_set_ne_of_ne r16 25 21 _ (by decide), hpres16_all 21 (by simp [KeepAll]), hr21]⟩
      hm16_ev hm16_u2
      (by show 72 * h1 * h1 + 72 * h1 + 10 ≤ f16 - 1; omega)
  change f16 - 1 - (72 * h1 * h1 + 72 * h1 + 10) ≤ f18 at hf18
  have hf18_ge : 24 * h1 + 5 ≤ f18 := by omega
  have hr18_26 : r18.getD 26 0 = 2 * h1 := by
    rw [hpres18 26 (by simp [KeepM]), getD_set_ne_of_ne r16 25 26 _ (by decide), hr16_26]
  have hr18_23 : r18.getD 23 0 = scr + 2 * h1 := by
    rw [hpres18 23 (by simp [KeepM]), getD_set_ne_of_ne r16 25 23 _ (by decide), hr16_23]
  have hr18_25 : r18.getD 25 0 = adv_base + 2 * h1 := by
    rw [hpres18 25 (by simp [KeepM]), getD_set_eq_of_lt r16 25 _ (by omega)]
  have hpres18_all : ∀ j, KeepAll j → r18.getD j 0 = rs.getD j 0 := by
    intro j hj
    rw [hpres18 j (by simp only [KeepAll, KeepM] at hj ⊢; omega),
      getD_set_ne_of_ne r16 25 j _ (by simp only [KeepAll] at hj; omega), hpres16_all j hj]
  -- Xor u3
  let r19 := r18.set 25 (adv_base + 4 * h1)
  have hst19 : evalRAMB R B (progAdd 25 25 26) f18 inp r18 m18 = some (f18 - 1, r19, m18) := by
    conv_lhs => rw [show f18 = (f18 - 1) + 1 by omega]
    have hlt25 : 25 < R + 1 := Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR)
    have hlt26 : 26 < R + 1 := Nat.lt_of_lt_of_le (by decide) (Nat.succ_le_succ hR)
    rw [evalRAMB_add hlt25 hlt25 hlt26 hB18, hr18_25, hr18_26]
    have h4 : adv_base + 2 * h1 + 2 * h1 = adv_base + 4 * h1 := by ring
    rw [h4]
  have hBr19 : RegsBound R B r19 := regsBound_set hB18 25 _ (by omega)
  let r20 := r19.set 33 (2 * h1)
  have hst20 : evalRAMB R B (progAdd 33 26 28) (f18 - 1) inp r19 m18 = some (f18 - 2, r20, m18) := by
    conv_lhs => rw [show f18 - 1 = (f18 - 2) + 1 by omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr19,
      getD_set_ne_of_ne r18 25 26 _ (by decide), hr18_26,
      getD_set_ne_of_ne r18 25 28 _ (by decide), hpres18_all 28 (by simp [KeepAll]), hr28, add_zero]
  have hBr20 : RegsBound R B r20 := regsBound_set hBr19 33 _ (by omega)
  have hlen20 : r20.length = R + 1 := by simp [r20, r19, hlen18]
  let KeepC1 : ℕ → Prop := fun j => j < 33 ∨ 36 ≤ j
  obtain ⟨f21, r21, m21, hst21, hf21, hlen21, hB21, _, hpres21, hm21_xor, hm21_o⟩ :=
    progMemXor_spec R B 23 25 33 34 35 21 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      KeepC1 (by simp [KeepC1]) (by simp [KeepC1]) (by simp [KeepC1])
      (scr + 2 * h1) (adv_base + 4 * h1) (2 * h1) (f18 - 2)
      (by rcases hdisj_aw with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
      inp r20 m18 hlen20 hBr20 (max_le (by omega) (by omega)) hB2
      (by rw [getD_set_ne_of_ne r19 33 23 _ (by decide), getD_set_ne_of_ne r18 25 23 _ (by decide), hr18_23])
      (by rw [getD_set_ne_of_ne r19 33 25 _ (by decide), getD_set_eq_of_lt r18 25 _ (by omega)])
      (by have hl19 : r19.length = R + 1 := by simp [r19, hlen18]
          exact getD_set_eq_of_lt r19 33 _ (by omega))
      (by rw [getD_set_ne_of_ne r19 33 21 _ (by decide), getD_set_ne_of_ne r18 25 21 _ (by decide),
            hpres18_all 21 (by simp [KeepAll]), hr21])
      (by rw [getD_set_ne_of_ne r19 33 3 _ (by decide), getD_set_ne_of_ne r18 25 3 _ (by decide),
            hpres18_all 3 (by simp [KeepAll]), hr3])
      (by omega)
  have h16_21 := evalRAMB_seq hst16 (evalRAMB_seq hst17 (evalRAMB_seq hst18
    (evalRAMB_seq hst19 (evalRAMB_seq hst20 hst21))))
  have h11_21 := evalRAMB_seq hst11 (evalRAMB_seq hst12 (evalRAMB_seq hst13
    (evalRAMB_seq hst14 (evalRAMB_seq hst15 h16_21))))
  have hm21_pt_full : MemBinField m21 (scr + 2 * h1) (i_idx + 1)
      (u.2.1 * fieldPolyEval (eX x) u.1 + u.2.2) := by
    intro j
    rw [hm21_xor j.val j.isLt, binFieldBit_add, mul_comm u.2.1]
    have h1_bit := hm18_mul j
    have h2_bit : m18.getD (adv_base + 4 * h1 + j.val) false = binFieldBit (i_idx + 1) u.2.2 j := by
      rw [hm18_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
          hm16_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact hm_u3 j
    rw [h1_bit, h2_bit]; rfl
  refine ⟨f21, r21, m21, h11_21, ?_, hlen21, hB21, ?_,
    memBinField_shortPoint m21 (scr + 2 * h1) (i_idx + 1) i_idx hle _ hm21_pt_full, ?_⟩
  · show f - shortPointFuel h1 D1 ≤ f21
    dsimp only [shortPointFuel] at hf ⊢; omega
  · intro j hj
    rw [hpres21 j (by simp only [KeepC1]; omega),
      getD_set_ne_of_ne r19 33 j _ (by omega),
      getD_set_ne_of_ne r18 25 j _ (by omega), hpres18_all j hj]
  · intro addr hw_a
    rw [hm21_o addr (by omega), hm18_o addr (by omega) (by omega),
      hm16_o addr (by omega) (by omega) (by omega)]

/-- Stage 1 composition: `progCopyPub` followed by `progShortPoint`. -/
theorem progPointAdvice1_spec
    (R B i_idx f : ℕ)
    (hR : 44 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (x_base y_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_ax : adv_base + outerN (i_idx + 8) / 256 ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ adv_base)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (hdisj_wx : scr + 8 * 3 ^ (i_idx + 1) ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ B ∧
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = x_base ∧ rs.getD 19 0 = y_base ∧
      rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)))
    (hm_x : MemBits m x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hf : pointAdvice1Fuel (3 ^ (i_idx + 1))
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1))) ≤ f) :
    let k := i_idx + 8
    let n := outerN k
    let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (i_idx + 1) :=
      fun z => explicitBinFieldSeedEquiv (i_idx + 1) (binTruncProj (n ^ 40) (6 * 3 ^ (i_idx + 1)) z)
    let D := (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1)) - 1
    let eX := (finPow2Cast (advice_hD_eq i_idx)).trans (finPow2BinFieldVecEquiv (i_idx + 1) (D + 1))
    let pt := shortPoint (i_idx + 1) i_idx D (advice_hle i_idx) (pub y) (eX x)
    ∃ rem rs' m',
      evalRAMB R B progPointAdvice1 f inp rs m = some (rem, rs', m') ∧
      f - pointAdvice1Fuel (3 ^ (i_idx + 1))
        ((wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1))) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' adv_base (i_idx + 1) (pub y).1 ∧
      MemBinField m' (adv_base + 2 * 3 ^ (i_idx + 1)) (i_idx + 1) (pub y).2.1 ∧
      MemBinField m' (adv_base + 4 * 3 ^ (i_idx + 1)) (i_idx + 1) (pub y).2.2 ∧
      MemBinField m' (scr + 2 * 3 ^ (i_idx + 1)) i_idx pt ∧
      (∀ addr, (addr < adv_base ∨ adv_base + 6 * 3 ^ (i_idx + 1) ≤ addr) →
               (addr < scr ∨ scr + 6 * 3 ^ (i_idx + 1) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  intro k n pub D eX pt
  rcases hB_all with ⟨hB_x, hB_y, hB_a, hB_w, hB2⟩
  rcases hr_in with ⟨hr3, hr21, hr28, hr18, hr19, hr38, hr39, hr41, hr42⟩
  have hfit : 6 * 3 ^ (i_idx + 1) + 2 * 3 ^ i_idx ≤ outerN (i_idx + 8) / 256 := by
    have := advice_fits i_idx; unfold outerN; omega
  obtain ⟨f1, r1, m1, hst1, hf1, hlen1, hB1, hpres1, hm1_u1, hm1_u2, hm1_u3, hm1_o⟩ :=
    progCopyPub_spec R B i_idx f hR y y_base adv_base hdisj_ay inp rs m hlen hB
      ⟨hB_y, hB_a, hB2⟩ ⟨hr3, hr28, hr19, hr39, hr41⟩ hm_y (by dsimp only [pointAdvice1Fuel] at hf; omega)
  have hm1_x : MemBits m1 x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val := by
    intro j hj
    rw [hm1_o _ (by rcases disj_of_le hdisj_ax.symm j hj with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact hm_x j hj
  obtain ⟨f2, r2, m2, hst2, hf2, hlen2, hB2r, hpres2, hm2_pt, hm2_o⟩ :=
    progShortPoint_spec R B i_idx f1 hR x (pub y) x_base adv_base scr hdisj_aw hdisj_wx
      inp r1 m1 hlen1 hB1 ⟨hB_x, hB_a, hB_w, hB2⟩
      ⟨by rw [hpres1 3 (by omega), hr3], by rw [hpres1 21 (by omega), hr21],
       by rw [hpres1 28 (by omega), hr28], by rw [hpres1 18 (by omega), hr18],
       by rw [hpres1 38 (by omega), hr38], by rw [hpres1 39 (by omega), hr39],
       by rw [hpres1 41 (by omega), hr41], by rw [hpres1 42 (by omega), hr42]⟩
      hm1_x hm1_u1 hm1_u2 hm1_u3 (by dsimp only [pointAdvice1Fuel] at hf; omega)
  refine ⟨f2, r2, m2, evalRAMB_seq hst1 hst2,
    by dsimp only [pointAdvice1Fuel, k] at hf ⊢; omega,
    hlen2, hB2r, fun j hj => by rw [hpres2 j hj, hpres1 j hj], ?_, ?_, ?_, hm2_pt, ?_⟩
  · intro j; rw [hm2_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]; exact hm1_u1 j
  · intro j; rw [hm2_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]; exact hm1_u2 j
  · intro j; rw [hm2_o _ (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]; exact hm1_u3 j
  · intro addr ha hw_a; rw [hm2_o addr hw_a, hm1_o addr ha]

set_option maxHeartbeats 600000 in
theorem progPointAdvice2_spec
    (R B i_idx f : ℕ)
    (hR : 44 ≤ R)
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (pt : BinField i_idx)
    (y_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (hdisj_wy : scr + 8 * 3 ^ (i_idx + 1) ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 19 0 = y_base ∧ rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hm_pt : MemBinField m (scr + 2 * 3 ^ (i_idx + 1)) i_idx pt)
    (hf : pointAdvice2Fuel (3 ^ i_idx) ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B progPointAdvice2 f inp rs m = some (rem, rs', m') ∧
      f - pointAdvice2Fuel (3 ^ i_idx) ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBinField m' (adv_base + 6 * 3 ^ (i_idx + 1)) i_idx
        (fieldPolyEval (explicitEnc i_idx (outerN (i_idx + 8)) y) pt) ∧
      (∀ j, 6 * 3 ^ (i_idx + 1) + 2 * 3 ^ i_idx ≤ j → j < outerN (i_idx + 8) / 256 →
        m'.getD (adv_base + j) false = false) ∧
      (∀ addr, (addr < adv_base + 6 * 3 ^ (i_idx + 1) ∨ adv_base + outerN (i_idx + 8) / 256 ≤ addr) →
               (addr < scr + 4 * 3 ^ (i_idx + 1) ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  let h0 := 3 ^ i_idx
  let h1 := 3 ^ (i_idx + 1)
  let n40 := (outerN (i_idx + 8)) ^ 40
  let n256 := outerN (i_idx + 8) / 256
  have hh0_pos : 0 < h0 := by positivity
  have hh1_eq : h1 = 3 * h0 := by dsimp only [h0, h1]; rw [pow_succ]; ring
  have hfit : 6 * h1 + 2 * h0 ≤ n256 := by
    have := advice_fits i_idx; dsimp only [n256, outerN, h0, h1] at *; omega
  rcases hB_all with ⟨hB_y, hB_a, hB_w, hB2⟩
  rcases hr_in with ⟨hr3, hr21, hr28, hr19, hr38, hr39, hr40, hr41, hr43, hr44⟩
  change adv_base + n256 ≤ scr ∨ scr + 8 * h1 ≤ adv_base at hdisj_aw
  change adv_base + n256 ≤ y_base ∨ y_base + n40 ≤ adv_base at hdisj_ay
  change scr + 8 * h1 ≤ y_base ∨ y_base + n40 ≤ scr at hdisj_wy
  change y_base + n40 ≤ B at hB_y
  change adv_base + n256 ≤ B at hB_a
  change scr + 8 * h1 ≤ B at hB_w
  change rs.getD 40 0 = h0 at hr40
  change rs.getD 41 0 = h1 at hr41
  change rs.getD 43 0 = n40 at hr43
  change rs.getD 44 0 = n256 at hr44
  change MemBits m y_base n40 y.val at hm_y
  change pointAdvice2Fuel h0 n40 n256 ≤ f at hf
  let KeepAll : ℕ → Prop := fun j => j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j
  -- Setup registers for progEvalBitsPoly
  let s1 := rs.set 26 (2 * h1)
  have hst1 : evalRAMB R B (progAdd 26 41 41) f inp rs m = some (f - 1, s1, m) := by
    conv_lhs => rw [show f = (f - 1) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB, hr41]; simp [s1, h1, two_mul]
  have hBs1 : RegsBound R B s1 := regsBound_set hB 26 _ (by omega)
  let s2 := s1.set 20 y_base
  have hst2 : evalRAMB R B (progAdd 20 19 28) (f - 1) inp s1 m = some (f - 2, s2, m) := by
    conv_lhs => rw [show f - 1 = (f - 2) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs1,
      getD_set_ne_of_ne rs 26 19 _ (by decide), hr19,
      getD_set_ne_of_ne rs 26 28 _ (by decide), hr28, add_zero]
  have hBs2 : RegsBound R B s2 := regsBound_set hBs1 20 _ (by omega)
  let s3 := s2.set 22 (scr + 2 * h1)
  have hst3 : evalRAMB R B (progAdd 22 38 26) (f - 2) inp s2 m = some (f - 3, s3, m) := by
    conv_lhs => rw [show f - 2 = (f - 3) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs2,
      getD_set_ne_of_ne s1 20 38 _ (by decide), getD_set_ne_of_ne rs 26 38 _ (by decide), hr38,
      getD_set_ne_of_ne s1 20 26 _ (by decide), getD_set_eq_of_lt rs 26 _ (by omega)]
  have hBs3 : RegsBound R B s3 := regsBound_set hBs2 22 _ (by omega)
  let s4 := s3.set 24 (scr + 4 * h1)
  have hst4 : evalRAMB R B (progAdd 24 22 26) (f - 3) inp s3 m = some (f - 4, s4, m) := by
    conv_lhs => rw [show f - 3 = (f - 4) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    have hl2 : s2.length = R + 1 := by simp [s2, s1, hlen]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs3,
      getD_set_eq_of_lt s2 22 _ (by omega), getD_set_ne_of_ne s2 22 26 _ (by decide),
      getD_set_ne_of_ne s1 20 26 _ (by decide), getD_set_eq_of_lt rs 26 _ (by omega)]
    simp [s4]; ring_nf
  have hBs4 : RegsBound R B s4 := regsBound_set hBs3 24 _ (by omega)
  let s5 := s4.set 25 (scr + 6 * h1)
  have hst5 : evalRAMB R B (progAdd 25 24 26) (f - 4) inp s4 m = some (f - 5, s5, m) := by
    conv_lhs => rw [show f - 4 = (f - 5) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    have hl3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen]
    dsimp only [s4, s3, s2]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs4,
      getD_set_eq_of_lt s3 24 _ (by omega), getD_set_ne_of_ne _ 24 26 _ (by decide),
      getD_set_ne_of_ne _ 22 26 _ (by decide), getD_set_ne_of_ne _ 20 26 _ (by decide),
      getD_set_eq_of_lt rs 26 _ (by omega)]
    simp [s5]; ring_nf
  have hBs5 : RegsBound R B s5 := regsBound_set hBs4 25 _ (by omega)
  let s6 := s5.set 23 (adv_base + 2 * h1)
  have hst6 : evalRAMB R B (progAdd 23 39 26) (f - 5) inp s5 m = some (f - 6, s6, m) := by
    conv_lhs => rw [show f - 5 = (f - 6) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    dsimp only [s5, s4, s3, s2]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs5,
      getD_set_ne_of_ne _ 25 39 _ (by decide), getD_set_ne_of_ne _ 24 39 _ (by decide),
      getD_set_ne_of_ne _ 22 39 _ (by decide), getD_set_ne_of_ne _ 20 39 _ (by decide),
      getD_set_ne_of_ne rs 26 39 _ (by decide), hr39,
      getD_set_ne_of_ne _ 25 26 _ (by decide), getD_set_ne_of_ne _ 24 26 _ (by decide),
      getD_set_ne_of_ne _ 22 26 _ (by decide), getD_set_ne_of_ne _ 20 26 _ (by decide),
      getD_set_eq_of_lt rs 26 _ (by omega)]
  have hBs6 : RegsBound R B s6 := regsBound_set hBs5 23 _ (by omega)
  let s7 := s6.set 23 (adv_base + 4 * h1)
  have hst7 : evalRAMB R B (progAdd 23 23 26) (f - 6) inp s6 m = some (f - 7, s7, m) := by
    conv_lhs => rw [show f - 6 = (f - 7) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    have hl5 : s5.length = R + 1 := by simp [s5, s4, s3, s2, s1, hlen]
    dsimp only [s6, s5, s4, s3, s2]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs6,
      getD_set_eq_of_lt s5 23 _ (by omega), getD_set_ne_of_ne _ 23 26 _ (by decide),
      getD_set_ne_of_ne _ 25 26 _ (by decide), getD_set_ne_of_ne _ 24 26 _ (by decide),
      getD_set_ne_of_ne _ 22 26 _ (by decide), getD_set_ne_of_ne _ 20 26 _ (by decide),
      getD_set_eq_of_lt rs 26 _ (by omega)]
    simp [s7]; ring_nf
  have hBs7 : RegsBound R B s7 := regsBound_set hBs6 23 _ (by omega)
  let s8 := s7.set 23 (adv_base + 6 * h1)
  have hst8 : evalRAMB R B (progAdd 23 23 26) (f - 7) inp s7 m = some (f - 8, s8, m) := by
    conv_lhs => rw [show f - 7 = (f - 8) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    have hl6 : s6.length = R + 1 := by simp [s6, s5, s4, s3, s2, s1, hlen]
    dsimp only [s7, s6, s5, s4, s3, s2]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs7,
      getD_set_eq_of_lt s6 23 _ (by omega), getD_set_ne_of_ne _ 23 26 _ (by decide),
      getD_set_ne_of_ne _ 23 26 _ (by decide), getD_set_ne_of_ne _ 25 26 _ (by decide),
      getD_set_ne_of_ne _ 24 26 _ (by decide), getD_set_ne_of_ne _ 22 26 _ (by decide),
      getD_set_ne_of_ne _ 20 26 _ (by decide), getD_set_eq_of_lt rs 26 _ (by omega)]
    simp [s8]; ring_nf
  have hBs8 : RegsBound R B s8 := regsBound_set hBs7 23 _ (by omega)
  let s9 := s8.set 26 h0
  have hst9 : evalRAMB R B (progAdd 26 40 28) (f - 8) inp s8 m = some (f - 9, s9, m) := by
    conv_lhs => rw [show f - 8 = (f - 9) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs8,
      getD_set_ne_of_ne _ 23 40 _ (by decide), getD_set_ne_of_ne _ 23 40 _ (by decide),
      getD_set_ne_of_ne _ 23 40 _ (by decide), getD_set_ne_of_ne _ 25 40 _ (by decide),
      getD_set_ne_of_ne _ 24 40 _ (by decide), getD_set_ne_of_ne _ 22 40 _ (by decide),
      getD_set_ne_of_ne _ 20 40 _ (by decide), getD_set_ne_of_ne _ 26 40 _ (by decide), hr40,
      getD_set_ne_of_ne _ 23 28 _ (by decide), getD_set_ne_of_ne _ 23 28 _ (by decide),
      getD_set_ne_of_ne _ 23 28 _ (by decide), getD_set_ne_of_ne _ 25 28 _ (by decide),
      getD_set_ne_of_ne _ 24 28 _ (by decide), getD_set_ne_of_ne _ 22 28 _ (by decide),
      getD_set_ne_of_ne _ 20 28 _ (by decide), getD_set_ne_of_ne _ 26 28 _ (by decide), hr28, add_zero]
  have hBs9 : RegsBound R B s9 := regsBound_set hBs8 26 h0 (by omega)
  let s10 := s9.set 30 n40
  have hst10 : evalRAMB R B (progAdd 30 43 28) (f - 9) inp s9 m = some (f - 10, s10, m) := by
    conv_lhs => rw [show f - 9 = (f - 10) + 1 by dsimp only [pointAdvice2Fuel] at hf; omega]
    dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBs9,
      getD_set_ne_of_ne _ 26 43 _ (by decide), getD_set_ne_of_ne _ 23 43 _ (by decide),
      getD_set_ne_of_ne _ 23 43 _ (by decide), getD_set_ne_of_ne _ 23 43 _ (by decide),
      getD_set_ne_of_ne _ 25 43 _ (by decide), getD_set_ne_of_ne _ 24 43 _ (by decide),
      getD_set_ne_of_ne _ 22 43 _ (by decide), getD_set_ne_of_ne _ 20 43 _ (by decide),
      getD_set_ne_of_ne _ 26 43 _ (by decide), hr43,
      getD_set_ne_of_ne _ 26 28 _ (by decide), getD_set_ne_of_ne _ 23 28 _ (by decide),
      getD_set_ne_of_ne _ 23 28 _ (by decide), getD_set_ne_of_ne _ 23 28 _ (by decide),
      getD_set_ne_of_ne _ 25 28 _ (by decide), getD_set_ne_of_ne _ 24 28 _ (by decide),
      getD_set_ne_of_ne _ 22 28 _ (by decide), getD_set_ne_of_ne _ 20 28 _ (by decide),
      getD_set_ne_of_ne _ 26 28 _ (by decide), hr28, add_zero]
  have hBs10 : RegsBound R B s10 := regsBound_set hBs9 30 n40 (by omega)
  have hlen10 : s10.length = R + 1 := by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hlen]
  have hpres10 : ∀ j, KeepAll j → s10.getD j 0 = rs.getD j 0 := by
    intro j hj
    dsimp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    rw [getD_set_ne_of_ne _ 30 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 26 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 25 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 24 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 22 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 20 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 26 j _ (by simp only [KeepAll] at hj; omega)]
  obtain ⟨f11, r11, m11, hst11, hf11, hlen11, hB11, hpres11, hm11_v, hm11_o⟩ :=
    progEvalBitsPoly_spec R B i_idx n40 (f - 10) (by omega)
      y_base (scr + 2 * h1) (adv_base + 6 * h1) (scr + 4 * h1) (scr + 6 * h1) pt
      (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (Or.inl (by omega))
      (by rcases hdisj_aw with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (Or.inr (by omega)) (Or.inr (by omega))
      (by rcases hdisj_ay with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_wy with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hdisj_wy with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      inp s10 m hlen10 hBs10 ⟨by omega, hB_y, by omega, by omega, by omega⟩ hB2
      ⟨by rw [hpres10 3 (by simp [KeepAll]), hr3],
       by rw [hpres10 21 (by simp [KeepAll]), hr21],
       by rw [hpres10 28 (by simp [KeepAll]), hr28],
       by have hl1 : s1.length = R + 1 := by simp [s1, hlen]
          dsimp only [s10, s9, s8, s7, s6, s5, s4, s3]
          rw [getD_set_ne_of_ne _ 30 20 _ (by decide), getD_set_ne_of_ne _ 26 20 _ (by decide),
            getD_set_ne_of_ne _ 23 20 _ (by decide), getD_set_ne_of_ne _ 23 20 _ (by decide),
            getD_set_ne_of_ne _ 23 20 _ (by decide), getD_set_ne_of_ne _ 25 20 _ (by decide),
            getD_set_ne_of_ne _ 24 20 _ (by decide), getD_set_ne_of_ne _ 22 20 _ (by decide),
            getD_set_eq_of_lt s1 20 _ (by omega)],
       by have hl2 : s2.length = R + 1 := by simp [s2, s1, hlen]
          dsimp only [s10, s9, s8, s7, s6, s5, s4]
          rw [getD_set_ne_of_ne _ 30 22 _ (by decide), getD_set_ne_of_ne _ 26 22 _ (by decide),
            getD_set_ne_of_ne _ 23 22 _ (by decide), getD_set_ne_of_ne _ 23 22 _ (by decide),
            getD_set_ne_of_ne _ 23 22 _ (by decide), getD_set_ne_of_ne _ 25 22 _ (by decide),
            getD_set_ne_of_ne _ 24 22 _ (by decide), getD_set_eq_of_lt s2 22 _ (by omega)],
       by have hl7 : s7.length = R + 1 := by simp [s7, s6, s5, s4, s3, s2, s1, hlen]
          dsimp only [s10, s9]
          rw [getD_set_ne_of_ne _ 30 23 _ (by decide), getD_set_ne_of_ne _ 26 23 _ (by decide),
            getD_set_eq_of_lt s7 23 _ (by omega)],
       by have hl3 : s3.length = R + 1 := by simp [s3, s2, s1, hlen]
          dsimp only [s10, s9, s8, s7, s6, s5]
          rw [getD_set_ne_of_ne _ 30 24 _ (by decide), getD_set_ne_of_ne _ 26 24 _ (by decide),
            getD_set_ne_of_ne _ 23 24 _ (by decide), getD_set_ne_of_ne _ 23 24 _ (by decide),
            getD_set_ne_of_ne _ 23 24 _ (by decide), getD_set_ne_of_ne _ 25 24 _ (by decide),
            getD_set_eq_of_lt s3 24 _ (by omega)],
       by have hl4 : s4.length = R + 1 := by simp [s4, s3, s2, s1, hlen]
          dsimp only [s10, s9, s8, s7, s6]
          rw [getD_set_ne_of_ne _ 30 25 _ (by decide), getD_set_ne_of_ne _ 26 25 _ (by decide),
            getD_set_ne_of_ne _ 23 25 _ (by decide), getD_set_ne_of_ne _ 23 25 _ (by decide),
            getD_set_ne_of_ne _ 23 25 _ (by decide), getD_set_eq_of_lt s4 25 _ (by omega)],
       by have hl8 : s8.length = R + 1 := by simp [s8, s7, s6, s5, s4, s3, s2, s1, hlen]
          rw [getD_set_ne_of_ne s9 30 26 _ (by decide), getD_set_eq_of_lt s8 26 _ (by omega)],
       by have hl9 : s9.length = R + 1 := by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hlen]
          exact getD_set_eq_of_lt s9 30 _ (by omega)⟩
      hm_pt (by show n40 * evalBitsPolyStepFuel h0 + 14 * h0 + 4 ≤ f - 10
                dsimp only [pointAdvice2Fuel] at hf; omega)
  change f - 10 - (n40 * evalBitsPolyStepFuel h0 + 14 * h0 + 4) ≤ f11 at hf11
  have hf11_ge : 6 * n256 + 6 ≤ f11 := by
    dsimp only [pointAdvice2Fuel] at hf; omega
  have hr11_23 : r11.getD 23 0 = adv_base + 6 * h1 := by
    rw [hpres11 23 (by omega)]
    have hl7 : s7.length = R + 1 := by simp [s7, s6, s5, s4, s3, s2, s1, hlen]
    dsimp only [s10, s9]
    rw [getD_set_ne_of_ne _ 30 23 _ (by decide), getD_set_ne_of_ne _ 26 23 _ (by decide),
      getD_set_eq_of_lt s7 23 _ (by omega)]
  have hpres11_all : ∀ j, KeepAll j → r11.getD j 0 = rs.getD j 0 := by
    intro j hj; rw [hpres11 j (by simp only [KeepAll] at hj; omega), hpres10 j hj]
  -- Zero tail
  let r12 := r11.set 26 (2 * h0)
  have hst12 : evalRAMB R B (progAdd 26 40 40) f11 inp r11 m11 = some (f11 - 1, r12, m11) := by
    conv_lhs => rw [show f11 = (f11 - 1) + 1 by omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hB11, hpres11_all 40 (by simp [KeepAll]), hr40]
    simp [r12, h0, two_mul]
  have hBr12 : RegsBound R B r12 := regsBound_set hB11 26 _ (by omega)
  let r13 := r12.set 23 (adv_base + 6 * h1 + 2 * h0)
  have hst13 : evalRAMB R B (progAdd 23 23 26) (f11 - 1) inp r12 m11 = some (f11 - 2, r13, m11) := by
    conv_lhs => rw [show f11 - 1 = (f11 - 2) + 1 by omega]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr12,
      getD_set_ne_of_ne r11 26 23 _ (by decide), hr11_23, getD_set_eq_of_lt r11 26 _ (by omega)]
  have hBr13 : RegsBound R B r13 := regsBound_set hBr12 23 _ (by omega)
  let r14 := r13.set 33 (adv_base + n256)
  have hst14 : evalRAMB R B (progAdd 33 39 44) (f11 - 2) inp r13 m11 = some (f11 - 3, r14, m11) := by
    conv_lhs => rw [show f11 - 2 = (f11 - 3) + 1 by omega]
    dsimp only [r13, r12]
    rw [evalRAMB_add (by omega) (by omega) (by omega) hBr13,
      getD_set_ne_of_ne _ 23 39 _ (by decide), getD_set_ne_of_ne _ 26 39 _ (by decide),
      hpres11_all 39 (by simp [KeepAll]), hr39,
      getD_set_ne_of_ne _ 23 44 _ (by decide), getD_set_ne_of_ne _ 26 44 _ (by decide),
      hpres11_all 44 (by simp [KeepAll]), hr44]
  have hBr14 : RegsBound R B r14 := regsBound_set hBr13 33 _ hB_a
  let tailLen := n256 - (6 * h1 + 2 * h0)
  let r15 := r14.set 33 tailLen
  have hst15 : evalRAMB R B (progSub 33 33 23) (f11 - 3) inp r14 m11 = some (f11 - 4, r15, m11) := by
    conv_lhs => rw [show f11 - 3 = (f11 - 4) + 1 by omega]
    have hl12 : r12.length = R + 1 := by simp [r12, hlen11]
    have hl13 : r13.length = R + 1 := by simp [r13, hl12]
    rw [evalRAMB_sub (by omega) (by omega) (by omega) hBr14,
      getD_set_eq_of_lt r13 33 _ (by omega),
      getD_set_ne_of_ne r13 33 23 _ (by decide), getD_set_eq_of_lt r12 23 _ (by omega)]
    have hsub : adv_base + n256 - (adv_base + 6 * h1 + 2 * h0) = tailLen := by dsimp only [tailLen]; omega
    rw [hsub]
  have hBr15 : RegsBound R B r15 := regsBound_set hBr14 33 tailLen (by dsimp only [tailLen]; omega)
  have hlen15 : r15.length = R + 1 := by simp [r15, r14, r13, r12, hlen11]
  have hpres15_all : ∀ j, KeepAll j → r15.getD j 0 = rs.getD j 0 := by
    intro j hj
    dsimp only [r15, r14, r13, r12]
    rw [getD_set_ne_of_ne _ 33 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 33 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 23 j _ (by simp only [KeepAll] at hj; omega),
      getD_set_ne_of_ne _ 26 j _ (by simp only [KeepAll] at hj; omega), hpres11_all j hj]
  obtain ⟨f16, r16, m16, hst16, hf16, hlen16, hB16, _, hpres16, hm16_z, hm16_o⟩ :=
    progMemZero_spec R B 23 33 28 3 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      KeepAll (by simp [KeepAll])
      (adv_base + 6 * h1 + 2 * h0) tailLen (f11 - 4) inp r15 m11 hlen15 hBr15
      (by dsimp only [tailLen]; omega)
      (by have hl12 : r12.length = R + 1 := by simp [r12, hlen11]
          dsimp only [r15, r14]
          rw [getD_set_ne_of_ne _ 33 23 _ (by decide), getD_set_ne_of_ne _ 33 23 _ (by decide),
            getD_set_eq_of_lt r12 23 _ (by omega)])
      (by have hl14 : r14.length = R + 1 := by simp [r14, r13, r12, hlen11]
          exact getD_set_eq_of_lt r14 33 _ (by omega))
      (by rw [hpres15_all 28 (by simp [KeepAll]), hr28])
      (by rw [hpres15_all 3 (by simp [KeepAll]), hr3])
      (by dsimp only [tailLen]; omega)
  have h9_16 := evalRAMB_seq hst9 (evalRAMB_seq hst10 (evalRAMB_seq hst11
    (evalRAMB_seq hst12 (evalRAMB_seq hst13 (evalRAMB_seq hst14 (evalRAMB_seq hst15 hst16))))))
  have h1_16 := evalRAMB_seq hst1 (evalRAMB_seq hst2 (evalRAMB_seq hst3
    (evalRAMB_seq hst4 (evalRAMB_seq hst5 (evalRAMB_seq hst6 (evalRAMB_seq hst7 (evalRAMB_seq hst8 h9_16)))))))
  refine ⟨f16, r16, m16, h1_16, ?_, hlen16, hB16,
    fun j hj => by rw [hpres16 j hj, hpres15_all j hj], ?_, ?_, ?_⟩
  · show f - pointAdvice2Fuel h0 n40 n256 ≤ f16
    dsimp only [pointAdvice2Fuel, tailLen] at hf ⊢; omega
  · intro j
    rw [hm16_o _ (by omega), explicitEnc_polyEval_eq]
    have hsum : (∑ t : Fin n40,
        (if m.getD (y_base + t.val) false then (1 : BinField i_idx) else 0) * pt ^ t.val) =
        (∑ t : Fin n40, (if y.val.testBit t.val then (1 : BinField i_idx) else 0) * pt ^ t.val) := by
      refine Finset.sum_congr rfl fun t _ => by rw [hm_y t.val t.isLt]
    rw [← hsum]; exact hm11_v j
  · intro j hj1 hj2
    rw [show adv_base + j = adv_base + 6 * h1 + 2 * h0 + (j - (6 * h1 + 2 * h0)) by omega]
    exact hm16_z (j - (6 * h1 + 2 * h0)) (by dsimp only [tailLen, n256] at *; omega)
  · intro addr ha hw_a
    rw [hm16_o addr (by dsimp only [tailLen]; omega),
      hm11_o addr (by omega) (by omega) (by omega)]

/-- Full `progPointAdvice` specification: 15-line composition of stages 1 and 2! -/
theorem progPointAdvice_spec
    (R B i_idx f : ℕ)
    (hR : 44 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (x_base y_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_ax : adv_base + outerN (i_idx + 8) / 256 ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ adv_base)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (hdisj_wx : scr + 8 * 3 ^ (i_idx + 1) ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ scr)
    (hdisj_wy : scr + 8 * 3 ^ (i_idx + 1) ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ B ∧
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = x_base ∧ rs.getD 19 0 = y_base ∧
      rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_x : MemBits m x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hf : pointAdviceFuel (3 ^ i_idx) (3 ^ (i_idx + 1))
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)))
      ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ f) :
    let k := i_idx + 8
    let n := outerN k
    let pub : Fin (2 ^ (n ^ 40)) → PublicTriple (i_idx + 1) :=
      fun z => explicitBinFieldSeedEquiv (i_idx + 1) (binTruncProj (n ^ 40) (6 * 3 ^ (i_idx + 1)) z)
    let D := (wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1)) - 1
    let eX := (finPow2Cast (advice_hD_eq i_idx)).trans (finPow2BinFieldVecEquiv (i_idx + 1) (D + 1))
    let point : PublicTriple (i_idx + 1) → Fin (2 ^ (wideField k * 2 ^ (outerDx k))) → BinField i_idx :=
      fun u z => shortPoint (i_idx + 1) i_idx D (advice_hle i_idx) u (eX z)
    let adv := explicitAdviceCode i_idx (pointAdvice pub point (explicitEnc i_idx n) x y)
    ∃ rem rs' m',
      evalRAMB R B progPointAdvice f inp rs m = some (rem, rs', m') ∧
      f - pointAdviceFuel (3 ^ i_idx) (3 ^ (i_idx + 1))
        ((wideField k * 2 ^ (outerDx k)) / (2 * 3 ^ (i_idx + 1))) (n ^ 40) (n / 256) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ 38 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      (∀ idx : Fin (n / 256), m'.getD (adv_base + idx.val) false = adv idx) ∧
      (∀ addr, (addr < adv_base ∨ adv_base + n / 256 ≤ addr) →
               (addr < scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ addr) →
               m'.getD addr false = m.getD addr false) := by
  intro k n pub D eX point adv
  rcases hB_all with ⟨hB_x, hB_y, hB_a, hB_w, hB2⟩
  rcases hr_in with ⟨hr3, hr21, hr28, hr18, hr19, hr38, hr39, hr40, hr41, hr42, hr43, hr44⟩
  have hfit : 6 * 3 ^ (i_idx + 1) + 2 * 3 ^ i_idx ≤ outerN (i_idx + 8) / 256 := by
    have := advice_fits i_idx; unfold outerN; omega
  obtain ⟨f1, r1, m1, hst1, hf1, hlen1, hB1, hpres1, hm1_u1, hm1_u2, hm1_u3, hm1_pt, hm1_o⟩ :=
    progPointAdvice1_spec R B i_idx f hR x y x_base y_base adv_base scr
      hdisj_aw hdisj_ax hdisj_ay hdisj_wx inp rs m hlen hB
      ⟨hB_x, hB_y, hB_a, hB_w, hB2⟩ ⟨hr3, hr21, hr28, hr18, hr19, hr38, hr39, hr41, hr42⟩
      hm_x hm_y (by dsimp only [pointAdviceFuel] at hf; omega)
  have hm1_y : MemBits m1 y_base ((outerN (i_idx + 8)) ^ 40) y.val := by
    intro j hj
    have hda := disj_of_le hdisj_ay.symm j hj
    have hdw := disj_of_le hdisj_wy.symm j hj
    rw [hm1_o _ (by rcases hda with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
      (by rcases hdw with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact hm_y j hj
  obtain ⟨f2, r2, m2, hst2, hf2, hlen2, hB2r, hpres2, hm2_v, hm2_z, hm2_o⟩ :=
    progPointAdvice2_spec R B i_idx f1 hR y (point (pub y) x) y_base adv_base scr
      hdisj_aw hdisj_ay hdisj_wy inp r1 m1 hlen1 hB1 ⟨hB_y, hB_a, hB_w, hB2⟩
      ⟨by rw [hpres1 3 (by omega), hr3], by rw [hpres1 21 (by omega), hr21],
       by rw [hpres1 28 (by omega), hr28], by rw [hpres1 19 (by omega), hr19],
       by rw [hpres1 38 (by omega), hr38], by rw [hpres1 39 (by omega), hr39],
       by rw [hpres1 40 (by omega), hr40], by rw [hpres1 41 (by omega), hr41],
       by rw [hpres1 43 (by omega), hr43], by rw [hpres1 44 (by omega), hr44]⟩
      hm1_y hm1_pt (by dsimp only [pointAdviceFuel] at hf; omega)
  refine ⟨f2, r2, m2, evalRAMB_seq hst1 hst2,
    by dsimp only [pointAdviceFuel, k, n] at hf ⊢; omega,
    hlen2, hB2r, fun j hj => by rw [hpres2 j hj, hpres1 j hj], ?_, ?_⟩
  · intro idx
    have hadv_def : adv idx =
        if h1' : idx.val < 2 * 3 ^ (i_idx + 1) then binFieldBit (i_idx + 1) (pub y).1 ⟨idx.val, h1'⟩
        else if h2' : idx.val < 2 * (2 * 3 ^ (i_idx + 1)) then
          binFieldBit (i_idx + 1) (pub y).2.1 ⟨idx.val - 2 * 3 ^ (i_idx + 1), by omega⟩
        else if h3' : idx.val < 3 * (2 * 3 ^ (i_idx + 1)) then
          binFieldBit (i_idx + 1) (pub y).2.2 ⟨idx.val - 2 * (2 * 3 ^ (i_idx + 1)), by omega⟩
        else if h4' : idx.val < 3 * (2 * 3 ^ (i_idx + 1)) + 2 * 3 ^ i_idx then
          binFieldBit i_idx (fieldPolyEval (explicitEnc i_idx n y) (point (pub y) x))
            ⟨idx.val - 3 * (2 * 3 ^ (i_idx + 1)), by omega⟩
        else false := by
      dsimp only [adv, explicitAdviceCode, pointAdvice, Function.Embedding.coeFn_mk]; rfl
    rw [hadv_def]
    by_cases hc1 : idx.val < 2 * 3 ^ (i_idx + 1)
    · rw [dif_pos hc1, hm2_o _ (by omega)
        (by rcases disj_of_le hdisj_aw idx.val idx.isLt with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact hm1_u1 ⟨idx.val, hc1⟩
    · rw [dif_neg hc1]
      by_cases hc2 : idx.val < 2 * (2 * 3 ^ (i_idx + 1))
      · rw [dif_pos hc2, hm2_o _ (by omega)
          (by rcases disj_of_le hdisj_aw idx.val idx.isLt with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        rw [show adv_base + idx.val = adv_base + 2 * 3 ^ (i_idx + 1) + (idx.val - 2 * 3 ^ (i_idx + 1)) by omega]
        exact hm1_u2 ⟨idx.val - 2 * 3 ^ (i_idx + 1), by omega⟩
      · rw [dif_neg hc2]
        by_cases hc3 : idx.val < 3 * (2 * 3 ^ (i_idx + 1))
        · rw [dif_pos hc3, hm2_o _ (by omega)
            (by rcases disj_of_le hdisj_aw idx.val idx.isLt with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          rw [show adv_base + idx.val = adv_base + 4 * 3 ^ (i_idx + 1) + (idx.val - 2 * (2 * 3 ^ (i_idx + 1))) by omega]
          exact hm1_u3 ⟨idx.val - 2 * (2 * 3 ^ (i_idx + 1)), by omega⟩
        · rw [dif_neg hc3]
          by_cases hc4 : idx.val < 3 * (2 * 3 ^ (i_idx + 1)) + 2 * 3 ^ i_idx
          · rw [dif_pos hc4]
            rw [show adv_base + idx.val = adv_base + 6 * 3 ^ (i_idx + 1) + (idx.val - 3 * (2 * 3 ^ (i_idx + 1))) by omega]
            exact hm2_v ⟨idx.val - 3 * (2 * 3 ^ (i_idx + 1)), by omega⟩
          · rw [dif_neg hc4]
            exact hm2_z idx.val (by omega) idx.isLt
  · intro addr ha hw_a
    dsimp only [k, n] at ha
    rw [hm2_o addr (by omega) (by omega), hm1_o addr (by omega) (by omega)]

end PointAdviceRAM

end Erdos78CZ16

end

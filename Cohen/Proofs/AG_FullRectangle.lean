module

public import Mod2y45_Choice
public import AG_GUVScale

@[expose] public section


/-!
# AG_FullRectangle: Unconditional Explicit Two-Source Rectangle Disperser (`k ≥ 210`)

Closes ALL 7 numeric hypotheses (`hsl`, `hseed`, `hK`, `hgap`, `hprec`, `he`, `hroom`) of
`Mod2y45_Choice.choice_rectangle45` using `AG_GUVScale.guvCohenScale_bounds`, yielding an
**unconditional** (zero remaining numeric, extractor, or RS hypotheses!) two-source rectangle
disperser for every scale `k = i + 8 ≥ 210`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section UnconditionalRectangle

private lemma pow_clog_two_le (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases hx1 : x ≤ 1
  · have h1 : x = 1 := by omega
    subst h1; simp
  · have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hlt : 2 ^ (Nat.clog 2 x - 1) < x := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    have hpow : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- For `m ≥ 67`, `5 * 10^19 * (3 * m + 9)^3 ≤ 3^m`. -/
private lemma poly_cube_le_three_pow (m : ℕ) (hm : 67 ≤ m) :
    5 * 10 ^ 19 * (3 * m + 9) ^ 3 ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hstep : (3 * (j + 1) + 9) ^ 3 ≤ 3 * (3 * j + 9) ^ 3 := by
        let t := 3 * j + 9
        have ht : 210 ≤ t := by dsimp only [t]; omega
        have h1 : (3 * (j + 1) + 9) ^ 3 = t ^ 3 + 9 * t ^ 2 + 27 * t + 27 := by dsimp only [t]; ring
        have h2 : 3 * (3 * j + 9) ^ 3 = 3 * t ^ 3 := rfl
        rw [h1, h2]
        have hsq : 210 * t ^ 2 ≤ t ^ 3 := by
          calc 210 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht
            _ = t ^ 3 := by ring
        have hlin : 210 * t ≤ t ^ 2 := by
          calc 210 * t ≤ t * t := Nat.mul_le_mul_right _ ht
            _ = t ^ 2 := (sq t).symm
        linarith
      calc 5 * 10 ^ 19 * (3 * (j + 1) + 9) ^ 3
          ≤ 5 * 10 ^ 19 * (3 * (3 * j + 9) ^ 3) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (5 * 10 ^ 19 * (3 * j + 9) ^ 3) := by ring
        _ ≤ 3 * 3 ^ j := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (j + 1) := (pow_succ' 3 j).symm

/-- Parameter selector for `choice_rectangle45` at scale `k = i + 8`. -/
def fullD (k : ℕ) : ℕ := 40000 * k
def fullP (k : ℕ) : ℕ := 200000 * k * outerDx k
def fullE (k : ℕ) : ℕ := Nat.clog 2 (fullP k) + 4 + gap45 (fullP k) (fullD k)
def fullNMin (k : ℕ) : ℕ := (outerN k) ^ 7 * 2 ^ (outerDx k)

private lemma full_hpoly (k : ℕ) (hk : 210 ≤ k) :
    5 * 10 ^ 19 * k ^ 3 ≤ outerDx k := by
  let m := (k - 7) / 3
  have hm : 67 ≤ m := by dsimp only [m]; omega
  have hk_le_m : k ≤ 3 * m + 9 := by dsimp only [m]; omega
  have h1 := poly_cube_le_three_pow m hm
  have hk3 : k ^ 3 ≤ (3 * m + 9) ^ 3 := Nat.pow_le_pow_left hk_le_m 3
  calc 5 * 10 ^ 19 * k ^ 3 ≤ 5 * 10 ^ 19 * (3 * m + 9) ^ 3 := Nat.mul_le_mul_left _ hk3
    _ ≤ 3 ^ m := h1
    _ = outerDx k := rfl

private lemma full_dx3_le_n (k : ℕ) (hk : 7 ≤ k) : 4374 * (outerDx k) ^ 3 ≤ outerN k := by
  let m := (k - 7) / 3
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show 7 + m * 3 ≤ k by dsimp only [m]; omega)
  rw [pow_add, pow_mul] at hp
  change 3 ^ 7 * (outerDx k) ^ 3 ≤ 3 ^ k at hp
  have h2 : 2 * (3 ^ 7 * (outerDx k) ^ 3) ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 hp
  have h4374 : 2 * (3 ^ 7 * (outerDx k) ^ 3) = 4374 * (outerDx k) ^ 3 := by ring
  rw [h4374] at h2
  exact h2

private lemma full_e_le (k : ℕ) (hk : 210 ≤ k) :
    gap45 (fullP k) (fullD k) ≤ 6 * outerDx k ∧ fullE k ≤ 7 * outerDx k := by
  let dx := outerDx k
  let m := (k - 7) / 3
  have hdx1 : 1 ≤ dx := Nat.one_le_pow _ 3 (by decide)
  have hpoly : 5 * 10 ^ 19 * k ^ 3 ≤ dx := full_hpoly k hk
  have hk2_dx : 10 ^ 10 * k ^ 2 ≤ dx := by
    have hk2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hk_dx : 10 ^ 10 * k ≤ dx := by
    have hk1 : k ≤ k ^ 2 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hPd_le_dx2 : (fullP k + 2) * fullD k + 3 ≤ dx ^ 2 := by
    unfold fullP fullD
    have h1 : (200000 * k * dx + 2) * (40000 * k) + 3 ≤ 10 ^ 10 * k ^ 2 * dx := by nlinarith
    calc (200000 * k * dx + 2) * (40000 * k) + 3 ≤ 10 ^ 10 * k ^ 2 * dx := h1
      _ ≤ dx * dx := Nat.mul_le_mul_right dx hk2_dx
      _ = dx ^ 2 := (sq dx).symm
  have hdx2_le_2pow : dx ^ 2 ≤ 2 ^ (2 * k) := by
    have h1 : dx ^ 2 = 3 ^ (2 * m) := by dsimp only [dx, outerDx, m]; rw [← pow_mul]; congr 1; ring
    rw [h1]
    have h2 : 3 ^ (2 * m) ≤ 4 ^ (2 * m) := Nat.pow_le_pow_left (by decide) _
    have h3 : 4 ^ (2 * m) = 2 ^ (4 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
    have h4 : 4 * m ≤ 2 * k := by dsimp only [m]; omega
    calc 3 ^ (2 * m) ≤ 4 ^ (2 * m) := h2
      _ = 2 ^ (4 * m) := h3
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) h4
  have hloss_le : loss45 (fullP k) (fullD k) ≤ 2 * k := by
    unfold loss45
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact hPd_le_dx2.trans hdx2_le_2pow
  have hclogP_le : Nat.clog 2 (fullP k) ≤ 2 * k := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hle : fullP k ≤ (fullP k + 2) * fullD k + 3 := by
      unfold fullD
      have h1 : 1 ≤ 40000 * k := by omega
      calc fullP k ≤ fullP k + 2 := by omega
        _ = (fullP k + 2) * 1 := (mul_one _).symm
        _ ≤ (fullP k + 2) * (40000 * k) := Nat.mul_le_mul_left _ h1
        _ ≤ (fullP k + 2) * (40000 * k) + 3 := by omega
    exact (hle.trans hPd_le_dx2).trans hdx2_le_2pow
  have hPdiv : fullP k / (fullD k + 1) ≤ 5 * dx := by
    apply Nat.div_le_of_le_mul
    unfold fullP fullD
    change 200000 * k * dx ≤ (40000 * k + 1) * (5 * dx)
    nlinarith
  have hgap_le : gap45 (fullP k) (fullD k) ≤ 6 * dx := by
    unfold gap45
    have hdeq : fullD k = 40000 * k := rfl
    linarith
  have he_le : fullE k ≤ 7 * dx := by
    unfold fullE
    linarith
  exact ⟨hgap_le, he_le⟩

private lemma full_hroom (k : ℕ) (hk : 210 ≤ k) :
    Nat.clog 2 (outerN k + 1) +
      (fullP k + 3) * (32 * 2 ^ (loss45 (fullP k) (fullD k)) + 1) ≤ outerN k / 65536 := by
  let dx := outerDx k
  let n := outerN k
  have hdx1 : 1 ≤ dx := Nat.one_le_pow _ 3 (by decide)
  have hpoly : 5 * 10 ^ 19 * k ^ 3 ≤ dx := full_hpoly k hk
  have hdx3_le_n : 4374 * dx ^ 3 ≤ n := full_dx3_le_n k (by omega)
  have h2loss : 2 ^ loss45 (fullP k) (fullD k) ≤ 2 * ((fullP k + 2) * fullD k + 3) :=
    pow_clog_two_le _ (by omega)
  have hP3 : fullP k + 3 ≤ 200001 * k * dx := by
    unfold fullP; nlinarith
  have hloss_term : 32 * 2 ^ loss45 (fullP k) (fullD k) + 1 ≤ 6 * 10 ^ 11 * k ^ 2 * dx := by
    have h1 : (fullP k + 2) * fullD k + 3 ≤ 9 * 10 ^ 9 * k ^ 2 * dx := by
      unfold fullP fullD; nlinarith
    have h2 : 32 * 2 ^ loss45 (fullP k) (fullD k) + 1 ≤
        64 * (9 * 10 ^ 9 * k ^ 2 * dx) + 1 := by linarith
    have hk2dx : 1 ≤ k ^ 2 * dx := by nlinarith
    linarith
  have hprod : (fullP k + 3) * (32 * 2 ^ loss45 (fullP k) (fullD k) + 1) ≤
      2 * 10 ^ 17 * k ^ 3 * dx ^ 2 := by
    calc (fullP k + 3) * (32 * 2 ^ loss45 (fullP k) (fullD k) + 1)
        ≤ (200001 * k * dx) * (6 * 10 ^ 11 * k ^ 2 * dx) := Nat.mul_le_mul hP3 hloss_term
      _ ≤ 2 * 10 ^ 17 * k ^ 3 * dx ^ 2 := by
          have : 0 ≤ k ^ 3 * dx ^ 2 := Nat.zero_le _
          nlinarith
  have hclog_n : Nat.clog 2 (n + 1) ≤ 2 * k + 3 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have h1 : 3 ^ k ≤ 2 ^ (2 * k) := by
      calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
        _ = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have h2 : n + 1 = 2 * 3 ^ k + 1 := rfl
    rw [h2, pow_add]
    have h3 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by decide)
    norm_num
    linarith
  have hclog_le_dx : Nat.clog 2 (n + 1) ≤ dx := by
    have hk1 : k ≤ k ^ 3 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    linarith
  have hdx_le_dx2 : dx ≤ dx ^ 2 := by
    calc dx = dx * 1 := (mul_one dx).symm
      _ ≤ dx * dx := Nat.mul_le_mul_left dx hdx1
      _ = dx ^ 2 := (sq dx).symm
  have hk3_pos : 1 ≤ k ^ 3 := by nlinarith
  have htotal : 65536 * (Nat.clog 2 (n + 1) +
      (fullP k + 3) * (32 * 2 ^ (loss45 (fullP k) (fullD k)) + 1)) ≤ 4374 * dx ^ 3 := by
    have h1 : 65536 * (dx + 2 * 10 ^ 17 * k ^ 3 * dx ^ 2) ≤
        4374 * (5 * 10 ^ 19 * k ^ 3) * dx ^ 2 := by nlinarith
    calc 65536 * (Nat.clog 2 (n + 1) +
          (fullP k + 3) * (32 * 2 ^ (loss45 (fullP k) (fullD k)) + 1))
        ≤ 65536 * (dx + 2 * 10 ^ 17 * k ^ 3 * dx ^ 2) := by linarith
      _ ≤ 4374 * (5 * 10 ^ 19 * k ^ 3) * dx ^ 2 := h1
      _ ≤ 4374 * dx * dx ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4374 hpoly)
      _ = 4374 * dx ^ 3 := by ring
  exact Nat.le_div_iff_mul_le (by decide : 0 < 65536) |>.mpr (by
    rw [mul_comm]; exact htotal.trans hdx3_le_n)

/-- Exported numeric parameter bundle for `k ≥ 210`, reusable by explicit constructions. -/
theorem full_params_ok (k : ℕ) (hk : 210 ≤ k) :
    let n := outerN k
    let Z_bits := guvInputBits (fullNMin k) (n ^ 40) (fullE k)
    wideField k * 2 ^ (outerDx k) ≤ Z_bits ∧
    guvSlackCond (fullNMin k) (n ^ 40) (fullE k) ∧
    guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤ fullP k ∧
    guvEntropyReq (fullNMin k) (n ^ 40) (fullE k) ≤ n ^ 42 ∧
    gap45 (fullP k) (fullD k) ≤ fullP k ∧
    fullE k ≤ n / 65536 ∧
    Nat.clog 2 (n + 1) + (fullP k + 3) * (32 * 2 ^ loss45 (fullP k) (fullD k) + 1) ≤ n / 65536 := by
  intro n Z_bits
  have hk46 : 46 ≤ k := by omega
  let dx := outerDx k
  have hpoly : 5 * 10 ^ 19 * k ^ 3 ≤ dx := full_hpoly k hk
  have hdx3_le_n : 4374 * dx ^ 3 ≤ n := full_dx3_le_n k (by omega)
  obtain ⟨hgap_le, he_le⟩ := full_e_le k hk
  have hZ_ge : wideField k * 2 ^ dx ≤ Z_bits := by
    have h1 : fullNMin k ≤ Z_bits := guvTargetExt_input_ge (fullNMin k) (n ^ 40) (fullE k)
    have hwf : wideField k ≤ n ^ 7 := by
      have := wide_identity k
      change 64 * wideField k = n ^ 7 at this
      omega
    exact (Nat.mul_le_mul_right _ hwf).trans h1
  have he_room : fullE k ≤ n / 65536 := by
    have hdx_big : 1000 ≤ dx := by
      have : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      linarith
    have hdx2 : 1000 * dx ≤ dx ^ 2 := by
      calc 1000 * dx ≤ dx * dx := Nat.mul_le_mul_right dx hdx_big
        _ = dx ^ 2 := (sq dx).symm
    have h1 : 65536 * (7 * dx) ≤ 4374 * dx ^ 3 := by nlinarith
    have h2 : 65536 * fullE k ≤ n := (Nat.mul_le_mul_left _ he_le).trans (h1.trans hdx3_le_n)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).mpr (by rw [mul_comm]; exact h2)
  have he_le_n : fullE k ≤ 2 * 3 ^ k := he_room.trans (Nat.div_le_self _ _)
  obtain ⟨hsl, hseed_bound, hK_bound⟩ := guvCohenScale_bounds k (fullE k) hk46 he_le_n
  have hseed : guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤ fullP k := by
    have hk_dx : 1000 * k + 1000 ≤ dx := by
      have : k ≤ k ^ 3 := by
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      linarith
    have h1 : fullE k + 2 * dx + 136 * k + 150 ≤ 10 * dx := by linarith
    have h2 : 40 * k + 41 ≤ 41 * k := by omega
    have h3 : 216 * (40 * k + 41) * (fullE k + 2 * dx + 136 * k + 150) ≤
        216 * (41 * k) * (10 * dx) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 216 h2) h1
    have h4 : 6 + 36 * (fullE k + 80 * k + 89) ≤ 300 * dx := by linarith
    have h5 : 216 * (41 * k) * (10 * dx) + 300 * dx ≤ 200000 * k * dx := by
      have : 1 ≤ k := by omega
      nlinarith
    unfold fullP
    change guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤
      216 * (40 * k + 41) * (fullE k + 2 * dx + 136 * k + 150) + 6 +
        36 * (fullE k + 80 * k + 89) at hseed_bound
    change guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤ 200000 * k * dx
    linarith
  have hgap : gap45 (fullP k) (fullD k) ≤ fullP k := by
    have : 6 * dx ≤ 200000 * k * dx := by
      have : 1 ≤ k := by omega
      nlinarith
    exact hgap_le.trans this
  exact ⟨hZ_ge, hsl, hseed, hK_bound, hgap, he_room, full_hroom k hk⟩

/-- **Unconditional Explicit Two-Source Rectangle Disperser (`k = i + 8 ≥ 210`)**:
Zero remaining numeric, tower, prime, or RS hypotheses! -/
theorem full_explicit_rectangle {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nontrivial Y]
    (i : ℕ) (hi : 210 ≤ i + 8)
    (hx : Fintype.card X = 2 ^ (wideField (i + 8) * 2 ^ (outerDx (i + 8))))
    (hy : Fintype.card Y = 2 ^ ((outerN (i + 8)) ^ 40)) :
    let k := i + 8
    let n := outerN k
    let Z_bits := guvInputBits (fullNMin k) (n ^ 40) (fullE k)
    wideField k * 2 ^ (outerDx k) ≤ Z_bits ∧
    ∃ color : X → Fin (2 ^ Z_bits) → Bool,
      ∀ A : Finset X, 2 ^ (n ^ 40) ≤ A.card →
      ∀ B : Finset (Fin (2 ^ Z_bits)), 2 ^ (n ^ 42) ≤ B.card → ∀ c : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = c := by
  intro k n Z_bits
  have hk46 : 46 ≤ k := by omega
  let dx := outerDx k
  have hdx1 : 1 ≤ dx := Nat.one_le_pow _ 3 (by decide)
  have hpoly : 5 * 10 ^ 19 * k ^ 3 ≤ dx := full_hpoly k hi
  have hdx3_le_n : 4374 * dx ^ 3 ≤ n := full_dx3_le_n k (by omega)
  obtain ⟨hgap_le, he_le⟩ := full_e_le k hi
  have hZ_ge : wideField k * 2 ^ dx ≤ Z_bits := by
    have h1 : fullNMin k ≤ Z_bits := guvTargetExt_input_ge (fullNMin k) (n ^ 40) (fullE k)
    have hwf : wideField k ≤ n ^ 7 := by
      have := wide_identity k
      change 64 * wideField k = n ^ 7 at this
      omega
    exact (Nat.mul_le_mul_right _ hwf).trans h1
  have he_room : fullE k ≤ n / 65536 := by
    have hdx_big : 1000 ≤ dx := by
      have : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      linarith
    have hdx2 : 1000 * dx ≤ dx ^ 2 := by
      calc 1000 * dx ≤ dx * dx := Nat.mul_le_mul_right dx hdx_big
        _ = dx ^ 2 := (sq dx).symm
    have h1 : 65536 * (7 * dx) ≤ 4374 * dx ^ 3 := by nlinarith
    have h2 : 65536 * fullE k ≤ n := (Nat.mul_le_mul_left _ he_le).trans (h1.trans hdx3_le_n)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 65536)).mpr (by rw [mul_comm]; exact h2)
  have he_le_n : fullE k ≤ 2 * 3 ^ k := he_room.trans (Nat.div_le_self _ _)
  obtain ⟨hsl, hseed_bound, hK_bound⟩ := guvCohenScale_bounds k (fullE k) hk46 he_le_n
  have hseed : guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤ fullP k := by
    have hk_dx : 1000 * k + 1000 ≤ dx := by
      have : k ≤ k ^ 3 := by
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      linarith
    have h1 : fullE k + 2 * dx + 136 * k + 150 ≤ 10 * dx := by linarith
    have h2 : 40 * k + 41 ≤ 41 * k := by omega
    have h3 : 216 * (40 * k + 41) * (fullE k + 2 * dx + 136 * k + 150) ≤
        216 * (41 * k) * (10 * dx) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 216 h2) h1
    have h4 : 6 + 36 * (fullE k + 80 * k + 89) ≤ 300 * dx := by linarith
    have h5 : 216 * (41 * k) * (10 * dx) + 300 * dx ≤ 200000 * k * dx := by
      have : 1 ≤ k := by omega
      nlinarith
    unfold fullP
    change guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤
      216 * (40 * k + 41) * (fullE k + 2 * dx + 136 * k + 150) + 6 +
        36 * (fullE k + 80 * k + 89) at hseed_bound
    change guvSeedBits (fullNMin k) (n ^ 40) (fullE k) ≤ 200000 * k * dx
    linarith
  have hgap : gap45 (fullP k) (fullD k) ≤ fullP k := by
    have : 6 * dx ≤ 200000 * k * dx := by
      have : 1 ≤ k := by omega
      nlinarith
    exact hgap_le.trans this
  have hroom := full_hroom k hi
  refine ⟨hZ_ge, ?_⟩
  exact choice_rectangle45 i hk46 hx n rfl hy (fullNMin k) (fullP k) (fullD k) (fullE k) (n ^ 42)
    hsl hseed hK_bound hgap le_rfl he_room hroom

end UnconditionalRectangle

end Erdos78CZ16

end

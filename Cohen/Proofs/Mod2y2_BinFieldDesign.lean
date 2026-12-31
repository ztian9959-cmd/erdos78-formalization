module

public import Mod2y1_BinFieldIrred

@[expose] public section


/-!
# Module 2y2: Explicit Binary-Field Designs (Trevisan NW Design & Affine-Plane Depth-3 Partition)

Provides 100% explicit, RAM-computable, zero-primality-testing designs over `BinField k`:
1. `natToBitsEquiv D : Fin (2 ^ D) ≃ (Fin D → ZMod 2)` and
   `natToBinFieldEquiv k : Fin (2 ^ (2 * 3 ^ k)) ≃ BinField k`.
2. `trevisanDesignBinField k_des d_des m_out block_len`:
   explicit Reed–Solomon Nisan–Wigderson weak design `S : Fin m_out → (Fin block_len ↪ Fin (block_len * q_des))`
   with pairwise intersection `≤ d_des` whenever `block_len ≤ q_des` and `m_out ≤ q_des ^ (d_des + 1)`!
3. `affinePartClause k_p w_cl R`:
   explicit Depth-3 partition of `Fin (q * q)` (`q = 2 ^ (2 * 3 ^ k_p)`) into `R` slopes of
   `q * (q / w_cl)` pairwise-disjoint clauses of exact width `w_cl`, with the 10-line Pigeonhole
   theorem `affinePart_exists_good_slope`: if `Bad.card ^ 2 < R`, then there exists a slope `r : Fin R`
   in which EVERY clause contains at most **1** bad coordinate (`w_cl - 1 ≤ (C r b ∩ G).card`)
   and at most `Bad.card` clauses are touched!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-- Explicit binary expansion equivalence `Fin (2 ^ D) ≃ (Fin D → ZMod 2)`. -/
def natToBits (D : ℕ) (n : Fin (2 ^ D)) : Fin D → ZMod 2 :=
  fun i => if (n.val / 2 ^ i.val) % 2 = 1 then 1 else 0

/-- Inverse of `natToBits`: binary value of a bit-vector in `Fin D → ZMod 2`. -/
def bitsToNat (D : ℕ) (v : Fin D → ZMod 2) : ℕ :=
  ∑ i : Fin D, (v i).val * 2 ^ i.val

lemma bitsToNat_lt (D : ℕ) (v : Fin D → ZMod 2) : bitsToNat D v < 2 ^ D := by
  unfold bitsToNat
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlt : ∑ i : Fin D, (v i.castSucc).val * 2 ^ i.val < 2 ^ D := ih (fun i => v i.castSucc)
    have hlast : (v (Fin.last D)).val ≤ 1 := by
      have := (v (Fin.last D)).val_lt; omega
    have hmul : (v (Fin.last D)).val * 2 ^ D ≤ 2 ^ D := by
      calc (v (Fin.last D)).val * 2 ^ D ≤ 1 * 2 ^ D := Nat.mul_le_mul_right _ hlast
        _ = 2 ^ D := one_mul _
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

lemma natToBits_injective (D : ℕ) : Function.Injective (natToBits D) := by
  intro a b hab
  apply Fin.ext
  have hbit : ∀ i : ℕ, i < D → a.val.testBit i = b.val.testBit i := by
    intro i hi
    have h := congrFun hab ⟨i, hi⟩
    unfold natToBits at h
    dsimp only at h
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases ha : (a.val / 2 ^ i) % 2 = 1 <;> by_cases hb : (b.val / 2 ^ i) % 2 = 1
    · simp [ha, hb]
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp [ha, hb]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < D
  · exact hbit i hi
  · push Not at hi
    have ha0 : a.val < 2 ^ i := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) hi)
    have hb0 : b.val < 2 ^ i := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hi)
    rw [Nat.testBit_eq_false_of_lt ha0, Nat.testBit_eq_false_of_lt hb0]

/-- Computable bijection `Fin (2 ^ D) ≃ (Fin D → ZMod 2)`. -/
noncomputable def natToBitsEquiv (D : ℕ) : Fin (2 ^ D) ≃ (Fin D → ZMod 2) :=
  Equiv.ofBijective (natToBits D)
    ((Fintype.bijective_iff_injective_and_card (natToBits D)).mpr
      ⟨natToBits_injective D, by simp⟩)

/-- Computable bijection `Fin (2 ^ (2 * 3 ^ k)) ≃ BinField k`. -/
noncomputable def natToBinFieldEquiv (k : ℕ) : Fin (2 ^ (2 * 3 ^ k)) ≃ BinField k :=
  (natToBitsEquiv (2 * 3 ^ k)).trans (bitsToBinFieldEquiv k)

/-- Base-`q` digit decoding is injective on `Fin (q ^ (d + 1))` (for `0 < q`). -/
lemma baseQDigits_injective (q d : ℕ) (hq : 0 < q) :
    Function.Injective (fun n : Fin (q ^ (d + 1)) => fun j : Fin (d + 1) =>
      (⟨(n.val / q ^ j.val) % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  intro a b hab
  apply Fin.ext
  have hdigits : ∀ (k : ℕ) (x y : ℕ), x < q ^ k → y < q ^ k →
      (∀ j : ℕ, j < k → (x / q ^ j) % q = (y / q ^ j) % q) → x = y := by
    intro k
    induction k with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ k ih =>
      intro x y hx hy h
      have h0 := h 0 (Nat.zero_lt_succ k)
      simp only [pow_zero, Nat.div_one] at h0
      have hx' : x / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hx
      have hy' : y / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hy
      have hrec : x / q = y / q := ih (x / q) (y / q) hx' hy' (fun j hj => by
        have h1 := h (j + 1) (Nat.succ_lt_succ hj)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
        exact h1)
      have hdx := Nat.div_add_mod x q
      have hdy := Nat.div_add_mod y q
      rw [hrec, h0] at hdx
      omega
  exact hdigits (d + 1) a.val b.val a.isLt b.isLt (fun j hj => by
    have := congrArg Fin.val (congrFun hab ⟨j, hj⟩)
    exact this)

section TrevisanDesignBinField

/-- **Explicit Reed–Solomon Trevisan NW Design over `BinField k_des`**:
Maps `i : Fin m_out` to the graph of polynomial `P_i` of degree `≤ d_des` over `F = BinField k_des`
restricted to `r : Fin block_len`, flattened into `Fin (block_len * 2 ^ (2 * 3 ^ k_des))`! -/
noncomputable def trevisanDesignBinField (k_des d_des m_out block_len : ℕ)
    (hblock : block_len ≤ 2 ^ (2 * 3 ^ k_des))
    (hm : m_out ≤ (2 ^ (2 * 3 ^ k_des)) ^ (d_des + 1)) :
    Fin m_out → (Fin block_len ↪ Fin (block_len * 2 ^ (2 * 3 ^ k_des))) := by
  let q := 2 ^ (2 * 3 ^ k_des)
  have hq : 0 < q := by positivity
  let eF := natToBinFieldEquiv k_des
  refine fun i =>
    { toFun := fun r =>
        let coeff : Fin (d_des + 1) → BinField k_des :=
          fun j => eF ⟨(i.val / q ^ j.val) % q, Nat.mod_lt _ hq⟩
        let xr : BinField k_des := eF ⟨r.val, lt_of_lt_of_le r.isLt hblock⟩
        let yr : Fin q := eF.symm (fieldPolyEval coeff xr)
        ⟨r.val * q + yr.val, by
          have h1 : r.val * q + yr.val < r.val * q + q := Nat.add_lt_add_left yr.isLt _
          have h2 : r.val * q + q = (r.val + 1) * q := by ring
          have h3 : (r.val + 1) * q ≤ block_len * q := Nat.mul_le_mul_right q r.isLt
          exact lt_of_lt_of_le (by omega) h3⟩
      inj' := fun r₁ r₂ heq => by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hdiv : (r₁.val * q + (eF.symm _).val) / q = (r₂.val * q + (eF.symm _).val) / q :=
          congrArg (· / q) hval
        rw [mul_comm r₁.val q, mul_comm r₂.val q,
            Nat.mul_add_div hq, Nat.mul_add_div hq,
            Nat.div_eq_of_lt (eF.symm _).isLt, Nat.div_eq_of_lt (eF.symm _).isLt,
            add_zero, add_zero] at hdiv
        exact Fin.ext hdiv }

/-- Pairwise intersection of distinct sets in `trevisanDesignBinField` is `≤ d_des`! -/
theorem trevisanDesignBinField_inter_le (k_des d_des m_out block_len : ℕ)
    (hblock : block_len ≤ 2 ^ (2 * 3 ^ k_des))
    (hm : m_out ≤ (2 ^ (2 * 3 ^ k_des)) ^ (d_des + 1))
    (i j : Fin m_out) (hne : i ≠ j) :
    (Finset.univ.image (trevisanDesignBinField k_des d_des m_out block_len hblock hm i) ∩
      Finset.univ.image (trevisanDesignBinField k_des d_des m_out block_len hblock hm j)).card ≤ d_des := by
  classical
  let q := 2 ^ (2 * 3 ^ k_des)
  have hq : 0 < q := by positivity
  let eF := natToBinFieldEquiv k_des
  let ci : Fin (d_des + 1) → BinField k_des :=
    fun t => eF ⟨(i.val / q ^ t.val) % q, Nat.mod_lt _ hq⟩
  let cj : Fin (d_des + 1) → BinField k_des :=
    fun t => eF ⟨(j.val / q ^ t.val) % q, Nat.mod_lt _ hq⟩
  have hcij : ci ≠ cj := by
    intro heq
    have hdig : (fun t : Fin (d_des + 1) => (⟨(i.val / q ^ t.val) % q, Nat.mod_lt _ hq⟩ : Fin q)) =
        (fun t : Fin (d_des + 1) => (⟨(j.val / q ^ t.val) % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
      funext t; exact eF.injective (congrFun heq t)
    have hfin := @baseQDigits_injective q d_des hq
      (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin (q ^ (d_des + 1)))
      (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (q ^ (d_des + 1))) hdig
    have hv := congrArg Fin.val hfin
    exact hne (Fin.ext hv)
  let S := trevisanDesignBinField k_des d_des m_out block_len hblock hm
  -- Map each intersection point `z` to `x = eF ⟨z.val / q, _⟩` where `fieldPolyEval ci x = fieldPolyEval cj x`!
  let BadR := Finset.univ.filter (fun x : BinField k_des => fieldPolyEval ci x = fieldPolyEval cj x)
  have row_div (x : ℕ) (y : Fin q) : (x * q + y.val) / q = x := by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt y.isLt, add_zero]
  have row_mod (x : ℕ) (y : Fin q) : (x * q + y.val) % q = y.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  have hBadR_le : BadR.card ≤ d_des := fieldPolyEval_collision_card_le ci cj hcij
  have hcard_le : (Finset.univ.image (S i) ∩ Finset.univ.image (S j)).card ≤ BadR.card := by
    refine Finset.card_le_card_of_injOn
      (fun z => if hz : z.val / q < q then eF ⟨z.val / q, hz⟩ else 0) ?_ ?_
    · intro z hz
      obtain ⟨hzi, hzj⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hzi
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hzj
      have hdiv1 : z.val / q = r₁.val := by
        rw [← hr₁]; dsimp only [S, trevisanDesignBinField]
        exact row_div r₁.val _
      have hdiv2 : z.val / q = r₂.val := by
        rw [← hr₂]; dsimp only [S, trevisanDesignBinField]
        exact row_div r₂.val _
      have hr_eq : r₁ = r₂ := Fin.ext (hdiv1.symm.trans hdiv2)
      have hmod1 : z.val % q = (eF.symm (fieldPolyEval ci (eF ⟨r₁.val, lt_of_lt_of_le r₁.isLt hblock⟩))).val := by
        rw [← hr₁]; dsimp only [S, trevisanDesignBinField]
        exact row_mod r₁.val _
      have hmod2 : z.val % q = (eF.symm (fieldPolyEval cj (eF ⟨r₂.val, lt_of_lt_of_le r₂.isLt hblock⟩))).val := by
        rw [← hr₂]; dsimp only [S, trevisanDesignBinField]
        exact row_mod r₂.val _
      have hltq : z.val / q < q := by rw [hdiv1]; exact lt_of_lt_of_le r₁.isLt hblock
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [BadR]; rw [dif_pos hltq]
      have hval_eq : eF.symm (fieldPolyEval ci (eF ⟨r₁.val, lt_of_lt_of_le r₁.isLt hblock⟩)) =
          eF.symm (fieldPolyEval cj (eF ⟨r₁.val, lt_of_lt_of_le r₁.isLt hblock⟩)) := by
        apply Fin.ext; rw [← hr_eq] at hmod2; exact hmod1.symm.trans hmod2
      have hev := eF.symm.injective hval_eq
      have hfin_eq : (⟨z.val / q, hltq⟩ : Fin q) = ⟨r₁.val, lt_of_lt_of_le r₁.isLt hblock⟩ := Fin.ext hdiv1
      rw [hfin_eq]; exact hev
    · intro z₁ hz₁ z₂ hz₂ hfeq
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz₁)).1
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz₂)).1
      have hdiv1 : z₁.val / q = r₁.val := by
        rw [← hr₁]; dsimp only [S, trevisanDesignBinField]
        exact row_div r₁.val _
      have hdiv2 : z₂.val / q = r₂.val := by
        rw [← hr₂]; dsimp only [S, trevisanDesignBinField]
        exact row_div r₂.val _
      have hlt1 : z₁.val / q < q := by rw [hdiv1]; exact lt_of_lt_of_le r₁.isLt hblock
      have hlt2 : z₂.val / q < q := by rw [hdiv2]; exact lt_of_lt_of_le r₂.isLt hblock
      dsimp only at hfeq;       rw [dif_pos hlt1, dif_pos hlt2] at hfeq
      have hfin := eF.injective hfeq
      have hr_eq : r₁ = r₂ := Fin.ext (by
        exact hdiv1.symm.trans ((congrArg Fin.val hfin).trans hdiv2))
      rw [← hr₁, ← hr₂, hr_eq]
  exact hcard_le.trans hBadR_le

end TrevisanDesignBinField

section AffinePlaneDepth3Partition

/-- **Explicit Affine-Plane Depth-3 Partition over `BinField k_p × BinField k_p`**:
Universe `M = q * q` (`q = 2 ^ (2 * 3 ^ k_p)`).
For each slope `r : Fin R` (`R ≤ q`), partitions `Fin (q * q)` into `B_cl = q * (q / w_cl)`
pairwise-disjoint clauses of exact width `w_cl`, each being a `w_cl`-segment of the line
`y = eF r * x + eF u`! -/
noncomputable def affinePartClause (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p)) :
    Fin R → Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl)) →
      Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))) := by
  let q := 2 ^ (2 * 3 ^ k_p)
  let bpl := q / w_cl
  let eF := natToBinFieldEquiv k_p
  refine fun r b =>
    if hbpl : 0 < bpl then
      let u : Fin q := ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩
      let v : Fin bpl := ⟨b.val % bpl, Nat.mod_lt _ hbpl⟩
      Finset.univ.image (fun j : Fin w_cl =>
        have hxj : v.val * w_cl + j.val < q := by
          have h1 : v.val * w_cl + j.val < (v.val + 1) * w_cl := by
            have := j.isLt; nlinarith
          have h2 : (v.val + 1) * w_cl ≤ bpl * w_cl := Nat.mul_le_mul_right w_cl v.isLt
          have h3 : bpl * w_cl ≤ q := Nat.div_mul_le_self q w_cl
          omega
        let x : Fin q := ⟨v.val * w_cl + j.val, hxj⟩
        let y : Fin q := eF.symm (eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF x + eF u)
        ⟨x.val * q + y.val, by
          have h1 : x.val * q + y.val < (x.val + 1) * q := by
            have := y.isLt; nlinarith
          have h2 : (x.val + 1) * q ≤ q * q := Nat.mul_le_mul_right q x.isLt
          exact lt_of_lt_of_le h1 h2⟩)
    else ∅

/-- Every clause of `affinePartClause` has exact width `w_cl` (when `w_cl ≤ q` and `0 < w_cl`). -/
lemma affinePartClause_card (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (r : Fin R) (b : Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl))) :
    (affinePartClause k_p w_cl R hR r b).card = w_cl := by
  let q := 2 ^ (2 * 3 ^ k_p)
  have hq : 0 < q := by positivity
  have hbpl : 0 < q / w_cl := Nat.div_pos hw_le hw_pos
  unfold affinePartClause
  rw [dif_pos hbpl, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hdiv : ((b.val % (q / w_cl) * w_cl + j₁.val) * q + _) / q =
        ((b.val % (q / w_cl) * w_cl + j₂.val) * q + _) / q := congrArg (· / q) hval
    rw [mul_comm (b.val % (q / w_cl) * w_cl + j₁.val) q, mul_comm (b.val % (q / w_cl) * w_cl + j₂.val) q,
        Nat.mul_add_div hq, Nat.mul_add_div hq,
        Nat.div_eq_of_lt (Fin.isLt _), Nat.div_eq_of_lt (Fin.isLt _),
        add_zero, add_zero] at hdiv
    exact Fin.ext (by omega)

/-- Clauses in the same slope `r` of `affinePartClause` are pairwise disjoint! -/
lemma affinePartClause_disjoint (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (r : Fin R) {b₁ b₂ : Fin (2 ^ (2 * 3 ^ k_p) * (2 ^ (2 * 3 ^ k_p) / w_cl))} (hne : b₁ ≠ b₂) :
    Disjoint (affinePartClause k_p w_cl R hR r b₁) (affinePartClause k_p w_cl R hR r b₂) := by
  let q := 2 ^ (2 * 3 ^ k_p)
  have hq : 0 < q := by positivity
  let bpl := q / w_cl
  have hbpl : 0 < bpl := Nat.div_pos hw_le hw_pos
  let eF := natToBinFieldEquiv k_p
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  unfold affinePartClause at hz1 hz2
  rw [dif_pos hbpl] at hz1 hz2
  obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hz1
  obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hz2
  have hval := congrArg Fin.val (hj₁.trans hj₂.symm)
  dsimp only at hval
  have hdiv : ((b₁.val % bpl * w_cl + j₁.val) * q + _) / q =
      ((b₂.val % bpl * w_cl + j₂.val) * q + _) / q := congrArg (· / q) hval
  rw [mul_comm (b₁.val % bpl * w_cl + j₁.val) q, mul_comm (b₂.val % bpl * w_cl + j₂.val) q,
      Nat.mul_add_div hq, Nat.mul_add_div hq,
      Nat.div_eq_of_lt (Fin.isLt _), Nat.div_eq_of_lt (Fin.isLt _),
      add_zero, add_zero] at hdiv
  have hv_eq : b₁.val % bpl = b₂.val % bpl := by
    have h1 := congrArg (· / w_cl) hdiv
    rw [mul_comm (b₁.val % bpl) w_cl, mul_comm (b₂.val % bpl) w_cl,
        Nat.mul_add_div hw_pos, Nat.mul_add_div hw_pos,
        Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at h1
    exact h1
  have hmod : ((b₁.val % bpl * w_cl + j₁.val) * q + _) % q =
      ((b₂.val % bpl * w_cl + j₂.val) * q + _) % q := congrArg (· % q) hval
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at hmod
  have hx1_lt : b₁.val % bpl * w_cl + j₁.val < q := by
    have h1 := Nat.mul_le_mul_right w_cl (Nat.mod_lt b₁.val hbpl)
    have h2 := Nat.div_mul_le_self q w_cl
    have h3 := j₁.isLt
    rw [Nat.succ_mul] at h1; exact lt_of_lt_of_le (Nat.add_lt_add_left h3 _) (h1.trans h2)
  have hx2_lt : b₂.val % bpl * w_cl + j₂.val < q := by
    have h1 := Nat.mul_le_mul_right w_cl (Nat.mod_lt b₂.val hbpl)
    have h2 := Nat.div_mul_le_self q w_cl
    have h3 := j₂.isLt
    rw [Nat.succ_mul] at h1; exact lt_of_lt_of_le (Nat.add_lt_add_left h3 _) (h1.trans h2)
  have hy_eq : eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨b₁.val % bpl * w_cl + j₁.val, hx1_lt⟩ +
        eF ⟨b₁.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b₁.isLt)⟩ =
      eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨b₂.val % bpl * w_cl + j₂.val, hx2_lt⟩ +
        eF ⟨b₂.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b₂.isLt)⟩ :=
    eF.symm.injective (Fin.ext hmod)
  have hx_eq : (⟨b₁.val % bpl * w_cl + j₁.val, hx1_lt⟩ : Fin q) =
      ⟨b₂.val % bpl * w_cl + j₂.val, hx2_lt⟩ := Fin.ext hdiv
  rw [hx_eq] at hy_eq
  have hu_eq : b₁.val / bpl = b₂.val / bpl :=
    congrArg Fin.val (eF.injective (add_left_cancel hy_eq))
  have hb_eq : b₁ = b₂ := Fin.ext (by
    have h1 := Nat.div_add_mod b₁.val bpl
    have h2 := Nat.div_add_mod b₂.val bpl
    rw [hu_eq, hv_eq] at h1; exact h1.symm.trans h2)
  exact hne hb_eq

/-- **10-Line Pigeonhole Good-Slope Theorem**:
If `Bad.card ^ 2 < R` (where `Bad = univ \ G`), then there exists a slope `r* : Fin R`
such that EVERY clause `C r* b` contains at most **1** bad coordinate (`w_cl - 1 ≤ (C r* b ∩ G).card`),
and at most `Bad.card` clauses are touched! -/
theorem affinePart_exists_good_slope (k_p w_cl R : ℕ) (hR : R ≤ 2 ^ (2 * 3 ^ k_p))
    (hw_pos : 0 < w_cl) (hw_le : w_cl ≤ 2 ^ (2 * 3 ^ k_p))
    (G : Finset (Fin (2 ^ (2 * 3 ^ k_p) * 2 ^ (2 * 3 ^ k_p))))
    (hBad_lt : (Finset.univ \ G).card ^ 2 < R) :
    let C := affinePartClause k_p w_cl R hR
    ∃ r : Fin R,
      (Finset.univ.filter (fun b => ¬ (C r b ⊆ G))).card ≤ (Finset.univ \ G).card ∧
      ∀ b, w_cl - 1 ≤ (C r b ∩ G).card := by
  classical
  intro C
  let q := 2 ^ (2 * 3 ^ k_p)
  have hq : 0 < q := by positivity
  let bpl := q / w_cl
  have hbpl : 0 < bpl := Nat.div_pos hw_le hw_pos
  let eF := natToBinFieldEquiv k_p
  let Bad := Finset.univ \ G
  -- Define `BadSlopes := {r : Fin R | ∃ b, 2 ≤ (C r b ∩ Bad).card}`
  let BadSlopes := Finset.univ.filter (fun r : Fin R => ∃ b, 2 ≤ (C r b ∩ Bad).card)
  -- Each `r ∈ BadSlopes` is determined by a pair `(z₁, z₂) ∈ Bad ×ˢ Bad` via slope `(y₂ - y₁) / (x₂ - x₁)`!
  have hBadSlopes_le : BadSlopes.card ≤ Bad.card ^ 2 := by
    let slopeOf : Fin (q * q) × Fin (q * q) → Fin R := fun p =>
      let x1 := eF ⟨p.1.val / q, Nat.div_lt_of_lt_mul p.1.isLt⟩
      let y1 := eF ⟨p.1.val % q, Nat.mod_lt _ hq⟩
      let x2 := eF ⟨p.2.val / q, Nat.div_lt_of_lt_mul p.2.isLt⟩
      let y2 := eF ⟨p.2.val % q, Nat.mod_lt _ hq⟩
      let s := eF.symm ((y2 - y1) * (x2 - x1)⁻¹)
      if hs : s.val < R then ⟨s.val, hs⟩ else ⟨0, by omega⟩
    have hsub : BadSlopes ⊆ (Bad ×ˢ Bad).image slopeOf := by
      intro r hr
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (C r b ∩ Bad).card)
      obtain ⟨hz₁C, hz₁B⟩ := Finset.mem_inter.mp hz₁
      obtain ⟨hz₂C, hz₂B⟩ := Finset.mem_inter.mp hz₂
      rw [Finset.mem_image]
      refine ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁B, hz₂B⟩, ?_⟩
      -- Extract `y₁ = a * x₁ + u` and `y₂ = a * x₂ + u` from `hz₁C, hz₂C`!
      unfold C affinePartClause at hz₁C hz₂C
      rw [dif_pos hbpl] at hz₁C hz₂C
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hz₁C
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hz₂C
      have hdiv1 : z₁.val / q = b.val % bpl * w_cl + j₁.val := by
        rw [← hj₁]; dsimp only
        rw [mul_comm (b.val % bpl * w_cl + j₁.val) q, Nat.mul_add_div hq, Nat.div_eq_of_lt (Fin.isLt _), add_zero]
      have hdiv2 : z₂.val / q = b.val % bpl * w_cl + j₂.val := by
        rw [← hj₂]; dsimp only
        rw [mul_comm (b.val % bpl * w_cl + j₂.val) q, Nat.mul_add_div hq, Nat.div_eq_of_lt (Fin.isLt _), add_zero]
      have hmod1 : z₁.val % q = (eF.symm (eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ *
          eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩ +
          eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩)).val := by
        have hfx : (⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩ : Fin q) =
            ⟨b.val % bpl * w_cl + j₁.val, by
              have h1 := Nat.mul_le_mul_right w_cl (Nat.mod_lt b.val hbpl)
              have h2 := Nat.div_mul_le_self q w_cl; have h3 := j₁.isLt; rw [Nat.succ_mul] at h1; exact lt_of_lt_of_le (Nat.add_lt_add_left h3 _) (h1.trans h2)⟩ := Fin.ext hdiv1
        rw [hfx, ← hj₁]; dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
      have hmod2 : z₂.val % q = (eF.symm (eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ *
          eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ +
          eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩)).val := by
        have hfx : (⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ : Fin q) =
            ⟨b.val % bpl * w_cl + j₂.val, by
              have h1 := Nat.mul_le_mul_right w_cl (Nat.mod_lt b.val hbpl)
              have h2 := Nat.div_mul_le_self q w_cl; have h3 := j₂.isLt; rw [Nat.succ_mul] at h1; exact lt_of_lt_of_le (Nat.add_lt_add_left h3 _) (h1.trans h2)⟩ := Fin.ext hdiv2
        rw [hfx, ← hj₂]; dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
      have hx12_ne : eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ -
          eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩ ≠ 0 := by
        intro h0
        have hxeq := eF.injective (sub_eq_zero.mp h0)
        have hdeq : z₂.val / q = z₁.val / q := congrArg Fin.val hxeq
        have hj_eq : j₂ = j₁ := Fin.ext (by omega)
        exact hne (by rw [← hj₁, ← hj₂, hj_eq])
      have hy1 : eF ⟨z₁.val % q, Nat.mod_lt _ hq⟩ =
          eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩ +
            eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩ := by
        exact (congrArg eF (Fin.ext hmod1)).trans (eF.apply_symm_apply _)
      have hy2 : eF ⟨z₂.val % q, Nat.mod_lt _ hq⟩ =
          eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ +
            eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩ := by
        exact (congrArg eF (Fin.ext hmod2)).trans (eF.apply_symm_apply _)
      have hslope : (eF ⟨z₂.val % q, Nat.mod_lt _ hq⟩ - eF ⟨z₁.val % q, Nat.mod_lt _ hq⟩) *
          (eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ - eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩)⁻¹ =
          eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ := by
        rw [hy2, hy1]
        have hsub : (eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ +
              eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩) -
            (eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ * eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩ +
              eF ⟨b.val / bpl, Nat.div_lt_of_lt_mul (mul_comm q bpl ▸ b.isLt)⟩) =
            eF ⟨r.val, lt_of_lt_of_le r.isLt hR⟩ *
              (eF ⟨z₂.val / q, Nat.div_lt_of_lt_mul z₂.isLt⟩ - eF ⟨z₁.val / q, Nat.div_lt_of_lt_mul z₁.isLt⟩) := by
          ring
        rw [hsub, mul_assoc, mul_inv_cancel₀ hx12_ne, mul_one]
      dsimp only [slopeOf]
      rw [hslope, eF.symm_apply_apply]
      simp [r.isLt]
    calc BadSlopes.card ≤ ((Bad ×ˢ Bad).image slopeOf).card := Finset.card_le_card hsub
      _ ≤ (Bad ×ˢ Bad).card := Finset.card_image_le
      _ = Bad.card ^ 2 := by rw [Finset.card_product, sq]
  -- By Pigeonhole (`BadSlopes.card < R`), there exists `r ∉ BadSlopes`!
  have hne_univ : BadSlopes ≠ Finset.univ := by
    intro heq
    have hcard := congrArg Finset.card heq
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact (Nat.ne_of_lt (lt_of_le_of_lt hBadSlopes_le hBad_lt)) hcard
  obtain ⟨r, hr_not⟩ : ∃ r : Fin R, r ∉ BadSlopes := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hgood_r : ∀ b, (C r b ∩ Bad).card ≤ 1 := by
    intro b
    by_contra hgt; push Not at hgt
    exact hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r, b, hgt⟩)
  refine ⟨r, ?_, ?_⟩
  · -- Touched clauses are pairwise disjoint and each contains an element of `Bad`!
    let Touched := Finset.univ.filter (fun b => ¬ (C r b ⊆ G))
    have hpick : ∀ b ∈ Touched, ∃ z ∈ Bad, z ∈ C r b := by
      intro b hb
      have hnsub := (Finset.mem_filter.mp hb).2
      rw [Finset.not_subset] at hnsub
      obtain ⟨z, hzC, hzG⟩ := hnsub
      exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzG⟩, hzC⟩
    choose pick hpickB hpickC using hpick
    refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ Touched then pick b hb else ⟨0, by positivity⟩) ?_ ?_
    · intro b hb; rw [Finset.mem_coe] at hb ⊢; dsimp only; rw [dif_pos hb]; exact hpickB b hb
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_coe] at hb₁ hb₂
      dsimp only at heq;       rw [dif_pos hb₁, dif_pos hb₂] at heq
      by_contra hne
      have hdisj := affinePartClause_disjoint k_p w_cl R hR hw_pos hw_le r hne
      have hmem1 := hpickC b₁ hb₁
      have hmem2 := hpickC b₂ hb₂
      rw [heq] at hmem1
      exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  · intro b
    have hcard_b := affinePartClause_card k_p w_cl R hR hw_pos hw_le r b
    have hpart : (C r b ∩ G).card + (C r b ∩ Bad).card = (C r b).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext z; simp only [Bad, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hle1 := hgood_r b
    change (C r b).card = w_cl at hcard_b; omega

end AffinePlaneDepth3Partition

end Erdos78CZ16

end

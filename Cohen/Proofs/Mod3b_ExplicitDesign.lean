module

public import Mod2c_CZ16_Master

@[expose] public section


/-!
# Module 3b: Explicit Reed–Solomon / Polynomial Low-Collision Clause Family over `ZMod p`

Provides an explicit, RAM-friendly clause family `rsClause p d w` over coordinates `Fin w × ZMod p`
(indexed by coefficient vectors `c : Fin (d + 1) → ZMod p`) with zero `sorry`:
1. `rsClause_card`: every clause has exact width `w`.
2. `rsClause_inter_card_le`: any two distinct clauses intersect in at most `d` coordinates
   (via `Polynomial.card_roots'` over the field `ZMod p` when `w ≤ p`).
3. `rsClause_degree`: every coordinate `(j, y)` lies in exactly `p ^ d` clauses.
4. `rsClause_biUnion_card_lower`: for any `T` of size `s`,
   `s * w ≤ (T.biUnion (rsClause p d w)).card + (s.choose 2) * d`.
5. `rsClause_bad_first_moment`: for any bad set `Bad`,
   `∑ c, (rsClause p d w c ∩ Bad).card = p ^ d * Bad.card`
   (giving immediate Markov control on heavily-hit clauses).
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section PolynomialDesign

/-- Polynomial over `ZMod p` associated with coefficient vector `c : Fin (d + 1) → ZMod p`. -/
noncomputable def coeffPoly (p d : ℕ) (c : Fin (d + 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ k : Fin (d + 1), Polynomial.monomial k.val (c k)

/-- Explicit evaluation of `coeffPoly p d c` at `x : ZMod p` (RAM-friendly sum). -/
def evalCoeff (p d : ℕ) (c : Fin (d + 1) → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ k : Fin (d + 1), c k * x ^ k.val

lemma coeffPoly_eval (p d : ℕ) (c : Fin (d + 1) → ZMod p) (x : ZMod p) :
    (coeffPoly p d c).eval x = evalCoeff p d c x := by
  unfold coeffPoly evalCoeff
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.eval_monomial]

lemma coeffPoly_coeff (p d : ℕ) (c : Fin (d + 1) → ZMod p) (k : Fin (d + 1)) :
    (coeffPoly p d c).coeff k.val = c k := by
  unfold coeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm
    have hne : m.val ≠ k.val := fun h => hm (Fin.ext h)
    simp [Polynomial.coeff_monomial, hne]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

lemma coeffPoly_natDegree_le (p d : ℕ) (c : Fin (d + 1) → ZMod p) :
    (coeffPoly p d c).natDegree ≤ d := by
  unfold coeffPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k _ => ?_⟩
  exact (Polynomial.natDegree_monomial_le (c k)).trans (Nat.le_of_lt_succ k.isLt)

lemma coeffPoly_injective (p d : ℕ) : Function.Injective (coeffPoly p d) := by
  intro c₁ c₂ h
  funext k
  have hk := congrArg (fun P : Polynomial (ZMod p) => P.coeff k.val) h
  rwa [coeffPoly_coeff, coeffPoly_coeff] at hk

/-- Explicit Reed–Solomon clause on `Fin w × ZMod p`: graph of `c` on `0, 1, ..., w - 1`. -/
def rsClause (p d w : ℕ) (c : Fin (d + 1) → ZMod p) : Finset (Fin w × ZMod p) :=
  Finset.univ.image (fun j : Fin w => (j, evalCoeff p d c (j.val : ZMod p)))

/-- 1. Every clause has exact width `w`. -/
lemma rsClause_card (p d w : ℕ) (c : Fin (d + 1) → ZMod p) :
    (rsClause p d w c).card = w := by
  unfold rsClause
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- 2. Low-collision property: for prime `p` and `w ≤ p`, any two distinct clauses intersect in
at most `d` coordinates. -/
theorem rsClause_inter_card_le (p d w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    {c₁ c₂ : Fin (d + 1) → ZMod p} (hne : c₁ ≠ c₂) :
    (rsClause p d w c₁ ∩ rsClause p d w c₂).card ≤ d := by
  let P : Polynomial (ZMod p) := coeffPoly p d c₁ - coeffPoly p d c₂
  have hP_ne : P ≠ 0 := by
    intro h0
    exact hne (coeffPoly_injective p d (sub_eq_zero.mp h0))
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (coeffPoly_natDegree_le p d c₁) (coeffPoly_natDegree_le p d c₂))
  -- Map each intersection point `(j, y)` to the root `(j.val : ZMod p)` in `P.roots.toFinset`
  let f : Fin w × ZMod p → ZMod p := fun x => (x.1.val : ZMod p)
  have hmaps : ∀ x ∈ rsClause p d w c₁ ∩ rsClause p d w c₂, f x ∈ P.roots.toFinset := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hx1
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hx2
    have hj_eq : j₁ = x.1 := (Prod.mk.inj hj₁).1
    have hj2_eq : j₂ = x.1 := (Prod.mk.inj hj₂).1
    have hy1 : evalCoeff p d c₁ (x.1.val : ZMod p) = x.2 := by rw [← hj_eq]; exact (Prod.mk.inj hj₁).2
    have hy2 : evalCoeff p d c₂ (x.1.val : ZMod p) = x.2 := by rw [← hj2_eq]; exact (Prod.mk.inj hj₂).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, coeffPoly_eval, coeffPoly_eval]
    exact sub_eq_zero.mpr (hy1.trans hy2.symm)
  have hinj : Set.InjOn f ↑(rsClause p d w c₁ ∩ rsClause p d w c₂) := by
    intro x₁ hx₁ x₂ hx₂ hfx
    have h1 := (Finset.mem_inter.mp (Finset.mem_coe.mp hx₁)).1
    have h2 := (Finset.mem_inter.mp (Finset.mem_coe.mp hx₂)).1
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h2
    have hval1 : x₁.1.val < p := lt_of_lt_of_le x₁.1.isLt hw
    have hval2 : x₂.1.val < p := lt_of_lt_of_le x₂.1.isLt hw
    have hnat : x₁.1.val = x₂.1.val := by
      have hmod := congrArg ZMod.val hfx
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hval1, Nat.mod_eq_of_lt hval2] at hmod
      exact hmod
    have hfst : x₁.1 = x₂.1 := Fin.ext hnat
    have hsnd : x₁.2 = x₂.2 := by
      have heq1 : x₁.2 = evalCoeff p d c₁ (x₁.1.val : ZMod p) := by
        rw [← (Prod.mk.inj hj₁).1]; exact (Prod.mk.inj hj₁).2.symm
      have heq2 : x₂.2 = evalCoeff p d c₁ (x₂.1.val : ZMod p) := by
        rw [← (Prod.mk.inj hj₂).1]; exact (Prod.mk.inj hj₂).2.symm
      rw [heq1, heq2, hfst]
    exact Prod.ext hfst hsnd
  calc
    (rsClause p d w c₁ ∩ rsClause p d w c₂).card
      ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hP_deg

/-- 3. Regularity: every coordinate `(j₀, y₀)` belongs to exactly `p ^ d` clauses. -/
theorem rsClause_degree (p d w : ℕ) [NeZero p] (x : Fin w × ZMod p) :
    (Finset.univ.filter (fun c : Fin (d + 1) → ZMod p => x ∈ rsClause p d w c)).card = p ^ d := by
  -- Bijection with high-degree coefficients `g : Fin d → ZMod p`
  have hbij : (Finset.univ.filter (fun c : Fin (d + 1) → ZMod p => x ∈ rsClause p d w c)).card =
      (Finset.univ : Finset (Fin d → ZMod p)).card := by
    refine Finset.card_bij (fun c _ => fun k : Fin d => c k.succ) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ htail
      have hx1 : evalCoeff p d c₁ (x.1.val : ZMod p) = x.2 := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₁).2
        rw [← (Prod.mk.inj hj).1]; exact (Prod.mk.inj hj).2
      have hx2 : evalCoeff p d c₂ (x.1.val : ZMod p) = x.2 := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₂).2
        rw [← (Prod.mk.inj hj).1]; exact (Prod.mk.inj hj).2
      have hsucc : ∀ k : Fin d, c₁ k.succ = c₂ k.succ := fun k => congrFun htail k
      have h0 : c₁ 0 = c₂ 0 := by
        unfold evalCoeff at hx1 hx2
        rw [Fin.sum_univ_succ] at hx1 hx2
        have hsum_eq : ∑ k : Fin d, c₁ k.succ * (x.1.val : ZMod p) ^ k.succ.val =
            ∑ k : Fin d, c₂ k.succ * (x.1.val : ZMod p) ^ k.succ.val :=
          Finset.sum_congr rfl (fun k _ => by rw [hsucc k])
        simp only [Fin.val_zero, pow_zero, mul_one] at hx1 hx2
        rw [hsum_eq] at hx1
        exact add_right_cancel (hx1.trans hx2.symm)
      funext k
      refine Fin.cases h0 hsucc k
    · intro g _
      let c0 : ZMod p := x.2 - ∑ k : Fin d, g k * (x.1.val : ZMod p) ^ k.succ.val
      let c : Fin (d + 1) → ZMod p := Fin.cons c0 g
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rsClause, Finset.mem_image]
        refine ⟨x.1, ?_⟩
        refine Prod.ext rfl ?_
        unfold evalCoeff c
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, c0]
        ring
      · funext k; simp [c]
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- 4. Union-size lower bound for any `s` distinct clauses (directly controls Bonferroni tails):
`T.card * w ≤ (T.biUnion (rsClause p d w)).card + (T.card.choose 2) * d`. -/
theorem rsClause_biUnion_card_lower (p d w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    (T : Finset (Fin (d + 1) → ZMod p)) :
    T.card * w ≤ (T.biUnion (rsClause p d w)).card + (T.card.choose 2) * d := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert c S hcS ih =>
    rw [Finset.card_insert_of_notMem hcS, Finset.biUnion_insert]
    have huc : (rsClause p d w c ∪ S.biUnion (rsClause p d w)).card +
        (rsClause p d w c ∩ S.biUnion (rsClause p d w)).card =
        (rsClause p d w c).card + (S.biUnion (rsClause p d w)).card :=
      Finset.card_union_add_card_inter _ _
    have hinter : (rsClause p d w c ∩ S.biUnion (rsClause p d w)).card ≤ S.card * d := by
      have hsub : rsClause p d w c ∩ S.biUnion (rsClause p d w) ⊆
          S.biUnion (fun c' => rsClause p d w c ∩ rsClause p d w c') := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨c', hc'S, hxc'⟩ := Finset.mem_biUnion.mp hx2
        exact Finset.mem_biUnion.mpr ⟨c', hc'S, Finset.mem_inter.mpr ⟨hx1, hxc'⟩⟩
      calc
        (rsClause p d w c ∩ S.biUnion (rsClause p d w)).card
          ≤ (S.biUnion (fun c' => rsClause p d w c ∩ rsClause p d w c')).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c' ∈ S, (rsClause p d w c ∩ rsClause p d w c').card := Finset.card_biUnion_le
        _ ≤ ∑ _c' ∈ S, d := Finset.sum_le_sum (fun c' hc'S =>
            rsClause_inter_card_le p d w hw (fun heq => hcS (heq ▸ hc'S)))
        _ = S.card * d := by simp
    have hch : (S.card + 1).choose 2 = S.card.choose 2 + S.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [rsClause_card] at huc
    rw [hch, add_mul, add_mul, one_mul]
    omega

/-- 5. Exact first moment of bad-set intersections (double counting via `rsClause_degree`):
`∑ c, (rsClause p d w c ∩ Bad).card = p ^ d * Bad.card`. -/
theorem rsClause_bad_first_moment (p d w : ℕ) [NeZero p]
    (Bad : Finset (Fin w × ZMod p)) :
    ∑ c : Fin (d + 1) → ZMod p, (rsClause p d w c ∩ Bad).card = p ^ d * Bad.card := by
  have hlhs : ∀ c : Fin (d + 1) → ZMod p,
      (rsClause p d w c ∩ Bad).card =
        ∑ x ∈ Bad, if x ∈ rsClause p d w c then 1 else 0 := by
    intro c
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp [Finset.mem_inter, and_comm]
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  calc
    ∑ x ∈ Bad, ∑ c : Fin (d + 1) → ZMod p, (if x ∈ rsClause p d w c then 1 else 0)
      = ∑ x ∈ Bad, (Finset.univ.filter (fun c : Fin (d + 1) → ZMod p => x ∈ rsClause p d w c)).card := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_boole]
          simp
    _ = ∑ _x ∈ Bad, p ^ d := Finset.sum_congr rfl (fun x _ => rsClause_degree p d w x)
    _ = p ^ d * Bad.card := by simp [mul_comm]

end PolynomialDesign

end Erdos78CZ16

end

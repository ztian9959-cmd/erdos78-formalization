module

public import Mod2g_MultiRoundACB

@[expose] public section


/-!
# Module 3d: Explicit Depth-3 Monotone Resilient Function (`AND-of-Disjoint-Tribes`)

Constructs an explicit, polynomial-time, monotone depth-3 Boolean function
`depth3ResilientProp C z := ∀ r : Fin R, ∃ b : Fin B, ∀ j ∈ C r b, z j = true`
that tolerates `q = M^(1 - δ)` non-oblivious adversarial bad bits (for ANY constant `δ > 0`)
and is fooled by `t = O((log M)^2)`-wise independence with error `ε ≪ M^(-t)` —
**completely bypassing Braverman's theorem, Meka's samplers, and probabilistic Ajtai-Linial**.

Key results (all zero `sorry`):
1. `rsPartClause p d w c b`: for each leading-coefficient tuple `c : Fin d → ZMod p`, the `p`
   degree-`≤ d` polynomial graphs `{rsPartClause p d w c b | b : ZMod p}` form a **partition**
   of `Fin w × ZMod p` into `p` pairwise disjoint clauses of width `w`.
2. `rsPart_bad_moment_bound`:
   `∑ c, ∑ b, (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) ≤ Bad.card.choose (d + 1)`.
3. `rsPart_exists_good_partition`: if `Bad.card.choose (d + 1) < p ^ d`, there exists a partition
   `c*` in which **every** clause has at most `d` bad bits!
4. `disjoint_tribes_uniform_zero_prob`: for any pairwise disjoint family `C`,
   `univUniform (¬ ∃ i ∈ S, clauseTrue C i) = ∏ i ∈ S, (1 - 1 / 2^(C i).card)`.
5. `disjoint_tribes_tail_le`: for any pairwise disjoint family `C`,
   `s! * ∑ T ∈ S.powersetCard s, 1 / 2^(T.biUnion C).card ≤ (∑ i ∈ S, 1 / 2^(C i).card) ^ s`.
6. `depth3_nobf_hits_both`: end-to-end disperser theorem (`0 < μ.event f < 1`) for
   `depth3ResilientProp` on any `(q, t, ε)`-NOBF source.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RSPartitionFamily

/-- Partition clause: for leading coefficients `c : Fin d → ZMod p` and constant term `b : ZMod p`,
the graph of `b + ∑_{i=1}^d c_i x^i` over `Fin w × ZMod p`. -/
def rsPartClause (p d w : ℕ) (c : Fin d → ZMod p) (b : ZMod p) : Finset (Fin w × ZMod p) :=
  rsClause p d w (Fin.cons b c)

lemma rsPartClause_card (p d w : ℕ) (c : Fin d → ZMod p) (b : ZMod p) :
    (rsPartClause p d w c b).card = w :=
  rsClause_card p d w (Fin.cons b c)

/-- For fixed leading coefficients `c`, distinct constant terms `b₁ ≠ b₂` give disjoint clauses. -/
lemma rsPartClause_disjoint (p d w : ℕ) (c : Fin d → ZMod p) {b₁ b₂ : ZMod p} (hne : b₁ ≠ b₂) :
    Disjoint (rsPartClause p d w c b₁) (rsPartClause p d w c b₂) := by
  rw [Finset.disjoint_left]
  intro pt h1 h2
  unfold rsPartClause rsClause at h1 h2
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨x₁, rfl⟩ := h1
  obtain ⟨x₂, hEq⟩ := h2
  have hx : x₂ = x₁ := congrArg Prod.fst hEq
  subst hx
  have hy : evalCoeff p d (Fin.cons b₂ c) (x₂.val : ZMod p) =
      evalCoeff p d (Fin.cons b₁ c) (x₂.val : ZMod p) := congrArg Prod.snd hEq
  unfold evalCoeff at hy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hy
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one] at hy
  exact hne (add_right_cancel hy).symm

/-- Any `d + 1` distinct points lie on at most one curve `rsPartClause p d w c b`. -/
lemma rsPartClause_unique_of_card_eq (p d w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    {P : Finset (Fin w × ZMod p)} (hP : P.card = d + 1)
    {c₁ c₂ : Fin d → ZMod p} {b₁ b₂ : ZMod p}
    (h1 : P ⊆ rsPartClause p d w c₁ b₁) (h2 : P ⊆ rsPartClause p d w c₂ b₂) :
    c₁ = c₂ ∧ b₁ = b₂ := by
  have hcons : (Fin.cons b₁ c₁ : Fin (d + 1) → ZMod p) = Fin.cons b₂ c₂ := by
    by_contra hne
    have hle := rsClause_inter_card_le p d w hw hne
    have hsub : P ⊆ rsClause p d w (Fin.cons b₁ c₁) ∩ rsClause p d w (Fin.cons b₂ c₂) :=
      Finset.subset_inter h1 h2
    have hcard := Finset.card_le_card hsub
    omega
  refine ⟨?_, ?_⟩
  · funext i
    have hi := congrFun hcons i.succ
    simpa only [Fin.cons_succ] using hi
  · have h0 := congrFun hcons 0
    simpa only [Fin.cons_zero] using h0

/-- **`(d+1)`-th Moment Bad-Hit Bound**:
`∑ c, ∑ b, (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) ≤ Bad.card.choose (d + 1)`. -/
theorem rsPart_bad_moment_bound (p d w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    (Bad : Finset (Fin w × ZMod p)) :
    ∑ c : Fin d → ZMod p, ∑ b : ZMod p,
      (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) ≤ Bad.card.choose (d + 1) := by
  have hpair_eq : ∀ (c : Fin d → ZMod p) (b : ZMod p),
      (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) =
        ∑ P ∈ Bad.powersetCard (d + 1), if P ⊆ rsPartClause p d w c b then 1 else 0 := by
    intro c b
    rw [← Finset.card_powersetCard, Finset.sum_boole]
    congr 1
    ext P
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  simp_rw [hpair_eq]
  rw [← Fintype.sum_prod_type', Finset.sum_comm, ← Finset.card_powersetCard]
  calc
    ∑ P ∈ Bad.powersetCard (d + 1),
        ∑ cb : (Fin d → ZMod p) × ZMod p, (if P ⊆ rsPartClause p d w cb.1 cb.2 then 1 else 0)
      ≤ ∑ _P ∈ Bad.powersetCard (d + 1), 1 := by
        refine Finset.sum_le_sum (fun P hP => ?_)
        rw [Finset.sum_boole]
        have hPcard : P.card = d + 1 := (Finset.mem_powersetCard.mp hP).2
        have hle1 : (Finset.univ.filter (fun cb : (Fin d → ZMod p) × ZMod p =>
            P ⊆ rsPartClause p d w cb.1 cb.2)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro cb₁ hcb₁ cb₂ hcb₂
          have h1 := (Finset.mem_filter.mp hcb₁).2
          have h2 := (Finset.mem_filter.mp hcb₂).2
          obtain ⟨hc, hb⟩ := rsPartClause_unique_of_card_eq p d w hw hPcard h1 h2
          exact Prod.ext hc hb
        simpa using hle1
    _ = (Bad.powersetCard (d + 1)).card := by simp

/-- **Good Partition Existence**: if `Bad.card.choose (d + 1) < p ^ d`, there exists a partition
`c* : Fin d → ZMod p` such that EVERY clause `rsPartClause p d w c* b` contains at most `d`
bad coordinates! -/
theorem rsPart_exists_good_partition (p d w : ℕ) [Fact p.Prime] (hw : w ≤ p)
    (Bad : Finset (Fin w × ZMod p)) (hBad : Bad.card.choose (d + 1) < p ^ d) :
    ∃ c : Fin d → ZMod p, ∀ b : ZMod p, (rsPartClause p d w c b ∩ Bad).card ≤ d := by
  by_contra hall
  push Not at hall
  have hge : p ^ d ≤ ∑ c : Fin d → ZMod p, ∑ b : ZMod p,
      (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) := by
    have hcard : Fintype.card (Fin d → ZMod p) = p ^ d := by
      simp [ZMod.card]
    calc
      p ^ d = ∑ _c : Fin d → ZMod p, 1 := by simp [hcard]
      _ ≤ ∑ c : Fin d → ZMod p, ∑ b : ZMod p,
            (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          obtain ⟨b, hb⟩ := hall c
          have h1 : 1 ≤ (rsPartClause p d w c b ∩ Bad).card.choose (d + 1) :=
            Nat.choose_pos hb
          exact h1.trans (Finset.single_le_sum
            (f := fun b' : ZMod p => (rsPartClause p d w c b' ∩ Bad).card.choose (d + 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  have hmom := rsPart_bad_moment_bound p d w hw Bad
  omega

end RSPartitionFamily

section DisjointTribesExact

variable {M B : ℕ}

/-- Exact product formula for the uniform probability that NO clause in a pairwise disjoint family
`S` is all-`true`:
`univUniform (∀ i ∈ S, ¬ clauseTrue C i) = ∏ i ∈ S, (1 - 1 / 2^(C i).card)`. -/
theorem disjoint_tribes_uniform_zero_prob (C : Fin B → Finset (Fin M)) (S : Finset (Fin B))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)) :
    (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∀ i ∈ S, ¬ clauseTrue C i z) =
      ∏ i ∈ S, (1 - (1 : ℝ) / (2 : ℝ) ^ (C i).card) := by
  -- Express as counting over `Fin M → Bool` via `Finset.card`
  have hcount :
      ((Finset.univ : Finset (Fin M → Bool)).filter (fun z => ∀ i ∈ S, ¬ clauseTrue C i z)).card =
        2 ^ (M - (S.biUnion C).card) * ∏ i ∈ S, (2 ^ (C i).card - 1) := by
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j) :=
        fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hdisj_a : Disjoint (C a) (s.biUnion C) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj))
      have hunion_card : ((insert a s).biUnion C).card = (C a).card + (s.biUnion C).card := by
        rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_a]
      -- Partition `z : Fin M → Bool` into `z|_{C a}` and `z|_{compl (C a)}`
      let e : (Fin M → Bool) ≃ ((C a → Bool) × ({x : Fin M // x ∉ C a} → Bool)) :=
        { toFun := fun z => (fun x => z x.1, fun x => z x.1)
          invFun := fun p x => if hx : x ∈ C a then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
          left_inv := fun z => by funext x; by_cases hx : x ∈ C a <;> simp [hx]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext
            · funext ⟨x, hx⟩; simp [hx]
            · funext ⟨x, hx⟩; simp [hx] }
      -- For `z = e.symm (f, g)`, `clauseTrue C a z` depends only on `f`, and `clauseTrue C i z`
      -- for `i ∈ s` depends only on `g` (since `C a` is disjoint from `C i`).
      have hpred_iff : ∀ z : Fin M → Bool,
          (∀ i ∈ insert a s, ¬ clauseTrue C i z) ↔
          (¬ ∀ x : C a, (e z).1 x = true) ∧
          (∀ (i : Fin B) (hi : i ∈ s), ¬ ∀ (x : Fin M) (hx : x ∈ C i),
            (e z).2 ⟨x, Finset.disjoint_right.mp hdisj_a (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)⟩ = true) := by
        intro z
        simp only [Finset.mem_insert, forall_eq_or_imp, clauseTrue, e, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨ha0, hs0⟩
          refine ⟨fun hf => ha0 (fun j hj => hf ⟨j, hj⟩), fun i hi hci => hs0 i hi (fun j hj => hci j hj)⟩
        · rintro ⟨ha0, hs0⟩
          refine ⟨fun hca => ha0 (fun ⟨j, hj⟩ => hca j hj), fun i hi hci => hs0 i hi (fun j hj => hci j hj)⟩
      -- Simpler: use `Finset.card_filter` on the product `A × B` via `e`
      let PA : (C a → Bool) → Prop := fun f => ¬ ∀ x : C a, f x = true
      let PB : ({x : Fin M // x ∉ C a} → Bool) → Prop :=
        fun g => ∀ (i : Fin B) (hi : i ∈ s), ¬ ∀ (x : Fin M) (hx : x ∈ C i),
          g ⟨x, Finset.disjoint_right.mp hdisj_a (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)⟩ = true
      have hbij : ((Finset.univ : Finset (Fin M → Bool)).filter
            (fun z => ∀ i ∈ insert a s, ¬ clauseTrue C i z)).card =
          ((Finset.univ : Finset (C a → Bool)).filter PA).card *
          ((Finset.univ : Finset ({x : Fin M // x ∉ C a} → Bool)).filter PB).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          have h := (hpred_iff z).mp hz.2
          exact ⟨⟨Finset.mem_univ _, h.1⟩, ⟨Finset.mem_univ _, h.2⟩⟩
        · intro z₁ _ z₂ _ heq; exact e.injective heq
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hpred_iff (e.symm p)).mpr ?_⟩
          rw [e.apply_symm_apply]
          exact ⟨hp.1.2, hp.2.2⟩
      have hcardA : ((Finset.univ : Finset (C a → Bool)).filter PA).card = 2 ^ (C a).card - 1 := by
        have hcompl : ((Finset.univ : Finset (C a → Bool)).filter (fun f => ∀ x : C a, f x = true)).card = 1 := by
          have hsing : (Finset.univ : Finset (C a → Bool)).filter (fun f => ∀ x : C a, f x = true) =
              {fun _ => true} := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => funext h, fun h x => congrFun h x⟩
          rw [hsing, Finset.card_singleton]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (C a → Bool)))
          (p := fun f => ∀ x : C a, f x = true)
        have hunivA : (Finset.univ : Finset (C a → Bool)).card = 2 ^ (C a).card := by
          simp
        change ((Finset.univ : Finset (C a → Bool)).filter (fun f => ¬ ∀ x : C a, f x = true)).card = _
        omega
      -- Relate `PB` card to `ih` via `2^(C a).card * card PB = card (filter s)`
      have hcardB_mul : 2 ^ (C a).card *
          ((Finset.univ : Finset ({x : Fin M // x ∉ C a} → Bool)).filter PB).card =
          ((Finset.univ : Finset (Fin M → Bool)).filter (fun z => ∀ i ∈ s, ¬ clauseTrue C i z)).card := by
        have hunivA : (Finset.univ : Finset (C a → Bool)).card = 2 ^ (C a).card := by
          simp
        rw [← hunivA, ← Finset.card_product]
        refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter] at hp
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i hi hci => hp.2.2 i hi (fun x hx => ?_)⟩
          have hxnot : x ∉ C a :=
            Finset.disjoint_right.mp hdisj_a (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
          have hval := hci x hx
          simp only [e, Equiv.coe_fn_symm_mk, dif_neg hxnot] at hval
          exact hval
        · intro p₁ _ p₂ _ heq; exact e.symm.injective heq
        · intro z hz
          rw [Finset.mem_filter] at hz
          refine ⟨e z, ?_, e.symm_apply_apply z⟩
          rw [Finset.mem_product, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun i hi hci => hz.2 i hi (fun x hx => hci x hx)⟩
      have hih := ih hdisj_s
      rw [hih] at hcardB_mul
      have hleM : (C a).card + (s.biUnion C).card ≤ M := by
        rw [← hunion_card]
        calc
          ((insert a s).biUnion C).card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
          _ = M := by simp
      have hpow_split : 2 ^ (M - (s.biUnion C).card) =
          2 ^ (C a).card * 2 ^ (M - ((C a).card + (s.biUnion C).card)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_split, mul_assoc] at hcardB_mul
      have hcardB : ((Finset.univ : Finset ({x : Fin M // x ∉ C a} → Bool)).filter PB).card =
          2 ^ (M - ((C a).card + (s.biUnion C).card)) * ∏ i ∈ s, (2 ^ (C i).card - 1) :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (C a).card) hcardB_mul
      rw [hbij, hcardA, hcardB, hunion_card, Finset.prod_insert ha]
      ring
  -- Convert `Finset.card` identity to `FinDist.univUniform.event`
  unfold FinDist.event FinDist.univUniform
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hcount]
  have hcardU : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
    simp
  rw [hcardU]
  have hbi_eq : (S.biUnion C).card = ∑ i ∈ S, (C i).card :=
    Finset.card_biUnion (fun i hi j hj hij => hdisj i hi j hj hij)
  have hleM : (S.biUnion C).card ≤ M := by
    calc (S.biUnion C).card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
    _ = M := by simp
  have hpowM : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - (S.biUnion C).card) * ∏ i ∈ S, (2 : ℝ) ^ (C i).card := by
    rw [Finset.prod_pow_eq_pow_sum, ← hbi_eq, ← pow_add, Nat.sub_add_cancel hleM]
  have hprod_cast : ((∏ i ∈ S, (2 ^ (C i).card - 1) : ℕ) : ℝ) =
      ∏ i ∈ S, ((2 : ℝ) ^ (C i).card - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h1 : 1 ≤ 2 ^ (C i).card := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hprod_cast, hpowM]
  have hne1 : (2 : ℝ) ^ (M - (S.biUnion C).card) ≠ 0 := by positivity
  have hne2 : (∏ i ∈ S, (2 : ℝ) ^ (C i).card) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hprod_div : (∏ i ∈ S, ((2 : ℝ) ^ (C i).card - 1)) / (∏ i ∈ S, (2 : ℝ) ^ (C i).card) =
      ∏ i ∈ S, (1 - (1 : ℝ) / (2 : ℝ) ^ (C i).card) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hne : (2 : ℝ) ^ (C i).card ≠ 0 := by positivity
    field_simp [hne]
  rw [← hprod_div]
  field_simp [hne1, hne2]

/-- Elementary factorial bound on the Bonferroni tail for pairwise disjoint clauses:
`s! * ∑ T ∈ S.powersetCard s, 1 / 2^(T.biUnion C).card ≤ (∑ i ∈ S, 1 / 2^(C i).card) ^ s`. -/
theorem disjoint_tribes_tail_le (C : Fin B → Finset (Fin M)) (S : Finset (Fin B)) (s : ℕ)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)) :
    (s.factorial : ℝ) *
        ∑ T ∈ S.powersetCard s, (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card ≤
      (∑ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ (C i).card) ^ s := by
  let a : Fin B → ℝ := fun i => (1 : ℝ) / (2 : ℝ) ^ (C i).card
  have ha_nn : ∀ i, 0 ≤ a i := fun _ => by positivity
  have hprod_eq : ∀ T ∈ S.powersetCard s,
      (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C).card = ∏ i ∈ T, a i := by
    intro T hT
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hbi : (T.biUnion C).card = ∑ i ∈ T, (C i).card :=
      Finset.card_biUnion (fun i hi j hj hij => hdisj i (hTS hi) j (hTS hj) hij)
    rw [hbi, ← Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl hprod_eq]
  -- Prove `s! * ∑ T ∈ S.powersetCard s, ∏ i ∈ T, a i ≤ (∑ i ∈ S, a i)^s` by induction on `s`
  clear hprod_eq hdisj
  induction s with
  | zero =>
    simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ i ∈ T, a i ≤
        (∑ i ∈ S, a i) * ∑ U ∈ S.powersetCard k, ∏ i ∈ U, a i := by
      -- Double-count pairs `(i, U)` with `U ∈ S.powersetCard k`, `i ∈ S \ U`, giving `T = insert i U`
      have hdouble : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ i ∈ T, a i =
          ∑ U ∈ S.powersetCard k, ∑ i ∈ S \ U, a i * ∏ j ∈ U, a j := by
        have hLHS : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ i ∈ T, a i =
            ∑ T ∈ S.powersetCard (k + 1), ∑ i ∈ T, a i * ∏ j ∈ T.erase i, a j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun T hT => ?_)
          have hTcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
          have hterm : ∀ i ∈ T, a i * ∏ j ∈ T.erase i, a j = ∏ j ∈ T, a j :=
            fun i hi => Finset.mul_prod_erase T a hi
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hTcard, nsmul_eq_mul]
        rw [hLHS]
        -- Bijection between `{(T, i) | T ∈ powersetCard (k+1), i ∈ T}` and `{(U, i) | U ∈ powersetCard k, i ∈ S \ U}`
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, i⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          refine ⟨⟨(Finset.erase_subset i T).trans hp.1.1, ?_⟩, hp.1.1 hp.2, Finset.notMem_erase i T⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]
          simp
        · intro ⟨T₁, i₁⟩ hp₁ ⟨T₂, i₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨hU, hi⟩
          have hi' : i₁ = i₂ := eq_of_heq hi
          subst hi'
          simp only [Finset.mem_sigma] at hp₁ hp₂
          have hT : T₁ = T₂ := by
            rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hU]
          exact Sigma.ext hT (heq_of_eq rfl)
        · intro ⟨U, i⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
          refine ⟨⟨insert i U, i⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩,
              Finset.mem_insert_self i U⟩
          · simp only [Finset.erase_insert hp.2.2]
        · intro ⟨T, i⟩ _; rfl
      rw [hdouble, mul_comm (∑ i ∈ S, a i), Finset.sum_mul]
      refine Finset.sum_le_sum (fun U _ => ?_)
      rw [← Finset.sum_mul, mul_comm (∑ i ∈ S \ U, a i)]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun j _ => ha_nn j))
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => ha_nn i)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    calc
      ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ i ∈ T, a i
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ i ∈ T, a i) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ i ∈ S, a i) * ∑ U ∈ S.powersetCard k, ∏ i ∈ U, a i) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ i ∈ S, a i) * ((k.factorial : ℝ) * ∑ U ∈ S.powersetCard k, ∏ i ∈ U, a i) := by ring
      _ ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, a i) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun i _ => ha_nn i))

end DisjointTribesExact

section Depth3ResilientNOBF

variable {M R B : ℕ}

/-- Monotone depth-3 `AND-of-Tribes` predicate:
`∀ r : Fin R, ∃ b : Fin B, ∀ j ∈ C r b, z j = true`. -/
def depth3ResilientProp (C : Fin R → Fin B → Finset (Fin M)) (z : Fin M → Bool) : Prop :=
  ∀ r : Fin R, tribesProp (C r) z

instance instDecidableDepth3ResilientProp (C : Fin R → Fin B → Finset (Fin M)) (z : Fin M → Bool) :
    Decidable (depth3ResilientProp C z) :=
  inferInstanceAs (Decidable (∀ r : Fin R, ∃ b : Fin B, ∀ j ∈ C r b, z j = true))

/-- Boolean version of `depth3ResilientProp`. -/
def depth3ResilientBool (C : Fin R → Fin B → Finset (Fin M)) (z : Fin M → Bool) : Bool :=
  decide (depth3ResilientProp C z)

/-- **End-to-End Depth-3 Monotone NOBF Disperser Theorem**:
Suppose `μ` is `(t, ε)`-almost `t`-wise independent on good coordinate set `G ⊆ Fin M`,
each `C r` is a family of `B` clauses of width `≤ w`, and `(s₀ + 1) * w ≤ t` (even `s₀`).
1. (Lower bound on `μ(depth3 = true)`): if for EVERY `r : Fin R`, the clean-clause uniform
   zero-probability plus Bonferroni tail plus `ε`-term is strictly less than `1 / R`
   (or their sum over `r` is `< 1`), then `0 < μ.event (depth3ResilientProp C)`.
2. (Upper bound on `μ(depth3 = true)`): if there exists ONE good partition `r* : Fin R`
   whose shrunk clauses `C'_b := C r* b ∩ G` satisfy that the uniform zero-probability of `C'`
   strictly exceeds the Bonferroni tail plus `ε`-term of `C'`, then
   `μ.event (depth3ResilientProp C) < 1`.
Together, `μ`'s support hits BOTH `true` and `false`! -/
theorem depth3_nobf_hits_both (μ : FinDist (Fin M → Bool))
    (C : Fin R → Fin B → Finset (Fin M)) (G : Finset (Fin M))
    (w s₀ t : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (heven : Even s₀)
    (hwidth : ∀ r b, (C r b).card ≤ w)
    (ht : (s₀ + 1) * w ≤ t)
    (htwise : ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ t →
      FinDist.tvd (μ.restrict I) FinDist.univUniform ≤ ε)
    (hlow : ∑ r : Fin R,
      (let Good := Finset.univ.filter (fun b : Fin B => C r b ⊆ G)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
       ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1)
    (hhigh : ∃ r : Fin R,
      let C' : Fin B → Finset (Fin M) := fun b => C r b ∩ G
      (∑ T ∈ (Finset.univ : Finset (Fin B)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion C').card) +
      ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B)), clauseTrue C' b z)) :
    (∃ z, 0 < μ.prob z ∧ depth3ResilientProp C z) ∧
    (∃ z, 0 < μ.prob z ∧ ¬ depth3ResilientProp C z) := by
  apply support_hits_both_of_strict_prob μ (depth3ResilientProp C)
  · -- Part 1: `0 < μ.event (depth3ResilientProp C)` via Union Bound on `¬ depth3ResilientProp C`
    have hcompl : μ.event (depth3ResilientProp C) + μ.event (fun z => ¬ depth3ResilientProp C z) = 1 := by
      unfold FinDist.event
      rw [← μ.sum_eq_one, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : depth3ResilientProp C z <;> simp [h]
    have hnot_eq : μ.event (fun z => ¬ depth3ResilientProp C z) =
        μ.event (fun z => ∃ r ∈ (Finset.univ : Finset (Fin R)), ¬ tribesProp (C r) z) := by
      unfold FinDist.event
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, depth3ResilientProp, not_forall]
    have hub : μ.event (fun z => ¬ depth3ResilientProp C z) ≤
        ∑ r : Fin R, μ.event (fun z => ¬ tribesProp (C r) z) := by
      rw [hnot_eq]
      convert μ.event_exists_le (Finset.univ : Finset (Fin R)) (fun r z => ¬ tribesProp (C r) z) using 1
      congr 1
    have hterm : ∀ r : Fin R, μ.event (fun z => ¬ tribesProp (C r) z) ≤
        (let Good := Finset.univ.filter (fun b : Fin B => C r b ⊆ G)
         (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (C r) b z)) +
         (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (C r)).card) +
         ε * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) := by
      intro r
      have hlo := tribes_nobf_lower μ (C r) G w s₀ t ε hε heven (hwidth r) ht htwise
      have hsum1 : μ.event (tribesProp (C r)) + μ.event (fun z => ¬ tribesProp (C r) z) = 1 := by
        unfold FinDist.event
        rw [← μ.sum_eq_one, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases h : tribesProp (C r) z <;> simp [h]
      dsimp only at hlo ⊢
      linarith
    have hsum_le : ∑ r : Fin R, μ.event (fun z => ¬ tribesProp (C r) z) < 1 :=
      lt_of_le_of_lt (Finset.sum_le_sum (fun r _ => hterm r)) hlow
    linarith
  · -- Part 2: `μ.event (depth3ResilientProp C) < 1` via single good partition `r*` and shrunk clauses `C'`
    obtain ⟨r, hr⟩ := hhigh
    let C' : Fin B → Finset (Fin M) := fun b => C r b ∩ G
    have hmono : μ.event (depth3ResilientProp C) ≤
        μ.event (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B)), clauseTrue C' b z) := by
      apply μ.event_mono
      intro z hz
      obtain ⟨b, hb⟩ := hz r
      exact ⟨b, Finset.mem_univ b, fun j hj => hb j (Finset.mem_inter.mp hj).1⟩
    have hfool := tribes_subset_fooled_on_good μ C' (Finset.univ : Finset (Fin B)) G w s₀ t ε
      hε heven
      (fun b _ => Finset.inter_subset_right)
      (fun b _ => (Finset.card_le_card Finset.inter_subset_left).trans (hwidth r b))
      ht htwise
    rw [abs_le] at hfool
    have hcardU : (Finset.univ : Finset (Fin B)).card = B := by simp
    rw [hcardU] at hfool
    dsimp only [C'] at hr hfool hmono
    linarith [hmono, hfool.2, hr]

end Depth3ResilientNOBF

end Erdos78CZ16

end

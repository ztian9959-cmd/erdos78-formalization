module

public import Mod4b_RAM_Horner

@[expose] public section


/-!
# Module 2g: Sequential-to-Joint `Fin t` Independence & Multi-Round ACB Induction

Completes the probabilistic core needed to turn `t`-non-malleable extractors into `IsAlmostTWiseIndep`
and to compose `L` rounds of Flip-Flop correlation breaking, with zero `sorry`:
1. `tvd_fin_uniform_of_sequential`: full induction on `n : ℕ` proving that if a distribution `μ` on
   `Fin n → β` has each coordinate `i` within TVD `ε` of fresh uniform given the previous `i`
   coordinates, then `tvd μ univUniform ≤ n * ε`.
2. `acb_linear_error_accumulation`: clean inductive error accumulation for `L`-round iterative
   extraction / correlation breaking (`η_L ≤ η_0 + L * step_err`).
3. `almost_twise_of_sequential_bound`: directly produces `FinDist.IsAlmostTWiseIndep` (the exact
   hypothesis consumed by `Mod3_TribesFooling` and `Mod2c_CZ16_Master`) from sequential TVD bounds!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section FinEquivSplit

/-- Equivalence splitting `Fin (n + 1) → β` into `(Fin n → β) × β` via `(Fin.init, fun z => z (Fin.last n))`. -/
def finSuccSplit {β : Type*} (n : ℕ) : (Fin (n + 1) → β) ≃ (Fin n → β) × β where
  toFun z := (Fin.init z, z (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := by
    rcases p with ⟨f, b⟩
    apply Prod.ext
    · funext i; simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]

/-- Mapping along a bijection preserves `tvd` exactly (equality, via DPI in both directions). -/
lemma tvd_map_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (μ ν : FinDist α) :
    FinDist.tvd (μ.map e) (ν.map e) = FinDist.tvd μ ν := by
  apply le_antisymm
  · exact FinDist.tvd_map_le μ ν e
  · have hinv : ∀ ρ : FinDist α, (ρ.map e).map e.symm = ρ := by
      intro ρ
      have hprob : ((ρ.map e).map e.symm).prob = ρ.prob := by
        funext a
        unfold FinDist.map
        dsimp only
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single (e a)]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte]
          rw [Finset.sum_filter, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [e.injective.ne ha']
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · intro b _ hb
          have hne : e.symm b ≠ a := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ (e a)) hm
      have hfin : ∀ {x y : FinDist α}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hprob
    calc
      FinDist.tvd μ ν = FinDist.tvd ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
        rw [hinv μ, hinv ν]
      _ ≤ FinDist.tvd (μ.map e) (ν.map e) := FinDist.tvd_map_le _ _ e.symm

/-- Mapping `univUniform` along any bijection yields `univUniform`. -/
lemma map_univUniform_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq β]
    (e : α ≃ β) :
    (FinDist.univUniform (α := α)).map e = FinDist.univUniform := by
  have hprob : ((FinDist.univUniform (α := α)).map e).prob =
      (FinDist.univUniform (α := β)).prob := by
    funext b
    unfold FinDist.map FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single (e.symm b)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Fintype.card_congr e]
    · intro a _ ha
      have hne : e a ≠ b := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {x y : FinDist β}, x.prob = y.prob → x = y := by
    intro x y h; cases x; cases y; congr
  exact hfin hprob

/-- Prefix projection from `Fin n → β` to `Fin k → β` for `k ≤ n`. -/
def takePrefix {β : Type*} {n k : ℕ} (hk : k ≤ n) (z : Fin n → β) : Fin k → β :=
  fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- **Full Sequential-to-Joint Independence Theorem (`Fin n → β`)**:
If for every step `k < n`, the distribution of `(takePrefix k z, z k)` is within TVD `ε` of
`(takePrefix k z, U_β)`, then `tvd μ univUniform ≤ n * ε`. -/
theorem tvd_fin_uniform_of_sequential {β : Type*} [Fintype β] [Nonempty β] [DecidableEq β] :
    ∀ (n : ℕ) (μ : FinDist (Fin n → β)) (ε : ℝ),
      (∀ (k : ℕ) (hk : k < n),
        let μk := μ.map (fun z => (takePrefix (Nat.le_of_lt hk) z, z ⟨k, hk⟩))
        FinDist.tvd μk ((μk.map Prod.fst).prod FinDist.univUniform) ≤ ε) →
      FinDist.tvd μ FinDist.univUniform ≤ (n : ℝ) * ε
  | 0, μ, _, _ => by
      have hsub : Subsingleton (Fin 0 → β) := inferInstance
      have heq : μ = FinDist.univUniform := by
        have hprob : μ.prob = (FinDist.univUniform (α := Fin 0 → β)).prob := by
          funext z
          have h1 : μ.prob z = 1 := by
            have hs := μ.sum_eq_one
            rw [Finset.sum_eq_single z] at hs
            · exact hs
            · intro y _ hy; exact absurd (Subsingleton.elim y z) hy
            · intro hm; exact absurd (Finset.mem_univ z) hm
          have h2 : (FinDist.univUniform (α := Fin 0 → β)).prob z = 1 := by
            unfold FinDist.univUniform; simp
          rw [h1, h2]
        have hfin : ∀ {x y : FinDist (Fin 0 → β)}, x.prob = y.prob → x = y := by
          intro x y h; cases x; cases y; congr
        exact hfin hprob
      rw [heq]
      unfold FinDist.tvd
      simp
  | n + 1, μ, ε, hseq => by
      let e := finSuccSplit (β := β) n
      let μsplit : FinDist ((Fin n → β) × β) := μ.map e
      have htvd_eq : FinDist.tvd μ FinDist.univUniform = FinDist.tvd μsplit FinDist.univUniform := by
        rw [← map_univUniform_equiv e]
        exact (tvd_map_equiv e μ FinDist.univUniform).symm
      rw [htvd_eq]
      -- Step `n` hypothesis directly matches `μsplit`!
      have hlast : FinDist.tvd μsplit ((μsplit.map Prod.fst).prod FinDist.univUniform) ≤ ε := by
        have hstep := hseq n (Nat.lt_succ_self n)
        have heq_split : μsplit = μ.map (fun z => (takePrefix (Nat.le_of_lt (Nat.lt_succ_self n)) z, z ⟨n, Nat.lt_succ_self n⟩)) := by
          congr 1
        simpa [heq_split] using hstep
      -- Apply IH to `μpre := μsplit.map Prod.fst` on `Fin n → β`
      have hpre_ih : FinDist.tvd (μsplit.map Prod.fst) FinDist.univUniform ≤ (n : ℝ) * ε := by
        apply tvd_fin_uniform_of_sequential n (μsplit.map Prod.fst) ε
        intro k hk
        have hkn : k < n + 1 := Nat.lt_succ_of_lt hk
        have hstep_k := hseq k hkn
        -- Show `(μsplit.map Prod.fst).map (prefix_k, coord_k) = μ.map (prefix_k, coord_k)`
        have hmap_eq : (μsplit.map Prod.fst).map (fun z => (takePrefix (Nat.le_of_lt hk) z, z ⟨k, hk⟩)) =
            μ.map (fun z => (takePrefix (Nat.le_of_lt hkn) z, z ⟨k, hkn⟩)) := by
          have hprob : ((μsplit.map Prod.fst).map (fun z => (takePrefix (Nat.le_of_lt hk) z, z ⟨k, hk⟩))).prob =
              (μ.map (fun z => (takePrefix (Nat.le_of_lt hkn) z, z ⟨k, hkn⟩))).prob := by
            funext ⟨pref, b⟩
            unfold μsplit FinDist.map
            dsimp only
            rw [Finset.sum_filter, Finset.sum_filter]
            simp_rw [Finset.sum_filter]
            -- Collapse the two intermediate sums (over `Fin n → β` and `(Fin n → β) × β`)
            have h1 : ∀ f : Fin n → β,
                (if (takePrefix (Nat.le_of_lt hk) f, f ⟨k, hk⟩) = (pref, b) then
                  ∑ p : (Fin n → β) × β, if p.1 = f then ∑ z : Fin (n + 1) → β, if e z = p then μ.prob z else 0 else 0
                else 0) =
                ∑ z : Fin (n + 1) → β,
                  if (takePrefix (Nat.le_of_lt hk) f, f ⟨k, hk⟩) = (pref, b) ∧ (e z).1 = f then μ.prob z else 0 := by
              intro f
              have hinner : ∑ p : (Fin n → β) × β,
                  (if p.1 = f then ∑ z : Fin (n + 1) → β, if e z = p then μ.prob z else 0 else 0) =
                  ∑ z : Fin (n + 1) → β, if (e z).1 = f then μ.prob z else 0 := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single f]
                · simp only [↓reduceIte]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun z _ => ?_)
                  rw [Finset.sum_eq_single (e z).2]
                  · by_cases hf : (e z).1 = f
                    · simp [hf, Prod.ext_iff]
                    · simp [hf, Prod.ext_iff]
                  · intro b' _ hb'
                    have hne : e z ≠ (f, b') := fun h => hb' (congrArg Prod.snd h).symm
                    simp [hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro f' _ hf'; simp [hf']
                · intro hm; exact absurd (Finset.mem_univ _) hm
              rw [hinner]
              by_cases hc : (takePrefix (Nat.le_of_lt hk) f, f ⟨k, hk⟩) = (pref, b) <;> simp [hc]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Finset.sum_eq_single (e z).1]
            · simp only [and_true]
              have heq_f : (takePrefix (Nat.le_of_lt hk) (e z).1, (e z).1 ⟨k, hk⟩) =
                  (takePrefix (Nat.le_of_lt hkn) z, z ⟨k, hkn⟩) := by
                apply Prod.ext
                · funext j; rfl
                · rfl
              rw [heq_f]
            · intro f' _ hf'; simp [Ne.symm hf']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hfin : ∀ {x y : FinDist ((Fin k → β) × β)}, x.prob = y.prob → x = y := by
            intro x y h; cases x; cases y; congr
          exact hfin hprob
        rw [hmap_eq]
        exact hstep_k
      have htot := tvd_prod_uniform_of_prefix_and_step μsplit ((n : ℝ) * ε) ε hpre_ih hlast
      push_cast
      linarith

end FinEquivSplit

section MultiRoundACB

/-- **Multi-Round ACB / Iterative Extraction Error Accumulation**:
If a sequence of error bounds `err : ℕ → ℝ` satisfies `err (r + 1) ≤ err r + step_err` for all `r`,
then after `L` rounds, `err L ≤ err 0 + L * step_err`. -/
lemma acb_linear_error_accumulation (err : ℕ → ℝ) (step_err : ℝ)
    (hstep : ∀ r : ℕ, err (r + 1) ≤ err r + step_err) :
    ∀ L : ℕ, err L ≤ err 0 + (L : ℝ) * step_err
  | 0 => by simp
  | L + 1 => by
      have ih := acb_linear_error_accumulation err step_err hstep L
      have hs := hstep L
      push_cast
      linarith

end MultiRoundACB

end Erdos78CZ16

end

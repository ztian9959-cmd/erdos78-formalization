module

public import Mod2y5_QBudget

@[expose] public section


namespace Erdos78CZ16

theorem strong_pad {S X Y : Type} (D : Type)
    [Fintype S] [Fintype X] [Fintype Y] [Fintype D]
    [Nonempty S] [Nonempty Y] [Nonempty D]
    [DecidableEq S] [DecidableEq Y] [DecidableEq D]
    {E : S → X → Y} {k ε : ℝ} (h : IsStrongSeededExt E k ε) :
    IsStrongSeededExt (fun p : D × S => E p.2) k ε := by
  intro μ hk
  refine le_trans (le_of_eq ?_) (h μ hk)
  unfold FinDist.tvd
  congr 1
  let f := fun p : S × Y => |(strongExtDist μ E).prob p -
    (FinDist.univUniform (α := S × Y)).prob p|
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hp : (0 : ℝ) < Fintype.card D := by positivity
  have step (d : D) (s : S) (y : Y) :
      |(strongExtDist μ (fun p : D × S => E p.2)).prob ((d,s),y) -
        (FinDist.univUniform (α := (D × S) × Y)).prob ((d,s),y)| =
      (1 / (Fintype.card D : ℝ)) * f (s,y) := by
    unfold f
    rw [strongExtDist_prob, strongExtDist_prob, ← abs_of_pos (show 0 < 1 / (Fintype.card D : ℝ) by positivity), ← abs_mul]
    simp only [FinDist.univUniform, Fintype.card_prod, Nat.cast_mul]
    congr 1
    field_simp
  simp only [step, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne', one_mul]
  exact (Fintype.sum_prod_type f).symm

def splitSeed (n d : ℕ) :
    (Fin (n+d) → ZMod 2) ≃ (Fin d → ZMod 2) × (Fin n → ZMod 2) :=
  ((finSumFinEquiv (m := n) (n := d)).symm.arrowCongr (Equiv.refl (ZMod 2))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))

private theorem splitSeed_prefix (n d : ℕ) (h : n ≤ n+d) (s : Fin (n+d) → ZMod 2) :
    takePrefix h s = (splitSeed n d s).2 := by
  funext i
  rfl

theorem strong_project {S D A X Y : Type}
    [Fintype S] [Fintype D] [Fintype A] [Fintype X] [Fintype Y]
    [Nonempty S] [Nonempty D] [Nonempty A] [Nonempty Y]
    [DecidableEq S] [DecidableEq D] [DecidableEq A] [DecidableEq Y]
    (e : A ≃ D × S) {E : S → X → Y} {k ε : ℝ} (h : IsStrongSeededExt E k ε) :
    IsStrongSeededExt (fun s => E (e s).2) k ε :=
  by
    have hh := strong_relabel e (Equiv.refl X) (Equiv.refl Y) (strong_pad D h)
    have he : (fun (s : A) (b : X) => Equiv.refl Y (E (e s).2 (Equiv.refl X b))) =
        (fun s => E (e s).2) := by funext s b; rfl
    rw [he] at hh
    exact hh

theorem strong_prefix {n m : ℕ} (hn : n ≤ m) {X Y : Type}
    [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {E : (Fin n → ZMod 2) → X → Y} {k ε : ℝ} (h : IsStrongSeededExt E k ε) :
    IsStrongSeededExt (fun s => E (takePrefix hn s)) k ε := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  have eq : (fun s => E (takePrefix hn s)) = (fun s => E (splitSeed n d s).2) :=
    funext fun s => congrArg E (splitSeed_prefix n d hn s)
  rw [eq]
  exact strong_project (splitSeed n d) h

theorem shared_seed {n m : ℕ} {X Y U V : Type}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] [DecidableEq U] [DecidableEq V]
    {Q : (Fin n → ZMod 2) → X → U} {F : (Fin m → ZMod 2) → Y → V}
    {k l ε η : ℝ} (hq : IsStrongSeededExt Q k ε) (hy : IsStrongSeededExt F l η) :
    IsStrongSeededExt (fun s => Q (takePrefix (le_max_left n m) s)) k ε ∧
    IsStrongSeededExt (fun s => F (takePrefix (le_max_right n m) s)) l η :=
  ⟨strong_prefix _ hq, strong_prefix _ hy⟩

/-- H_max times one more round, as used by the transcript error term. -/
theorem history_bits (a c b r t j h : ℕ) :
    let M := cglRoundHistFactor (2^a) (2^c) (2^b) (2^r) t
    2^h * M^j * M = 2^(h + (a+c+b+r) * (10*(t+1)) * (j+1)) := by
  intro M
  rw [mul_assoc, ← pow_succ, pow_add 2 h]
  unfold M cglRoundHistFactor
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul, Nat.mul_assoc (a+c+b+r)]

/-- Exact entropy bookkeeping for hdropX and hdropY. -/
theorem entropy_drop_bits (K K' T L : ℝ) :
    (2 : ℝ)^(-K) / (2^(-T) * 2^(-L)) ≤ 2^(-K') ↔ K' + T + L ≤ K := by
  have hp : (0 : ℝ) < 2 := by norm_num
  rw [div_le_iff₀ (by positivity), ← Real.rpow_add hp, ← Real.rpow_add hp,
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

end Erdos78CZ16

end

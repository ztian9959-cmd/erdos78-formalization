module

public import Mod2y11_Refresh

@[expose] public section


namespace Erdos78CZ16

/-- Three field elements supply the public prefix. -/
theorem point_generator (k l d : ℕ) (h : 2*3^l ≤ 2*3^k) (K : ℝ) :
    IsStrongSeededExt
      (fun s (x : Fin (d+1) → BinField k) => bitsToBinFieldEquiv l
        (fieldTruncPolyAffineExt (binFieldTrunc k (2*3^l) h) s x)) K
      ((1/2:ℝ) * Real.sqrt ((2:ℝ)^(2*3^l) *
        ((2:ℝ)^(-K) + (d:ℝ)/(2:ℝ)^(2*3^k)))) := by
  have he : IsStrongSeededExt
      (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k (2*3^l) h)) K
      ((1/2:ℝ) * Real.sqrt ((2:ℝ)^(2*3^l) *
        ((2:ℝ)^(-K) + (d:ℝ)/(2:ℝ)^(2*3^k)))) :=
    fun μ hk => binFieldTruncExt_strongExt k (2*3^l) d h μ K hk
  exact strong_relabel (Equiv.refl _) (Equiv.refl _) (bitsToBinFieldEquiv l) he

variable {X Y F : Type} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq Y] [DecidableEq F] in
theorem uniform_rows (E : Y × F → Prop) [DecidablePred E] (b : ℝ)
    (h : ∀ y : Y, (FinDist.univUniform (α := F)).event (fun r => E (y,r)) ≤ b) :
    (FinDist.univUniform (α := Y × F)).event E ≤ b := by
  unfold FinDist.event FinDist.univUniform at *
  simp only [Finset.sum_filter, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at *
  calc
    _ = ∑ y : Y, (1/(Fintype.card Y:ℝ)) *
        ∑ r : F, if E (y,r) then 1/(Fintype.card F:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> ring
    _ ≤ ∑ _y : Y, (1/(Fintype.card Y:ℝ))*b :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (by positivity)
    _ = b := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel (by positivity : (Fintype.card Y:ℝ) ≠ 0), one_mul]

variable {P : Type} [DecidableEq P] {d t : ℕ}

noncomputable def pointAdvice (pub : Y → P) (point : P → X → F)
    (enc : Y → Fin (d+1) → F) (x : X) (y : Y) : P × F :=
  (pub y, fieldPolyEval (enc y) (point (pub y) x))

theorem advice_average [DecidableEq X] (μ : FinDist X)
    (pub : Y → P) (point : P → X → F) (enc : Y → Fin (d+1) → F)
    (hinj : Function.Injective enc) (f : Fin t → Y → Y)
    (hne : ∀ i y, f i y ≠ y) (K ε : ℝ) (hk : μ.HasMinEntropy K)
    (he : IsStrongSeededExt (fun y => point (pub y)) K ε) :
    (μ.prod (FinDist.univUniform (α := Y))).event
      (fun z => ∃ i, pointAdvice pub point enc z.1 (f i z.2) =
        pointAdvice pub point enc z.1 z.2) ≤ ((t*d:ℕ):ℝ)/Fintype.card F + ε := by
  classical
  let E := fun z : Y × F => ∃ i, fieldPolyEval (enc (f i z.1)) z.2 = fieldPolyEval (enc z.1) z.2
  have hu : (FinDist.univUniform (α := Y × F)).event E ≤ ((t*d:ℕ):ℝ)/Fintype.card F := by
    apply uniform_rows
    intro y
    have hh := advice_field_bound (enc y) (fun i => enc (f i y))
      (fun i => hinj.ne (hne i y)) FinDist.univUniform 0 (by simp [FinDist.tvd])
    rw [add_zero] at hh
    exact hh
  let ρ := strongExtDist μ (fun y => point (pub y))
  have hd := (le_abs_self _).trans ((ρ.abs_event_sub_le_tvd FinDist.univUniform E).trans (he μ hk))
  have hreal : ρ.event E ≤ ((t*d:ℕ):ℝ)/Fintype.card F + ε := by linarith
  unfold ρ strongExtDist at hreal
  rw [FinDist.event_map] at hreal
  rw [← prod_map_swap FinDist.univUniform μ, FinDist.event_map]
  refine le_trans (FinDist.event_mono _ ?_) hreal
  rintro ⟨y,x⟩ ⟨i,hi⟩
  change pointAdvice pub point enc x (f i y) = pointAdvice pub point enc x y at hi
  obtain ⟨hp,hv⟩ := Prod.mk.inj hi
  change fieldPolyEval (enc (f i y)) (point (pub (f i y)) x) = _ at hv
  rw [hp] at hv
  exact ⟨i,hv⟩

abbrev PublicTriple (k : ℕ) := BinField k × (BinField k × BinField k)

noncomputable def shortPoint (k l D : ℕ) (h : 2*3^l ≤ 2*3^k)
    (s : PublicTriple k) (x : Fin (D+1) → BinField k) : BinField l :=
  bitsToBinFieldEquiv l (fieldTruncPolyAffineExt (binFieldTrunc k (2*3^l) h) s x)

theorem short_advice_bound {Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (k l D : ℕ) (h : 2*3^l ≤ 2*3^k)
    (μ : FinDist (Fin (D+1) → BinField k)) (K : ℝ) (hk : μ.HasMinEntropy K)
    (enc : Z × PublicTriple k → Fin (d+1) → BinField l)
    (hinj : Function.Injective enc)
    (f : Fin t → Z × PublicTriple k → Z × PublicTriple k) (hne : ∀ i y, f i y ≠ y) :
    (μ.prod (FinDist.univUniform (α := Z × PublicTriple k))).event
      (fun z => ∃ i, pointAdvice Prod.snd (shortPoint k l D h) enc z.1 (f i z.2) =
        pointAdvice Prod.snd (shortPoint k l D h) enc z.1 z.2) ≤
      ((t*d:ℕ):ℝ)/Fintype.card (BinField l) +
      (1/2:ℝ) * Real.sqrt ((2:ℝ)^(2*3^l) *
        ((2:ℝ)^(-K) + (D:ℝ)/(2:ℝ)^(2*3^k))) := by
  exact advice_average μ Prod.snd (shortPoint k l D h) enc hinj f hne K _ hk
    (strong_pad Z (point_generator k l D h K))

/-- The triple and one field value fit into the advice for every scale. -/
theorem advice_fits (i : ℕ) :
    3 * (2 * 3^(i+1)) + 2 * 3^i ≤ 2 * 3^(i+8) / 256 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  rw [pow_add, pow_add]
  norm_num
  omega

theorem point_sqrt_budget {A B e : ℝ} (he : 0 ≤ e)
    (ha : A ≤ e^2) (hb : B ≤ e^2) :
    (1/2:ℝ) * Real.sqrt (A+B) ≤ e := by
  have hs : Real.sqrt (A+B) ≤ 2*e := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith [sq_nonneg e]
  linarith

end Erdos78CZ16

end

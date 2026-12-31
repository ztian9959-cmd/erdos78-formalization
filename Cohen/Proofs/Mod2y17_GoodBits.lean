module

public import Mod2y16_SeedAverage

@[expose] public section


namespace Erdos78CZ16

variable {X Y R : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype R] [DecidableEq R] [Nonempty R]

omit [DecidableEq R] in
theorem balanced_bit {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (e : R ≃ Bool × D) :
    (FinDist.univUniform (α := R)).map (fun z => (e z).1) = FinDist.univUniform := by
  have h := congrArg (fun ν : FinDist (Bool × D) => ν.map Prod.fst)
    (map_univUniform_equiv e)
  rw [finDist_map_comp] at h
  refine h.trans ?_
  have hp : ((FinDist.univUniform (α := Bool × D)).map Prod.fst).prob =
      (FinDist.univUniform (α := Bool)).prob := by
    funext b
    simp only [FinDist.map, FinDist.univUniform, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.card_prod]
    simp
  generalize (FinDist.univUniform (α := Bool × D)).map Prod.fst = a at *
  generalize (FinDist.univUniform (α := Bool)) = b at *
  cases a; cases b; congr

theorem bit_gap {A : Type} [Fintype A] [DecidableEq A]
    (μ : FinDist X) (g : X → A × R) (bit : R → Bool)
    (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform) :
    gapToUniform μ (fun x => ((g x).1,bit (g x).2)) ≤ gapToUniform μ g := by
  let ν := μ.map (fun x => (g x).1)
  let u := FinDist.univUniform (α := R)
  have he : (ν.prod u).map (fun p => (p.1,bit p.2)) = ν.prod FinDist.univUniform := by
    have hh := prod_map_swap (u.map bit) ν
    rw [← map_prod_fst, finDist_map_comp, ← prod_map_swap ν u, finDist_map_comp] at hh
    rw [show u.map bit = FinDist.univUniform from hbit] at hh
    exact hh
  have hd := FinDist.tvd_map_le (μ.map g) (ν.prod u) (fun p => (p.1,bit p.2))
  rw [he, finDist_map_comp] at hd
  exact hd

theorem good_seed_bits [Nontrivial Y] (μ : FinDist X) (out : X → Y → R)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (t : ℕ) (ε τ : ℝ) (ht : 0 < τ)
    (hs : ∀ f : Fin t → Y → Y, (∀ i y, f i y ≠ y) →
      gapToUniform (μ.prod FinDist.univUniform)
        (fun z => ((z.2, fun i => out z.1 (f i z.2)),out z.1 z.2)) ≤ ε) :
    ∃ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / τ ∧
      ∀ y, y ∉ Bad → ∀ v : Fin t → Y, (∀ i, v i ≠ y) →
        gapToUniform μ (fun x => (fun i => bit (out x (v i)),bit (out x y))) ≤ τ := by
  let g := fun (v : Fin t → Y) (x : X) (y : Y) => (fun i => out x (v i),out x y)
  have poss : ∀ y : Y, ∃ v : Fin t → Y, ∀ i, v i ≠ y := by
    intro y
    obtain ⟨z,hz⟩ := exists_ne y
    exact ⟨fun _ => z, fun _ => hz⟩
  obtain ⟨Bad,hcard,hgood⟩ := simultaneous_seed_density μ g
    (fun y v => ∀ i, v i ≠ y) poss ε τ ht
    (fun f hf => hs (fun i y => f y i) (fun i y => hf y i))
  refine ⟨Bad,hcard,?_⟩
  intro y hy v hv
  have h := (bit_gap μ (fun x => g v x y) bit hbit).trans (hgood y hy v hv)
  exact (disclose_projection μ (fun x i => out x (v i)) (fun z i => bit (z i))
    (fun x => bit (out x y))).trans h


omit [Fintype Y] [DecidableEq Y] in
theorem distinct_rows [Nontrivial Y] (μ : FinDist X) (row : X → Y → Bool)
    {n t : ℕ} (seq : Fin n → Y) (hinj : Function.Injective seq)
    (hn : n ≤ t+1) (τ : ℝ)
    (hgood : ∀ j, ∀ v : Fin t → Y, (∀ i, v i ≠ seq j) →
      gapToUniform μ (fun x => (fun i => row x (v i),row x (seq j))) ≤ τ) :
    (μ.map (fun x i => row x (seq i))).tvd FinDist.univUniform ≤ (n:ℝ)*τ := by
  apply tvd_fin_uniform_of_sequential
  intro k hk
  have hkt : k ≤ t := by omega
  let j : Fin n := ⟨k,hk⟩
  obtain ⟨z,hz⟩ := exists_ne (seq j)
  let v : Fin t → Y := fun i => if h : i.val < k then seq ⟨i.val,h.trans hk⟩ else z
  have hv : ∀ i, v i ≠ seq j := by
    intro i
    unfold v
    split
    · intro he
      have hh := congrArg Fin.val (hinj he)
      simp only [j] at hh
      omega
    · exact hz
  have h := (disclose_projection μ (fun x i => row x (v i)) (takePrefix hkt)
    (fun x => row x (seq j))).trans (hgood j v hv)
  have he : (fun x => takePrefix hkt (fun i => row x (v i))) =
      (fun x => takePrefix (Nat.le_of_lt hk) (fun i => row x (seq i))) := by
    funext x i
    simp [takePrefix,v,i.isLt]
  have heq := fun x => congrFun he x
  simp only [heq] at h
  dsimp only
  rw [finDist_map_comp, finDist_map_comp]
  exact h

end Erdos78CZ16

end

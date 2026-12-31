module

public import Mod2y10_Branches

@[expose] public section


namespace Erdos78CZ16
variable {X Y P S Q : Type} [Fintype X] [Fintype Y] [Fintype P] [Fintype S] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq S] [DecidableEq Q]
  [Nonempty P] [Nonempty S] [Nonempty Q]

theorem prefix_deficit_step (μ : FinDist X) (ν : FinDist Y) (p : Y → P)
    (F : P → X → S) (K ε C : ℝ) (hc : 0 ≤ C)
    (hd : ∀ i, (ν.map p).prob i ≤ C / (Fintype.card P : ℝ))
    (hk : μ.HasMinEntropy K) (hf : IsStrongSeededExt F K ε) :
    let T := fun z : X × Y => p z.2
    ((μ.prod ν).map (fun z => (T z,F (T z) z.1))).tvd
      (((μ.prod ν).map T).prod FinDist.univUniform) ≤ C*ε := by
  intro T
  have hm : (μ.prod ν).map T = ν.map p := by
    have he : ((μ.prod ν).map T).prob = (ν.map p).prob := by
      funext i
      simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type, T]
      simp_rw [← mul_ite_zero, ← Finset.mul_sum]
      rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    generalize (μ.prod ν).map T = a at *
    generalize ν.map p = b at *
    cases a; cases b; congr
  rw [hm]
  have hh := strongExt_deficient_seed_tvd (ν.map p) μ F C hd
  have he : ((ν.map p).prod μ).map (fun z => (z.1,F z.1 z.2)) =
      (μ.prod ν).map (fun z => (T z,F (T z) z.1)) := by
    rw [← map_prod_fst, finDist_map_comp, ← prod_map_swap μ ν, finDist_map_comp]
    rfl
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hf μ hk) hc)


def refreshHist {t : ℕ} (p : Y → P) (F : P → X → S) (f : Fin t → Y → Y)
    (z : X × Y) : ((P × S) × (Fin t → P)) × (Fin t → S) :=
  (( (p z.2, F (p z.2) z.1), fun i => p (f i z.2)), fun i => F (p (f i z.2)) z.1)

def refreshQ (p : Y → P) (F : P → X → S) (G : S → Y → Q) (x : X) (y : Y) :=
  G (F (p y) x) y

omit [Fintype X] [Fintype Y] [Fintype P] [Fintype S] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq S] [DecidableEq Q]
  [Nonempty P] [Nonempty S] [Nonempty Q] in
theorem refresh_tampered {t : ℕ} (p : Y → P) (F : P → X → S) (G : S → Y → Q)
    (f : Fin t → Y → Y) (z : X × Y) (i : Fin t) :
    G ((refreshHist p F f z).2 i) (f i z.2) = refreshQ p F G z.1 (f i z.2) := rfl

theorem refresh_bound {t : ℕ} (μ : FinDist X) (ν : FinDist Y) (p : Y → P)
    (F : P → X → S) (G : S → Y → Q) (f : Fin t → Y → Y)
    (K L L' ε ζ C dt dl : ℝ) (hc : 0 ≤ C)
    (hd : ∀ i, (ν.map p).prob i ≤ C / (Fintype.card P : ℝ))
    (hk : μ.HasMinEntropy K) (hf : IsStrongSeededExt F K ε)
    (hl : ν.HasMinEntropy L) (ht : 0 < dt) (hu : 0 < dl) (hz : 0 ≤ ζ)
    (hdrop : (2:ℝ)^(-L)/(dt*dl) ≤ 2^(-L')) (hg : IsStrongSeededExt G L' ζ) :
    let T := refreshHist p F f
    IsRectMap T ∧
    ((μ.prod ν).map (fun z => (T z, G (T z).1.1.2 z.2))).tvd
      (((μ.prod ν).map T).prod FinDist.univUniform) ≤
      C*ε + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + ζ := by
  intro T
  let U := fun z : X × Y => p z.2
  have hr : IsRectMap U := ⟨fun _ _ => True, fun i y => p y = i, by simp [U]⟩
  let leak := fun (_ : P) (y : Y) (i : Fin t) => p (f i y)
  let V := fun z : X × Y => ((U z, F (U z) z.1), leak (U z) z.2)
  have hv : IsRectMap V := isRectMap_bob (isRectMap_alice hr F)
    (fun a y => leak a.1 y)
  let extra := fun (v : (P × S) × (Fin t → P)) (x : X) (i : Fin t) => F (v.2 i) x
  have hs := prefix_deficit_step μ ν p F K ε C hc hd hk hf
  have hq := interactive_bob_ext_step μ ν U hr F leak G L L' dt dl ζ (C*ε)
    hl ht hu hz hdrop hg hs
  exact ⟨isRectMap_alice hv extra, tvd_append_alice_to_bob_uniform μ ν V hv
    (fun v y => G v.1.2 y) extra _ hq⟩

omit [DecidableEq Y] [Nonempty P] in
/-- Transfer the original uniform marginal through conditioning on a
possibly correlated predicate. No independence of the prefix is needed. -/
theorem conditioned_prefix (ν : FinDist Y) (p : Y → P)
    (hu : ∀ i, (ν.map p).prob i = 1 / (Fintype.card P : ℝ))
    (D : Y → Prop) [DecidablePred D] (τ : ℝ) (ht : 0 < τ) (hd : τ ≤ ν.event D)
    (i : P) :
    ((condPredDist ν D (ht.trans_le hd)).map p).prob i ≤
      (1 / τ) / (Fintype.card P : ℝ) := by
  calc
    _ ≤ ∑ y : Y with p y = i, ν.prob y / τ := by
      unfold FinDist.map condPredDist
      dsimp only
      apply Finset.sum_le_sum
      intro y _
      split_ifs
      · exact div_le_div_of_nonneg_left (ν.nonneg y) ht hd
      · exact div_nonneg (ν.nonneg y) ht.le
    _ = _ := by
      rw [← Finset.sum_div]
      change (ν.map p).prob i / τ = _
      rw [hu, div_right_comm]

theorem refresh_budget {C ε ζ dt dl N M e : ℝ}
    (h1 : C*ε ≤ e/4) (h2 : N*dt ≤ e/4) (h3 : M*dl ≤ e/4) (h4 : ζ ≤ e/4) :
    C*ε + N*dt + M*dl + ζ ≤ e := by linarith

omit [Fintype X] [Fintype Y] [Fintype P] [DecidableEq X] [DecidableEq Y] [DecidableEq P] [Nonempty P] in
/-- Public prefixes, evaluation points and labels for all seed variants.
Index 0 can be used for the identity variant. -/
theorem advice_rect {I R D : Type} (f : I → Y → Y) (pub : Y → P)
    (point : P → X → R) (label : R → Y → D) :
    IsRectMap (fun z : X × Y =>
      let ps := fun i => pub (f i z.2)
      let rs := fun i => point (ps i) z.1
      ((ps,rs),fun i => label (rs i) (f i z.2))) := by
  let U := fun z : X × Y => fun i => pub (f i z.2)
  have hu : IsRectMap U :=
    ⟨fun _ _ => True, fun ps y => (fun i => pub (f i y)) = ps, by simp [U]⟩
  exact isRectMap_bob (isRectMap_alice hu (fun ps x i => point (ps i) x))
    (fun v y i => label (v.2 i) (f i y))

end Erdos78CZ16

end

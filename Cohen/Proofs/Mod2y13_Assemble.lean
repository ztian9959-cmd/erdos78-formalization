module

public import Mod2y12_Advice

@[expose] public section


namespace Erdos78CZ16

variable {X Y P D B R : Type} {t j : ℕ}
    [Fintype X] [Fintype Y] [Fintype P] [Fintype D] [Fintype B] [Fintype R]
    [Nonempty P] [Nonempty D] [Nonempty B] [Nonempty R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq D]
    [DecidableEq B] [DecidableEq R]
    (p : Y → P) (W : P → X → R) (Q : R → P × D → B)
    (V : B → X → R) (G : R → Y → P × D) (f : Fin t → Y → Y)

def refreshedRun (x : X) (y : Y) (a : Fin j → Bool) :=
  cglIter2 W Q V G x y a (refreshQ p W G x y)

def fixedPair (a : Fin j → Bool) (b : Fin t → Fin j → Bool) (z : X × Y) :=
  (fun i => refreshedRun p W Q V G z.1 (f i z.2) (b i),
    refreshedRun p W Q V G z.1 z.2 a)

def livePair (A : X → Y → Fin j → Bool) (z : X × Y) :=
  fixedPair p W Q V G f (A z.1 z.2) (fun i => A z.1 (f i z.2)) z

abbrev FreshHist (P R : Type) (t : ℕ) := ((P × R) × (Fin t → P)) × (Fin t → R)

noncomputable def freshDelta (P D B R : Type) [Fintype P] [Fintype D] [Fintype B] [Fintype R]
    (t j : ℕ) (u v w e₁ e₂ e₃ e₄ : ℝ) :=
  let a := Fintype.card P
  let b := Fintype.card D
  let c := Fintype.card B
  let r := Fintype.card R
  cglRoundDelta a b c r t (Fintype.card (FreshHist P R t) *
    cglRoundHistFactor a b c r t ^ j) u v w e₁ e₂ e₃ e₄

theorem fixed_refresh_bound (μ : FinDist X) (ν : FinDist Y)
    (a : Fin j → Bool) (b : Fin t → Fin j → Bool) (hne : ∀ i, b i ≠ a)
    (k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl : ℝ)
    (hc : 0 ≤ C) (ht : 0 < dt) (hl : 0 < dl)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (h4 : 0 ≤ e₄)
    (hk : k' ≤ k)
    (hr : (2:ℝ)^(-l)/(dt*dl) ≤ 2^(-l'))
    (hx : (2:ℝ)^(-k)/(u*v) ≤ 2^(-k'))
    (hy : (2:ℝ)^(-l)/(u*v) ≤ 2^(-l'))
    (hq : (2:ℝ)/((Fintype.card (P × D):ℝ)*w) ≤ 2^(-q))
    (hW : IsStrongSeededExt W k' e₁) (hQ : IsStrongSeededExt Q q e₂)
    (hV : IsStrongSeededExt V k' e₃) (hG : IsStrongSeededExt G l' e₄)
    (hμ : μ.HasMinEntropy k) (hν : ν.HasMinEntropy l)
    (hd : ∀ i, (ν.map p).prob i ≤ C / (Fintype.card P : ℝ)) :
    gapToUniform (μ.prod ν) (fixedPair p W Q V G f a b) ≤
      3^j * ((C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄) +
        freshDelta P D B R t j u v w e₁ e₂ e₃ e₄) := by
  have hk' : μ.HasMinEntropy k' := fun x => (hμ x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hk))
  obtain ⟨hrect,hinit⟩ := refresh_bound μ ν p W G f k' l l' e₁ e₄ C dt dl
    hc hd hk' hW hν ht hl h4 hr hG
  exact cgl_iter_nm_tvd μ ν W Q V G f a b hne (refreshHist p W f) hrect
    (fun h y => G h.1.1.2 y) (fun h y i => G (h.2 i) (f i y))
    k k' l l' q u v w e₁ e₂ e₃ e₄
    (C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄)
    hμ hν hu hv hw h1 h2 h3 h4 (by positivity) hx hy hq hW hQ hV hG hinit

section
variable {Ω H A U : Type} [Fintype Ω] [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Nonempty U]

omit [Fintype H] in
theorem branch_map_eq (μ : FinDist Ω) (T : Ω → H) (h : H)
    (hp : 0 < marginalProb μ T h) (g g' : Ω → A)
    (he : ∀ z, T z = h → g z = g' z) :
    (condDist μ T h hp).map g = (condDist μ T h hp).map g' := by
  have eq : ((condDist μ T h hp).map g).prob = ((condDist μ T h hp).map g').prob := by
    funext i
    simp only [FinDist.map, Finset.sum_filter, condDist]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : T z = h
    · rw [he z hz]
    simp [hz]
  generalize (condDist μ T h hp).map g = a at *
  generalize (condDist μ T h hp).map g' = b at *
  cases a; cases b; congr

omit [Fintype H] in
theorem branch_gap_eq (μ : FinDist Ω) (T : Ω → H) (h : H)
    (hp : 0 < marginalProb μ T h) (g g' : Ω → A × U)
    (he : ∀ z, T z = h → g z = g' z) :
    gapToUniform (condDist μ T h hp) g = gapToUniform (condDist μ T h hp) g' := by
  unfold gapToUniform
  rw [branch_map_eq μ T h hp g g' he,
      branch_map_eq μ T h hp (fun z => (g z).1) (fun z => (g' z).1)
        (fun z hz => congrArg Prod.fst (he z hz))]

omit [Fintype H] [DecidableEq X] [DecidableEq Y] [Nonempty P] in
theorem branch_prefix (μ : FinDist X) (ν : FinDist Y) (T : X × Y → H)
    (h : H) (hp : 0 < marginalProb (μ.prod ν) T h)
    (ρ : FinDist X) (σ : FinDist Y) (eq : condDist (μ.prod ν) T h hp = ρ.prod σ)
    (τ : ℝ) (ht : 0 < τ) (hm : τ ≤ marginalProb (μ.prod ν) T h)
    (hu : ∀ i, (ν.map p).prob i = 1 / (Fintype.card P : ℝ)) (i : P) :
    (σ.map p).prob i ≤ (1/τ) / (Fintype.card P : ℝ) := by
  have marg (a : FinDist X) (b : FinDist Y) :
      ((a.prod b).map (fun z => p z.2)).prob i = (b.map p).prob i := by
    simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [← mul_ite_zero, ← Finset.mul_sum]
    rw [← Finset.sum_mul, a.sum_eq_one, one_mul]
  rw [← marg ρ σ, ← eq, div_right_comm, ← hu, ← marg μ ν]
  simp only [FinDist.map, condDist, Finset.sum_div]
  apply Finset.sum_le_sum
  intro z _
  split_ifs
  · exact div_le_div_of_nonneg_left ((μ.prod ν).nonneg z) ht hm
  · exact div_nonneg ((μ.prod ν).nonneg z) ht.le

end


theorem live_refresh_bound {H : Type} [Fintype H] [DecidableEq H]
    (μ : FinDist X) (ν : FinDist Y)
    (A : X → Y → Fin j → Bool) (T : X × Y → H) (hrT : IsRectMap T)
    (a : H → Fin j → Bool) (b : H → Fin t → Fin j → Bool)
    (ha : ∀ z : X × Y, A z.1 z.2 = a (T z))
    (hb : ∀ (z : X × Y) i, A z.1 (f i z.2) = b (T z) i)
    (k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl : ℝ)
    (hc : 0 ≤ C) (ht : 0 < dt) (hl : 0 < dl)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (h4 : 0 ≤ e₄)
    (hk : k' ≤ k)
    (hr : (2:ℝ)^(-l)/(dt*dl) ≤ 2^(-l'))
    (hx : (2:ℝ)^(-k)/(u*v) ≤ 2^(-k'))
    (hy : (2:ℝ)^(-l)/(u*v) ≤ 2^(-l'))
    (hq : (2:ℝ)/((Fintype.card (P × D):ℝ)*w) ≤ 2^(-q))
    (hW : IsStrongSeededExt W k' e₁) (hQ : IsStrongSeededExt Q q e₂)
    (hV : IsStrongSeededExt V k' e₃) (hG : IsStrongSeededExt G l' e₄)
    (K L τ prec : ℝ) (hτ : 0 < τ) (hC : C = 1/τ)
    (hμ : μ.HasMinEntropy K) (hν : ν.HasMinEntropy L)
    (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-k)) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-l))
    (hp : ∀ i, (ν.map p).prob i = 1 / (Fintype.card P : ℝ))
    (hinit : C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄ ≤ (2:ℝ)^(-prec))
    (hstep : freshDelta P D B R t j u v w e₁ e₂ e₃ e₄ ≤ 7*(2:ℝ)^(-prec)) :
    gapToUniform (μ.prod ν) (livePair p W Q V G f A) ≤
      (2:ℝ)^(-(prec-3-2*j)) + ((μ.prod ν).event
        (fun z => ∃ i, A z.1 (f i z.2) = A z.1 z.2) + Fintype.card H * τ) := by
  let Bad := fun h => ∃ i, b h i = a h
  have he : ((μ.prod ν).map T).event Bad =
      (μ.prod ν).event (fun z => ∃ i, A z.1 (f i z.2) = A z.1 z.2) := by
    rw [FinDist.event_map]
    unfold FinDist.event
    congr 1
    ext z
    simp only [Finset.mem_filter, Bad, ha z, hb z]
  rw [← he]
  refine iter_bad_outside _ _ _ _ j prec _ (bad_or_rare (μ.prod ν) T Bad τ hτ) ?_
  intro h hh hn
  obtain ⟨hgood,hm⟩ := not_or.mp hn
  have hmass := le_of_not_gt hm
  obtain ⟨ρ,σ,hρ,hσ,eq⟩ := rect_entropy_branch μ ν T hrT K L k l τ hμ hν hτ hdx hdy h hmass
  have hd : ∀ i, (σ.map p).prob i ≤ C / (Fintype.card P : ℝ) := by
    rw [hC]
    exact branch_prefix p μ ν T h hh ρ σ eq τ hτ hmass hp
  have hne : ∀ i, b h i ≠ a h := fun i hi => hgood ⟨i,hi⟩
  have same : ∀ z, T z = h → livePair p W Q V G f A z =
      fixedPair p W Q V G f (a h) (b h) z := by
    intro z hz
    unfold livePair
    rw [ha z, show (fun i => A z.1 (f i z.2)) = b (T z) from funext (hb z), hz]
  rw [branch_gap_eq _ _ _ hh _ _ same, eq]
  exact ⟨_,_,hinit,hstep,fixed_refresh_bound p W Q V G f ρ σ (a h) (b h) hne
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hw h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG hρ hσ hd⟩


abbrev AdviceHist (U F : Type) (t : ℕ) :=
  ((Option (Fin t) → U) × (Option (Fin t) → F)) × (Option (Fin t) → F)

theorem point_refresh_bound {U F : Type} [Fintype U] [DecidableEq U]
    [Field F] [Fintype F] [DecidableEq F] [Nonempty Y] {d : ℕ}
    (μ : FinDist X) (pub : Y → U) (point : U → X → F)
    (enc : Y → Fin (d+1) → F) (hi : Function.Injective enc)
    (code : U × F → Fin j → Bool) (hcode : Function.Injective code)
    (hne : ∀ i y, f i y ≠ y)
    (k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl : ℝ)
    (hc : 0 ≤ C) (ht : 0 < dt) (hl : 0 < dl)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (h4 : 0 ≤ e₄)
    (hk : k' ≤ k)
    (hr : (2:ℝ)^(-l)/(dt*dl) ≤ 2^(-l'))
    (hx : (2:ℝ)^(-k)/(u*v) ≤ 2^(-k'))
    (hy : (2:ℝ)^(-l)/(u*v) ≤ 2^(-l'))
    (hq : (2:ℝ)/((Fintype.card (P × D):ℝ)*w) ≤ 2^(-q))
    (hW : IsStrongSeededExt W k' e₁) (hQ : IsStrongSeededExt Q q e₂)
    (hV : IsStrongSeededExt V k' e₃) (hG : IsStrongSeededExt G l' e₄)

    (K L τ prec : ℝ) (hτ : 0 < τ) (hC : C = 1/τ)
    (hμ : μ.HasMinEntropy K) (hν : (FinDist.univUniform (α := Y)).HasMinEntropy L)
    (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-k)) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-l))
    (hp : ∀ i, ((FinDist.univUniform (α := Y)).map p).prob i = 1 / (Fintype.card P : ℝ))
    (hinit : C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄ ≤ (2:ℝ)^(-prec))
    (hstep : freshDelta P D B R t j u v w e₁ e₂ e₃ e₄ ≤ 7*(2:ℝ)^(-prec))
    (e : ℝ) (hpoint : IsStrongSeededExt (fun y => point (pub y)) K e) :
    gapToUniform (μ.prod FinDist.univUniform)
      (livePair p W Q V G f (fun x y => code (pointAdvice pub point enc x y))) ≤
      (2:ℝ)^(-(prec-3-2*j)) + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) := by
  let fs : Option (Fin t) → Y → Y := fun i => Option.elim i id f
  let T := fun z : X × Y =>
    let ps := fun i => pub (fs i z.2)
    let rs := fun i => point (ps i) z.1
    ((ps,rs),fun i => fieldPolyEval (enc (fs i z.2)) (rs i))
  have hrT : IsRectMap T := advice_rect fs pub point (fun r y => fieldPolyEval (enc y) r)
  let read := fun (h : AdviceHist U F t) i => code (h.1.1 i,h.2 i)
  have hh := live_refresh_bound p W Q V G f μ FinDist.univUniform
    (fun x y => code (pointAdvice pub point enc x y)) T hrT
    (fun h => read h none) (fun h i => read h (some i)) (fun _ => rfl) (fun _ _ => rfl)
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hw h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep
  refine hh.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  refine le_trans (FinDist.event_mono _ ?_) (advice_average μ pub point enc hi f hne K e hμ hpoint)
  rintro z ⟨i,hi'⟩
  exact ⟨i,hcode hi'⟩


theorem short_point_full {Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (k l d : ℕ) (h : 2*3^l ≤ 2*3^k) (K : ℝ) :
    IsStrongSeededExt (fun y : Z × PublicTriple k => shortPoint k l d h y.2) K
      ((1/2:ℝ) * Real.sqrt ((2:ℝ)^(2*3^l) *
        ((2:ℝ)^(-K) + (d:ℝ)/(2:ℝ)^(2*3^k)))) :=
  strong_pad Z (point_generator k l d h K)

theorem code_exists (i : ℕ) :
    Nonempty ((PublicTriple (i+1) × BinField i) ↪ (Fin (2*3^(i+8)/256) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [PublicTriple, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, binField_card, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := advice_fits i
  omega

theorem fresh_history_card (P R : Type) [Fintype P] [Fintype R] (t : ℕ) :
    Fintype.card (FreshHist P R t) = (Fintype.card P * Fintype.card R)^(t+1) := by
  simp only [FreshHist, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ, mul_pow]
  ring

theorem advice_history_card (U F : Type) [Fintype U] [Fintype F] (t : ℕ) :
    Fintype.card (AdviceHist U F t) =
      (Fintype.card U * Fintype.card F * Fintype.card F)^(t+1) := by
  simp only [AdviceHist, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_option, mul_pow]

end Erdos78CZ16

end

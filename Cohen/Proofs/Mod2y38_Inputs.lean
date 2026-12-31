module

public import Mod2y37_Tau

@[expose] public section

namespace Erdos78CZ16

theorem uniform_prefix38 {Y P : Type} [Fintype Y] [Fintype P] [Nonempty Y]
    [Nonempty P] [DecidableEq P] (a b : ℕ) (ha : a ≤ b)
    (hy : Fintype.card Y = 2^b) (hp : Fintype.card P = 2^a) :
    ∃ p : Y → P, ∀ i, ((FinDist.univUniform (α := Y)).map p).prob i =
      1/(Fintype.card P:ℝ) := by
  let D := Fin (2^(b-a))
  have : Nonempty D := ⟨⟨0,by positivity⟩⟩
  let e : Y ≃ P × D := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,hy,hp,Fintype.card_fin,← pow_add,Nat.add_sub_of_le ha])
  have h := congrArg (fun ν : FinDist (P × D) => ν.map Prod.fst)
    (map_univUniform_equiv e)
  rw [finDist_map_comp] at h
  refine ⟨fun y => (e y).1,fun i => ?_⟩
  rw [show (FinDist.univUniform (α := Y)).map (fun y => (e y).1) = _ from h]
  simp only [FinDist.map,FinDist.univUniform,Finset.sum_filter,Fintype.sum_prod_type,
    Fintype.card_prod]
  simp


theorem point_inputs38 {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (hy : Fintype.card Y = 2^((outerN (i+8))^40)) :
    let n := outerN (i+8)
    ∃ (pub : Y → PublicTriple (i+1)) (point : PublicTriple (i+1) → X → BinField i)
      (_enc : Y ↪ (Fin (n^40+1) → BinField i))
      (_code : PublicTriple (i+1) × BinField i ↪ (Fin (n/256) → Bool)),
      IsStrongSeededExt (fun y => point (pub y)) ((n^40:ℕ):ℝ)
        ((1/(2:ℝ)^(n/32768))/4) := by
  intro n
  have hn : 0 < n := by unfold n outerN; positivity
  have ht : 2*3^(i+1)+(2*3^(i+1)+2*3^(i+1)) ≤ n^40 := by
    apply le_trans _ ((pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (by decide : 1 ≤ 40)))
    unfold n outerN
    rw [pow_add,pow_add]
    omega
  let D := Fin (2^(n^40-(2*3^(i+1)+(2*3^(i+1)+2*3^(i+1)))))
  have : Nonempty D := ⟨⟨0,by positivity⟩⟩
  let s : Y ≃ D × PublicTriple (i+1) := Fintype.equivOfCardEq (by
    simp only [D,PublicTriple,Fintype.card_prod,Fintype.card_fin,binField_card,← pow_add]
    rw [Nat.sub_add_cancel ht]; exact hy)
  have hw : 2*3^(i+1) ∣ wideField (i+8)*2^(outerDx (i+8)) :=
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega : i+1 ≤ 7*(i+8)))) _
  obtain ⟨d,hd⟩ := hw
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    intro h; rw [h,mul_zero] at hd
    exact (by unfold wideField; positivity : 0 < wideField (i+8)*2^(outerDx (i+8))).ne' hd)
  let x : X ≃ (Fin (d-1+1) → BinField (i+1)) := Fintype.equivOfCardEq (by
    rw [hx,hd,Fintype.card_fun,Fintype.card_fin,binField_card,← pow_mul,Nat.sub_add_cancel hd0])
  have hle : 2*3^i ≤ 2*3^(i+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hdeg : d-1 ≤ wideField (i+8)*2^(outerDx (i+8)) := by
    rw [hd]; exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨enc⟩ : Nonempty (Y ↪ (Fin (n^40+1) → BinField i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [hy,Fintype.card_fun,Fintype.card_fin,binField_card,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨code⟩ := code_exists i
  refine ⟨fun y => (s y).2,fun u z => shortPoint (i+1) i (d-1) hle u (x z),enc,code,?_⟩
  intro μ hμ
  exact (strong_relabel s x (Equiv.refl _) (short_point_full (Z := D)
    (i+1) i (d-1) hle ((n^40:ℕ):ℝ)) μ hμ).trans (native_point_cost i (d-1) hi hdeg)


set_option maxHeartbeats 1200000 in
theorem inner_output38 {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    [Nonempty Y] [Nonempty R] [DecidableEq X] [DecidableEq Y] [DecidableEq R]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (hy : Fintype.card Y = 2^((outerN (i+8))^40))
    (hR : Fintype.card R = 2^seedWidth (outerN (i+8))) :
    let n := outerN (i+8)
    ∃ out : X → Y → R, ∀ μ : FinDist X, μ.HasMinEntropy ((n^40:ℕ):ℝ) →
      ∀ f : Fin n → Y → Y, (∀ i y, f i y ≠ y) →
      gapToUniform (μ.prod FinDist.univUniform)
        (fun z => ((z.2, fun i => out z.1 (f i z.2)),out z.1 z.2)) ≤
          1/(2:ℝ)^(n/32768) := by
  intro n
  let a := seedWidth (wideField (i+8))
  let r := seedWidth n
  let P := Fin (2^a)
  let D := Fin (2^(n^32-a))
  have : Nonempty P := ⟨⟨0,by positivity⟩⟩
  have : Nonempty D := ⟨⟨0,by positivity⟩⟩
  have hP : Fintype.card P = 2^a := Fintype.card_fin _
  have hD : Fintype.card D = 2^(n^32-a) := Fintype.card_fin _
  have hn : 2^33 ≤ n := inner_large _ hi
  have ha' : a ≤ n^32 := (inner_spaces _ hi).1
  have ha : a ≤ 16*n^28 := (inner_seed_sizes (i+8)).1
  have hl : 4*n^2 ≤ r := (inner_seed_sizes (i+8)).2.1
  have hr : r ≤ 16*n^4 := (inner_seed_sizes (i+8)).2.2
  have hr' := (step_width n a r hn ha hr).1
  obtain ⟨p,hp⟩ := uniform_prefix38 a (n^40)
    (ha'.trans (Nat.pow_le_pow_right (by omega) (by decide))) hy hP
  obtain ⟨pub,point,enc,code,hpoint⟩ := point_inputs38 i hi hx hy
  obtain ⟨W,Q,V,G,hW,hQ,hV,hG⟩ := four_shared_extractors _ hi hx hy hP hD hR
  refine ⟨fun x y => publicOutput p W Q V G x y (code (pointAdvice pub point enc x y)),?_⟩
  intro μ hμ f hne
  let prec := ((n/32:ℕ):ℝ)
  let E := (2:ℝ)^(-prec)
  let K := ((n^40:ℕ):ℝ)
  let k := ((n^39:ℕ):ℝ)
  let k' := ((n^38:ℕ):ℝ)
  have hk : k' ≤ k := by
    unfold k' k
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 38 ≤ 39))
  have hν : (FinDist.univUniform (α := Y)).HasMinEntropy K := by
    intro y
    change 1/(Fintype.card Y:ℝ) ≤ (2:ℝ)^(-((n^40:ℕ):ℝ))
    rw [hy,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    simp [n]
  obtain ⟨ht,hinit⟩ := tau_init P n r hn hr' prec le_rfl
  obtain ⟨hdx,hxy⟩ := tau_entropy n r hn hr' K le_rfl
  have hrefresh := tau_refresh P n a hn ha' hP prec le_rfl
  obtain ⟨w,hu,hw,hq,hstep⟩ := joint_step P D R n a r (n/256) (by omega) hn ha hr
    hP hD hR prec le_rfl
  have herr := tau_final P D R (PublicTriple (i+1)) (BinField i) n a r (n^40) (2*3^i)
    hn ha hr hl hP hD hR (binField_card i) le_rfl
    (by unfold n outerN; rw [pow_add]; omega) code _ le_rfl
  exact (point_public_bound p W Q V G f μ pub point enc enc.injective code code.injective hne
    k k k' k' ((n^10:ℕ):ℝ) (smooth35 n) (smooth35 n) w
    (bitError r (n/10+r*n+2)) (bitError r (n/10)) (bitError r (n/10)) (bitError (n^32) (n/10))
    (1/tau37 n r) (E/4/Fintype.card P) (E/4/Fintype.card (Fin n → P))
    (by positivity) (by unfold E; positivity) (by unfold E; positivity) hu hu hw
    (by unfold bitError; positivity) (by unfold bitError; positivity)
    (by unfold bitError; positivity) (by unfold bitError; positivity)
    hk hrefresh hxy hxy hq hW hQ hV hG K K (tau37 n r) prec ht rfl hμ hν hdx hdx hp hinit
    (hstep.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) _ hpoint).trans herr


theorem inner_rows38 {X Y : Type} [Fintype X] [Fintype Y]
    [Nontrivial Y] [DecidableEq X] [DecidableEq Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (hy : Fintype.card Y = 2^((outerN (i+8))^40)) :
    let n := outerN (i+8)
    let β := 1/(2:ℝ)^(n/65536)
    ∃ row : X → Y → Bool, ∀ μ : FinDist X, μ.HasMinEntropy ((n^40:ℕ):ℝ) →
      ∃ Bad : Finset Y, (Bad.card:ℝ)/Fintype.card Y ≤ β ∧
        ∀ (M : ℕ) (s : Fin M → Y) (G : Finset (Fin M)), Set.InjOn s (G : Set (Fin M)) →
        (∀ j ∈ G, s j ∉ Bad) →
        ∀ I : Finset (Fin M), I ⊆ G → I.card ≤ n+1 →
        ((μ.map (fun x j => row x (s j))).restrict I).tvd FinDist.univUniform ≤
          ((n+1:ℕ):ℝ)*β := by
  intro n β
  let r := seedWidth n
  have hn : 2^33 ≤ n := inner_large _ hi
  have hr : 4*n^2 ≤ r := (inner_seed_sizes (i+8)).2.1
  have hr0 : 1 ≤ r := by
    have h : 0 < n := by omega
    have : 0 < n^2 := by positivity
    omega
  let D := Fin (2^(r-1))
  have : Nonempty D := ⟨⟨0,by positivity⟩⟩
  have hR : Fintype.card (Bool × D) = 2^r := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,← pow_succ',Nat.sub_add_cancel hr0]
  obtain ⟨out,hout⟩ := inner_output38 i hi hx hy hR
  refine ⟨fun x y => (out x y).1,?_⟩
  intro μ hμ
  obtain ⟨Bad,hb,hg⟩ := good_seed_bits μ out Prod.fst (balanced_bit (Equiv.refl _))
    n _ β (by unfold β; positivity) (hout μ hμ)
  refine ⟨Bad,hb.trans (outer_density n _ le_rfl),?_⟩
  intro M s G hinj havoid
  exact good_rows_restrict μ (fun x y => (out x y).1) s G hinj β
    (by unfold β; positivity) (fun j hj => hg _ (havoid j hj))

end Erdos78CZ16

end

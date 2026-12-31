module

public import Mod2y31_SharedSpaces
public import AG_SmallBadSamplers

@[expose] public section


namespace Erdos78CZ16

theorem sparse_cost (L W b Δ : ℕ) (h : Δ+2*L+1 ≤ b) :
    (1/(2:ℝ)^b) * ((2:ℝ)^W * (2:ℝ)^(-((W:ℝ)-Δ))) ≤
      1/(2*((2^L*2^L : ℕ):ℝ)) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have he : (2:ℝ)^W * (2:ℝ)^(-((W:ℝ)-Δ)) = (2:ℝ)^Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp, ← Real.rpow_natCast (2:ℝ) Δ]
    congr 1
    ring
  rw [he, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  push_cast
  rw [← pow_add, mul_comm 2, ← pow_succ, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem condenser_rows {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (L W b Δ q : ℕ) (h : Δ+2*L+1 ≤ b) (hc : Fintype.card Y = 2^W)
    (S : Finset Z) (hs : S.Nonempty) (samp : Z → Fin (2^L*2^L) → Y)
    (hi : ∀ y ∈ S, Function.Injective (samp y))
    (hcond : ∃ ρ : FinDist Y, ρ.HasMinEntropy ((W:ℝ)-Δ) ∧
      (((FinDist.univUniform (α := Fin (2^L*2^L))).prod (FinDist.uniform S hs)).map
        (fun z => samp z.2 z.1)).tvd ρ ≤ (q:ℝ)/((2^L*2^L:ℕ):ℝ))
    (Bad : Finset Y) (hd : (Bad.card:ℝ)/Fintype.card Y ≤ 1/(2:ℝ)^b) :
    ∃ y ∈ S, ∃ I : Finset (Fin (2^L*2^L)), 2^L*2^L-q ≤ I.card ∧
      Set.InjOn (samp y) (I : Set (Fin (2^L*2^L))) ∧ ∀ j ∈ I, samp y j ∉ Bad := by
  let : NeZero (2^L*2^L : ℕ) := ⟨by positivity⟩
  refine condenser_small_bad_sample_exists S hs samp hi ((W:ℝ)-Δ) _ _ hcond ?_ Bad hd
  apply tagged_error_cutoff _ _ (by positivity) _ _ _ le_rfl
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  exact sparse_cost L W b Δ h



variable {X Y P D B R : Type} {t j : ℕ}
    [Fintype X] [Fintype Y] [Fintype P] [Fintype D] [Fintype B] [Fintype R]
    [Nonempty P] [Nonempty D] [Nonempty B] [Nonempty R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq D]
    [DecidableEq B] [DecidableEq R]
    (p : Y → P) (W : P → X → R) (Q : R → P × D → B)
    (V : B → X → R) (G : R → Y → P × D)

open Finset
theorem condenser_point_affine {U F : Type} [Fintype U] [DecidableEq U]
    [Field F] [Fintype F] [DecidableEq F] [Nontrivial Y] {d : ℕ}
    (A : Finset X) (hA : A.Nonempty) (pub : Y → U) (point : U → X → F)
    (enc : Y → Fin (d+1) → F) (hi : Function.Injective enc)
    (code : U × F → Fin j → Bool) (hcode : Function.Injective code)
    (k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl : ℝ)
    (hc : 0 ≤ C) (ht : 0 < dt) (hl : 0 < dl)
    (hu : 0 < u) (hv : 0 < v) (hwName : 0 < w)
    (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (h4 : 0 ≤ e₄)
    (hk : k' ≤ k)
    (hr : (2:ℝ)^(-l)/(dt*dl) ≤ 2^(-l'))
    (hx : (2:ℝ)^(-k)/(u*v) ≤ 2^(-k'))
    (hy : (2:ℝ)^(-l)/(u*v) ≤ 2^(-l'))
    (hq : (2:ℝ)/((Fintype.card (P × D):ℝ)*w) ≤ 2^(-q))
    (hW : IsStrongSeededExt W k' e₁) (hQ : IsStrongSeededExt Q q e₂)
    (hV : IsStrongSeededExt V k' e₃) (hG : IsStrongSeededExt G l' e₄)

    (K L τ prec : ℝ) (hτ : 0 < τ) (hC : C = 1/τ)
    (hμ : (FinDist.uniform A hA).HasMinEntropy K) (hν : (FinDist.univUniform (α := Y)).HasMinEntropy L)
    (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-k)) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-l))
    (hp : ∀ i, ((FinDist.univUniform (α := Y)).map p).prob i = 1 / (Fintype.card P : ℝ))
    (hinit : C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄ ≤ (2:ℝ)^(-prec))
    (hstep : freshDelta P D B R t j u v w e₁ e₂ e₃ e₄ ≤ 7*(2:ℝ)^(-prec))
    (e : ℝ) (hpoint : IsStrongSeededExt (fun y => point (pub y)) K e)
    (a i : ℕ) (ha : 46 ≤ a) (hiL : 2*3^i = outerL a) (htn : t = outerN a) {Z : Type} [Fintype Z] [DecidableEq Z] (S : Finset Z) (samp : Z → Fin (2^(2*3^i)*2^(2*3^i)) → Y)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (ε : ℝ) (herrBits : ε ≤ 1/(2:ℝ)^(t/32768))
    (herr : (2:ℝ)^(-(prec-3-2*j)) + finishCost P D B R t j u v e₁ + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) ≤ ε)
    (hS : S.Nonempty) (hsinj : ∀ y ∈ S, Function.Injective (samp y))
    (Δ : ℕ) (hgap : Δ + 2*(outerL a) + 1 ≤ t/65536) (hycard : Fintype.card Y = 2^(t^40))
    (hcond : ∃ ρ : FinDist Y, ρ.HasMinEntropy (((t^40:ℕ):ℝ)-Δ) ∧
      (((FinDist.univUniform (α := Fin (2^(2*3^i)*2^(2*3^i)))).prod (FinDist.uniform S hS)).map
        (fun z => samp z.2 z.1)).tvd ρ ≤ ((2^((outerL a-1)/2):ℕ):ℝ)/((2^(2*3^i)*2^(2*3^i):ℕ):ℝ))
    : ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ S,
      depth3ResilientBool (affinePartClause i (tribeWidth (outerL a)) (2^(2*3^i)) le_rfl)
        (fun r => bit (publicOutput p W Q V G x (samp y r)
          (code (pointAdvice pub point enc x (samp y r))))) = b := by
  exact scaled_point_affine p W Q V G A hA pub point enc hi code hcode
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hwName h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep e hpoint
    a i ha hiL htn S samp bit hbit ε herrBits herr
    (condenser_rows (2*3^i) _ _ Δ _ (by rw [hiL]; exact hgap) hycard S hS samp hsinj hcond)

end Erdos78CZ16

end

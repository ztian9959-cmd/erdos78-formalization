module

public import Mod2y22_AffineCost

@[expose] public section


namespace Erdos78CZ16

variable {X Y P D B R : Type} {t j : ℕ}
    [Fintype X] [Fintype Y] [Fintype P] [Fintype D] [Fintype B] [Fintype R]
    [Nonempty P] [Nonempty D] [Nonempty B] [Nonempty R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq D]
    [DecidableEq B] [DecidableEq R]
    (p : Y → P) (W : P → X → R) (Q : R → P × D → B)
    (V : B → X → R) (G : R → Y → P × D)

open Finset
theorem point_affine {U F : Type} [Fintype U] [DecidableEq U]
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
    (i N : ℕ) (hN : N ≤ 2^(2*3^i)) {Z : Type} (S : Finset Z) (samp : Z → Fin (2^(2*3^i)*2^(2*3^i)) → Y)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (width s₀ bad : ℕ) (θ ε : ℝ) (hθ : 0 < θ)
    (herr : (2:ℝ)^(-(prec-3-2*j)) + finishCost P D B R t j u v e₁ + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) ≤ ε)
    (sample : ∀ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / θ →
      ∃ y ∈ S, ∃ I : Finset (Fin (2^(2*3^i)*2^(2*3^i))), (2^(2*3^i)*2^(2*3^i)) - bad ≤ I.card ∧
        Set.InjOn (samp y) (I : Set (Fin (2^(2*3^i)*2^(2*3^i)))) ∧ ∀ j ∈ I, samp y j ∉ Bad)
    (heven : Even s₀) (hw : 0 < width) (hle : width ≤ 2^(2*3^i)) (hb : bad^2 < N)
    (horder : (s₀+1)*width ≤ t+1)
    (budget : TribesBudget N (2^(2*3^i)*(2^(2*3^i)/width)) bad width (s₀+1)
      (((t+1:ℕ):ℝ)*θ)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ S,
      depth3ResilientBool (affinePartClause i width N hN)
        (fun r => bit (publicOutput p W Q V G x (samp y r)
          (code (pointAdvice pub point enc x (samp y r))))) = b := by
  obtain ⟨lo,hi'⟩ := affine_costs i width N bad (s₀+1) hN hw hle hb
    (((t+1:ℕ):ℝ)*θ) (by positivity) budget
  exact point_depth3 p W Q V G A hA pub point enc hi code hcode
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hwName h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep e hpoint
    S samp bit hbit (affinePartClause i width N hN) width s₀ bad θ ε hθ herr sample heven
    (fun r b => (affinePartClause_card i width N hN hw hle r b).le) horder lo hi'

end Erdos78CZ16

end

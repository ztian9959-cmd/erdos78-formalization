module

public import Mod2y19_Depth3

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
theorem point_depth3 {U F : Type} [Fintype U] [DecidableEq U]
    [Field F] [Fintype F] [DecidableEq F] [Nontrivial Y] {d : ℕ}
    (A : Finset X) (hA : A.Nonempty) (pub : Y → U) (point : U → X → F)
    (enc : Y → Fin (d+1) → F) (hi : Function.Injective enc)
    (code : U × F → Fin j → Bool) (hcode : Function.Injective code)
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
    (hμ : (FinDist.uniform A hA).HasMinEntropy K) (hν : (FinDist.univUniform (α := Y)).HasMinEntropy L)
    (hdx : (2:ℝ)^(-K)/τ ≤ 2^(-k)) (hdy : (2:ℝ)^(-L)/τ ≤ 2^(-l))
    (hp : ∀ i, ((FinDist.univUniform (α := Y)).map p).prob i = 1 / (Fintype.card P : ℝ))
    (hinit : C*e₁ + Fintype.card P * dt + Fintype.card (Fin t → P) * dl + e₄ ≤ (2:ℝ)^(-prec))
    (hstep : freshDelta P D B R t j u v w e₁ e₂ e₃ e₄ ≤ 7*(2:ℝ)^(-prec))
    (e : ℝ) (hpoint : IsStrongSeededExt (fun y => point (pub y)) K e)
    {M N B_cl : ℕ} {Z : Type} (S : Finset Z) (samp : Z → Fin M → Y)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (cl : Fin N → Fin B_cl → Finset (Fin M)) (width s₀ bad : ℕ) (θ ε : ℝ) (hθ : 0 < θ)
    (herr : (2:ℝ)^(-(prec-3-2*j)) + finishCost P D B R t j u v e₁ + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) ≤ ε)
    (sample : ∀ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ ε / θ →
      ∃ y ∈ S, ∃ I : Finset (Fin M), M - bad ≤ I.card ∧
        Set.InjOn (samp y) (I : Set (Fin M)) ∧ ∀ j ∈ I, samp y j ∉ Bad)
    (heven : Even s₀) (hwidth : ∀ r b, (cl r b).card ≤ width)
    (horder : (s₀+1)*width ≤ t+1)
    (hlow : ∀ I : Finset (Fin M), M - bad ≤ I.card → ∑ r : Fin N,
      (let Good := Finset.univ.filter (fun b : Fin B_cl => cl r b ⊆ I)
       (1 - (FinDist.univUniform (α := Fin M → Bool)).event (fun z => ∃ b ∈ Good, clauseTrue (cl r) b z)) +
       (∑ T ∈ Good.powersetCard (s₀ + 1), (1 : ℝ) / (2 : ℝ) ^ (T.biUnion (cl r)).card) +
       ((t+1:ℕ):ℝ)*θ * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose Good.card j : ℝ)) < 1)
    (hhigh : ∀ I : Finset (Fin M), M - bad ≤ I.card → ∃ r : Fin N,
      let cl' : Fin B_cl → Finset (Fin M) := fun b => cl r b ∩ I
      (∑ T ∈ (Finset.univ : Finset (Fin B_cl)).powersetCard (s₀ + 1),
          (1 : ℝ) / (2 : ℝ) ^ (T.biUnion cl').card) +
      ((t+1:ℕ):ℝ)*θ * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose B_cl j : ℝ) <
      1 - (FinDist.univUniform (α := Fin M → Bool)).event
        (fun z => ∃ b ∈ (Finset.univ : Finset (Fin B_cl)), clauseTrue cl' b z)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ S,
      depth3ResilientBool cl (fun r => bit (publicOutput p W Q V G x (samp y r) (code (pointAdvice pub point enc x (samp y r))))) = b := by
  refine public_depth3 A hA S samp
    (fun x y => publicOutput p W Q V G x y (code (pointAdvice pub point enc x y)))
    bit hbit cl width s₀ t bad ε θ hθ ?_ sample heven hwidth horder hlow hhigh
  intro f hne
  exact (point_public_bound p W Q V G f (FinDist.uniform A hA) pub point enc hi code hcode hne
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hw h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep e hpoint).trans herr

end Erdos78CZ16

end

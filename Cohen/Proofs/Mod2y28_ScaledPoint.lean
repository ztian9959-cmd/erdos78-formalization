module

public import Mod2y27_OuterScale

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
theorem scaled_point_affine {U F : Type} [Fintype U] [DecidableEq U]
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
    (a i : ℕ) (ha : 46 ≤ a) (hiL : 2*3^i = outerL a) (htn : t = outerN a) {Z : Type} (S : Finset Z) (samp : Z → Fin (2^(2*3^i)*2^(2*3^i)) → Y)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (ε : ℝ) (herrBits : ε ≤ 1/(2:ℝ)^(t/32768))
    (herr : (2:ℝ)^(-(prec-3-2*j)) + finishCost P D B R t j u v e₁ + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) ≤ ε)
    (sample : ∀ Bad : Finset Y, (Bad.card : ℝ) / Fintype.card Y ≤ 1/(2:ℝ)^(t/65536) →
      ∃ y ∈ S, ∃ I : Finset (Fin (2^(2*3^i)*2^(2*3^i))), (2^(2*3^i)*2^(2*3^i)) - 2^((outerL a-1)/2) ≤ I.card ∧
        Set.InjOn (samp y) (I : Set (Fin (2^(2*3^i)*2^(2*3^i)))) ∧ ∀ j ∈ I, samp y j ∉ Bad)
    : ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ S,
      depth3ResilientBool (affinePartClause i (tribeWidth (outerL a)) (2^(2*3^i)) le_rfl)
        (fun r => bit (publicOutput p W Q V G x (samp y r)
          (code (pointAdvice pub point enc x (samp y r))))) = b := by
  have hL : 16 ≤ outerL a := le_trans (by decide) (outer_basic a ha).1
  have hw := tribe_width_range (outerL a) hL
  have hcut := tribe_cut_bounds (outerL a) hL
  refine point_affine p W Q V G A hA pub point enc hi code hcode
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hwName h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep e hpoint
    i _ le_rfl S samp bit hbit _ (tribeCut (outerL a)) (2^((outerL a-1)/2))
    (1/(2:ℝ)^(t/65536)) ε (by positivity) herr ?_ hcut.1 ?_ ?_ ?_ ?_ ?_
  · exact fun Bad hd => sample Bad (hd.trans (outer_density t ε herrBits))
  · exact lt_of_lt_of_le (by omega : 0 < outerL a+1) hw.1
  · rw [hiL]; exact hw.2.2
  · rw [hiL]; exact bad_square_all _ (by omega)
  · rw [htn]; exact outer_order a ha
  · rw [htn,hiL]; exact outer_tribes a ha

end Erdos78CZ16

end

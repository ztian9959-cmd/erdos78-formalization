module

public import Mod2y24_Dyadic
public import AG_AffineBridge

@[expose] public section


namespace Erdos78CZ16

/-- Repackage the tagged sampler into the existing seed type without extra bits. -/
theorem tagged_sample_equiv {M : ℕ} [NeZero M] {Z U Y : Type}
    [Fintype Z] [DecidableEq Z] [Fintype U] [Nonempty U] [DecidableEq U]
    [Fintype Y] [DecidableEq Y] (S : Finset Z) (hS : S.Nonempty)
    (Ext : Fin M → Z → U) (pack : Fin M × U ≃ Y) (β δ : ℝ) (q : ℕ)
    (he : FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform ≤ δ)
    (hc : (M:ℝ)*(β+δ) < (q:ℝ)+1)
    (Bad : Finset Y) (hd : (Bad.card:ℝ) / Fintype.card Y ≤ β) :
    ∃ y ∈ S, ∃ I : Finset (Fin M), M-q ≤ I.card ∧
      Set.InjOn (fun r => pack (r,Ext r y)) (I : Set (Fin M)) ∧
      ∀ r ∈ I, pack (r,Ext r y) ∉ Bad := by
  let A := Bad.image pack.symm
  have ha : (A.card:ℝ) / Fintype.card (Fin M × U) ≤ β := by
    unfold A
    rw [Finset.card_image_of_injective _ pack.symm.injective, Fintype.card_congr pack]
    exact hd
  obtain ⟨y,hy,I,havoid,hi,hsize⟩ :=
    strongExt_tagged_good_y_exists S hS Ext A β δ q he ha hc
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hsize
  refine ⟨y,hy,I,by omega,fun i h j h' heq => hi h h' (pack.injective heq),?_⟩
  intro r hr hb
  exact havoid r hr (Finset.mem_image.mpr ⟨_,hb,pack.symm_apply_apply _⟩)



variable {X Y P D B R : Type} {t j : ℕ}
    [Fintype X] [Fintype Y] [Fintype P] [Fintype D] [Fintype B] [Fintype R]
    [Nonempty P] [Nonempty D] [Nonempty B] [Nonempty R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq P] [DecidableEq D]
    [DecidableEq B] [DecidableEq R]
    (p : Y → P) (W : P → X → R) (Q : R → P × D → B)
    (V : B → X → R) (G : R → Y → P × D)

open Finset
theorem tagged_point_affine {U F : Type} [Fintype U] [DecidableEq U]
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
    (i N : ℕ) (hN : N ≤ 2^(2*3^i)) {Z : Type} (S : Finset Z) [Fintype Z] [DecidableEq Z] (hS : S.Nonempty)
    {Payload : Type} [Fintype Payload] [Nonempty Payload] [DecidableEq Payload]
    (Ext : Fin (2^(2*3^i)*2^(2*3^i)) → Z → Payload) (pack : Fin (2^(2*3^i)*2^(2*3^i)) × Payload ≃ Y)
    (bit : R → Bool) (hbit : (FinDist.univUniform (α := R)).map bit = FinDist.univUniform)
    (width s₀ bad : ℕ) (θ ε : ℝ) (hθ : 0 < θ)
    (herr : (2:ℝ)^(-(prec-3-2*j)) + finishCost P D B R t j u v e₁ + (((t*d:ℕ):ℝ)/Fintype.card F + e +
        Fintype.card (AdviceHist U F t) * τ) ≤ ε)
    (δ : ℝ)
    (hExt : FinDist.tvd (strongExtDist (FinDist.uniform S hS) Ext) FinDist.univUniform ≤ δ)
    (hcount : (((2^(2*3^i)*2^(2*3^i)) : ℕ):ℝ)*(ε/θ + δ) < (bad:ℝ)+1)
    (heven : Even s₀) (hw : 0 < width) (hle : width ≤ 2^(2*3^i)) (hb : bad^2 < N)
    (horder : (s₀+1)*width ≤ t+1)
    (budget : TribesBudget N (2^(2*3^i)*(2^(2*3^i)/width)) bad width (s₀+1)
      (((t+1:ℕ):ℝ)*θ)) :
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ S,
      depth3ResilientBool (affinePartClause i width N hN)
        (fun r => bit (publicOutput p W Q V G x (pack (r,Ext r y))
          (code (pointAdvice pub point enc x (pack (r,Ext r y)))))) = b := by
  let : NeZero (2^(2*3^i)*2^(2*3^i)) := ⟨by positivity⟩
  exact point_affine p W Q V G A hA pub point enc hi code hcode
    k l k' l' q u v w e₁ e₂ e₃ e₄ C dt dl hc ht hl hu hv hwName h1 h2 h3 h4
    hk hr hx hy hq hW hQ hV hG K L τ prec hτ hC hμ hν hdx hdy hp hinit hstep e hpoint
    i N hN S (fun y r => pack (r,Ext r y)) bit hbit width s₀ bad θ ε hθ herr
    (tagged_sample_equiv S hS Ext pack (ε/θ) δ bad hExt hcount) heven hw hle hb horder budget


/-- The first 2L bits are available for the row index. -/
noncomputable def packRow (L K : ℕ) (h : 2*L ≤ K) :
    Fin (2^L * 2^L) × Fin (2^(K-2*L)) ≃ (Fin K → ZMod 2) :=
  finProdFinEquiv.trans ((finCongr (by
    rw [← pow_add, ← pow_add, show L+L+(K-2*L) = K by omega])).trans (natToBitsEquiv K))

theorem row_width_all (k : ℕ) :
    2*(2*3^((k-7)/3)) ≤ (2*3^k)^40 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show (k-7)/3 ≤ k by omega)
  have h1 : 0 < 3^k := by positivity
  calc
    _ ≤ (2*3^k)^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

theorem bad_square_all (L : ℕ) (hl : 0 < L) :
    (2^((L-1)/2))^2 < (2:ℕ)^L := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem tagged_error_cutoff (M q : ℕ) (hm : 0 < M) (β δ : ℝ)
    (hb : β ≤ 1/(2*(M:ℝ))) (hd : δ ≤ (q:ℝ)/M) :
    (M:ℝ)*(β+δ) < (q:ℝ)+1 := by
  have hp : (0:ℝ) < M := by positivity
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*(M:ℝ))).mp hb
  have h2 := (le_div_iff₀ hp).mp hd
  nlinarith

end Erdos78CZ16

end

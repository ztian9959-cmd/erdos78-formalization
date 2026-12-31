module

public import Mod2y40_ModSeed
public import AG_GUVTower

@[expose] public section

/-! Connect a PV tower to binary tagged RS rectangles, with explicit numeric hypotheses. -/
namespace Erdos78CZ16

set_option maxHeartbeats 1200000 in
theorem tower_rectangle41 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n₀ D m h t_hit k₀ T : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (hK_card : D * h ^ m ≤ Fintype.card (F × (Fin m → F)))
    (eTower : (Fin m → F) ≃ TowerInput k₀ T T)
    (δ_pv δ_split δ_step ε_blk : ℝ)
    (hδpv_pos : 0 < δ_pv) (hδs_pos : 0 < δ_split) (hδs_le : δ_split ≤ 1)
    (hδst_pos : 0 < δ_step) (hε : 0 ≤ ε_blk)
    (hblk : ∀ j ≤ T,
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ (3 ^ (k₀ + j)) *
          (((Fintype.card (F × (Fin m → F)) : ℝ) / (((D * h ^ m : ℕ) : ℝ) * δ_pv)) /
              (δ_split ^ T * δ_step * (2 : ℝ) ^ (2 * 3 ^ (k₀ + T))) +
            ((3 ^ (T - j) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ (k₀ + j)))) ≤ ε_blk)
    {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (p d w s₀ bad K : ℕ) [Fact p.Prime] [NeZero (w*p)]
    (hW : Nat.clog 2 (w*p) ≤ n^40)
    (hseed : Fintype.card (F × BinFieldSeed k₀) ≤ w*p)
    (hout : n^40-Nat.clog 2 (w*p) ≤ 6*3^(k₀+T+1))
    (δ : ℝ) (hδ : 2 * (((h ^ m : ℕ) : ℝ) / (2:ℝ)^K + (t_hit : ℝ) / (Fintype.card F : ℝ)) +
        δ_pv + ((T : ℝ) * δ_split + (18 * (T + 1) : ℝ) * (δ_step + ε_blk)) ≤ δ)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (heven : Even s₀) (horder : (s₀+1)*w ≤ n)
    (hcount : ((w*p:ℕ):ℝ)*(2*(1/(2:ℝ)^(n/65536))+2*δ) < (bad:ℝ)+1)
    (hbad : bad.choose (d+1) < p^d)
    (hlow_num :
      ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536))) * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) < 1)
    (hhigh_num :
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) /
          (((s₀ + 1).factorial : ℕ) : ℝ) +
        (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536))) * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) <
      Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
        (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)))) :
    ∃ color : X → (Fin n₀ → F) → Bool, ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset (Fin n₀ → F), 2^K ≤ B.card → ∀ b : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = b := by
  let toPoly : (Fin n₀ → F) → Polynomial F :=
    fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
  let pvMap : F → (Fin n₀ → F) → TowerInput k₀ T T :=
    fun s₁ x => eTower (pvEval E h m (toPoly x) s₁).2
  let compExt : (F × BinFieldSeed k₀) → (Fin n₀ → F) → BinFieldSeed (k₀ + T + 1) :=
    fun s x => guvTowerExt k₀ T T s.2 (pvMap s.1 x)
  let N := Fintype.card (F × BinFieldSeed k₀)
  let e := (Fintype.equivFin (F × BinFieldSeed k₀)).symm
  let L := n^40-Nat.clog 2 (w*p)
  obtain ⟨cut,hcut⟩ := uniform_prefix38 L _ hout (binFieldSeed_card (k₀+T+1))
    (Fintype.card_fin (2^L))
  have hc : (FinDist.univUniform (α := BinFieldSeed (k₀+T+1))).map cut =
      FinDist.univUniform := by
    generalize (FinDist.univUniform (α := BinFieldSeed (k₀+T+1))).map cut = a at *
    cases a
    congr
    funext i
    exact hcut i
  let Ext := fun (r : Fin (w*p)) x => cut (compExt (e (rowSeed40 N r.val)) x)
  have hhExt : ∀ B : Finset (Fin n₀ → F), ∀ hB : B.Nonempty, 2^K ≤ B.card →
      (strongExtDist (FinDist.uniform B hB) Ext).tvd FinDist.univUniform ≤ 2*δ := by
    intro B hB hb
    refine adapt40 _ N hseed e cut hc _ compExt δ ?_
    refine (pv_guvTower_strongExt E hE_monic hE_irred hE_deg hD hDn hh ht hK_card
      eTower B hB δ_pv δ_split δ_step ε_blk hδpv_pos hδs_pos hδs_le hδst_pos hε hblk).trans ?_
    apply le_trans _ hδ
    have hB' : (2:ℝ)^K ≤ B.card := by exact_mod_cast hb
    gcongr
  obtain ⟨row,eY,hcol⟩ := flat_rectangle40 i hi hx n hn hy p d w s₀ bad K hW Ext
    (2*δ) hhExt hw1 hdw hw heven horder hcount hbad hlow_num hhigh_num
  exact ⟨_,hcol⟩

end Erdos78CZ16

end

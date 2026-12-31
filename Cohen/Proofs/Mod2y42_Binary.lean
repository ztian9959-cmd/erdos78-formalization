module

public import Mod2y41_Tower
public import AG_GUVConcrete

@[expose] public section

/-! Concrete binary tower and RS rectangle with arithmetic hypotheses. -/
namespace Erdos78CZ16
set_option maxHeartbeats 1400000 in
theorem binary_rectangle42 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (p d w s₀ bad K : ℕ) [Fact p.Prime] [NeZero (w*p)]
    (hW : Nat.clog 2 (w*p) ≤ n^40)


    (k_F r k₀ T gap e_coll e_pv e_split e_step e_blk : ℕ)
    (hkF : k_F ≤ k₀ + T) (hgap : gap ≤ 2 * 3 ^ k_F) (hout : n^40-Nat.clog 2 (w*p) ≤ 18 * 3 ^ (k₀ + T))
    (h_ent : 2 * 3 ^ k_F + (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) * gap +
      e_pv + T * e_split + e_step + 2 * e_blk ≤ 3 ^ (k₀ + T))
    (h_deg : 2 * T + 2 * e_blk ≤ 3 ^ k₀)

    (hseed : 2^(2*3^k_F+6*3^k₀) ≤ w*p)
    (hK : (18*(T+1)*3^(k₀+T-k_F))*(2*3^k_F-gap)+e_coll ≤ K)
    (δ : ℝ) (herr : let m := 18*(T+1)*3^(k₀+T-k_F)
      2 * ((1 : ℝ) / (2 : ℝ) ^ e_coll + (1 : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k_F) +
            ((m * 3 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ gap) +
        (1 : ℝ) / (2 : ℝ) ^ e_pv + (T : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_split) +
        (18 * (T + 1) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ e_step + (1 : ℝ) / (2 : ℝ) ^ e_blk) ≤ δ)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (heven : Even s₀) (ht : (s₀+1)*w ≤ n)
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
    ∃ color : X → Fin (2^(2*3^(k_F+r))) → Bool, ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset (Fin (2^(2*3^(k_F+r)))), 2^K ≤ B.card → ∀ b : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = b := by
  let L := n^40-Nat.clog 2 (w*p)
  let N := 2^(2*3^k_F+6*3^k₀)
  let E := guvConcreteBinaryExt k_F r k₀ T gap L hkF
  let Ext := fun j : Fin (w*p) => E (rowSeed40 N j.val)
  have hExt : ∀ B : Finset (Fin (2^(2*3^(k_F+r)))), ∀ hB : B.Nonempty, 2^K ≤ B.card →
      (strongExtDist (FinDist.uniform B hB) Ext).tvd FinDist.univUniform ≤ 2*δ := by
    intro B hB hb
    apply reduce_seed40 _ N hseed _ E δ
    exact (guvConcreteBinaryExt_clean k_F r k₀ T gap L e_coll e_pv e_split e_step e_blk
      hkF hgap hout h_ent h_deg B hB ((Nat.pow_le_pow_right (by decide) hK).trans hb)).trans herr
  obtain ⟨row,eY,hcol⟩ := flat_rectangle40 i hi hx n hn hy p d w s₀ bad K hW Ext
    (2*δ) hExt hw1 hdw hw heven ht hcount hbad hlow_num hhigh_num
  exact ⟨_,hcol⟩

end Erdos78CZ16

end

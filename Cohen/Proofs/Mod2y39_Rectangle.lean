module

public import Mod2y38_Inputs
public import AG_NonPow2Seed
public import Mod2y36_Graph

@[expose] public section

/-! Binary tagged RS rectangles and the ordered graph interface. -/
namespace Erdos78CZ16

theorem flat_entropy39 {X : Type} [Fintype X] [DecidableEq X]
    (A : Finset X) (hA : A.Nonempty) (k : ℕ) (h : 2^k ≤ A.card) :
    (FinDist.uniform A hA).HasMinEntropy (k:ℝ) := by
  apply FinDist.uniform_hasMinEntropy
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem rs_rectangle39 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (p d w s₀ bad K : ℕ) [Fact p.Prime] [NeZero (w*p)]
    (hW : Nat.clog 2 (w*p) ≤ n^40)
    (Ext : Fin (w*p) → Z → Fin (2^(n^40-Nat.clog 2 (w*p))))
    (δ : ℝ) (hExt : IsStrongSeededExt Ext (K:ℝ) δ)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (heven : Even s₀) (ht : (s₀+1)*w ≤ n)
    (hcount : ((w*p:ℕ):ℝ)*(2*(1/(2:ℝ)^(n/65536))+δ) < (bad:ℝ)+1)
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
    ∃ (row : X → Y → Bool) (eY : Fin (2^(n^40)) ≃ Y),
    let pack := (packNonPow2 (w*p) (n^40) hW).trans eY.toEmbedding
    let color := fun (x : X) (y : Z) => depth3ResilientBool (rsPartIndexed p d w)
      (fun r => row x (pack (r,Ext r y)))
    ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset Z, 2^K ≤ B.card → ∀ b : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = b := by
  subst n
  let n := outerN (i+8)
  let eY : Fin (2^(n^40)) ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hy.symm)
  obtain ⟨row,hrow⟩ := inner_rows38 i hi hx hy
  refine ⟨row,eY,?_⟩
  intro pack color A ha B hb
  have hA := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) ha)
  have hB := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hb)
  obtain ⟨Bad,hden,hgood⟩ := hrow _ (flat_entropy39 A hA _ ha)
  refine cz16_rsPart_binary_seed_disperser p d w (n^40) s₀ n bad hW eY
    (1/(2:ℝ)^(n/65536)) δ (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536)))
    (by positivity) hw1 hdw hw (by positivity) heven ht A hA B hB Ext row Bad
    (hExt _ (flat_entropy39 B hB _ hb)) hden hcount hbad ?_ hlow_num hhigh_num
  intro y G pack' havoid hinj I hsub hcard
  exact hgood _ (fun r => pack' (r,Ext r y)) G hinj havoid I hsub (Nat.le_succ_of_le hcard)


theorem graph_of_rectangle39 {X Z : Type} {N m n K : ℕ}
    (left : Fin N ↪ X) (right : Fin N ↪ Z)
    (color : X → Z → Bool)
    (hd : ∀ A : Finset X, 2^(n^40) ≤ A.card → ∀ B : Finset Z, 2^K ≤ B.card →
      ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B, color x y = b)
    (hm : 2^(n^40)+2^K ≤ m)
    (adj : List Bool × ℕ × ℕ → Bool)
    (hc : ∀ x y : Fin N, x < y →
      adj (List.replicate N true,x.val,y.val) = color (left x) (right y) ∧
      adj (List.replicate N true,y.val,x.val) = color (left x) (right y)) :
    Nonempty (GraphInstance N m adj) :=
  ⟨⟨X,Z,left,right,color,2^(n^40),2^K,hm,
    fun A ha B hb => hd A ha.ge B hb.ge,hc⟩⟩

end Erdos78CZ16

end

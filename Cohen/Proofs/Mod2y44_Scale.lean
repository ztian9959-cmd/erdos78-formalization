module

public import Mod2y43_RSTails
public import AG_GUVParams
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Prime selection and integer sufficient conditions for tagged rectangles. -/
namespace Erdos78CZ16

set_option maxHeartbeats 1500000 in
theorem scaled_rectangle44 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (N P a w l d b s₀ e K : ℕ)
    (hsl : guvSlackCond N (n^40) e)
    (hseed : guvSeedBits N (n^40) e ≤ P)
    (hK : guvEntropyReq N (n^40) e ≤ K)
    (hP : w+l = P) (hw : 1 ≤ w) (hd : d ≤ w) (ha : w ≤ 2^a)
    (hfit : a+P+2 ≤ n^40)
    (hlo : (P+2)*d+3 ≤ 2^l)
    (hhi : 32*2^l ≤ s₀+1)
    (heven : Even s₀) (ht : (s₀+1)*w ≤ n)
    (hb : d+b+2 ≤ w) (hchoose : b*(d+1) < P*d)
    (he : e ≤ n/65536) (hcount : a+(P+2)+2 ≤ b+e)
    (herr : Nat.clog 2 (n+1)+(P+2)*(s₀+1)+(s₀+1) ≤ n/65536) :
    ∃ color : X → Fin (2^guvInputBits N (n^40) e) → Bool,
      ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset (Fin (2^guvInputBits N (n^40) e)), 2^K ≤ B.card → ∀ c : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = c := by
  obtain ⟨p,prime,hp,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^P) (by positivity)
  have : Fact p.Prime := ⟨prime⟩
  have hw0 : 0 < w := hw
  have hp0 := prime.pos
  have : NeZero (w*p) := ⟨by positivity⟩
  have hpu : p < 2^(P+2) := by rw [pow_add]; omega
  have hwp : w ≤ p := by
    have : P < 2^P := Nat.lt_two_pow_self
    omega
  have hW : Nat.clog 2 (w*p) ≤ n^40 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    refine (Nat.mul_le_mul ha hpu.le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq : 4*(2^d*2^b) ≤ 2^w := by
    rw [show 4=2^2 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : ((P+2)*d+2)*2^w+2^d*2^b ≤ p := by
    have h : ((P+2)*d+3)*2^w ≤ 2^P := by
      refine (Nat.mul_le_mul_right _ hlo).trans ?_
      rw [← pow_add,show l+w=P by omega]
    rw [show (P+2)*d+3=(P+2)*d+2+1 by omega,Nat.succ_mul] at h
    omega
  have hm : 16*p ≤ (s₀+1)*2^w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hhi)
    rw [mul_assoc,← pow_add,show l+w=P by omega]
    omega
  have hr : p^d ≤ 2^((P+2)*d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hpu.le _
  obtain ⟨low,high⟩ := rs_tails43 p d w (s₀+1) (2^b) ((P+2)*d) (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536)))
    (by positivity) hw hd (by omega) (by omega) hr hc hm hq (rs_error43 n p _ _ hpu herr)
  let L := n^40-Nat.clog 2 (w*p)
  let S := 2^guvSeedBits N (n^40) e
  let Z := Fin (2^guvInputBits N (n^40) e)
  have hS : S ≤ w*p := (Nat.pow_le_pow_right (by decide : 0 < 2) hseed).trans
    (hp.le.trans (Nat.le_mul_of_pos_left _ hw))
  obtain ⟨cut,hcut⟩ := uniform_prefix38 L (n^40) (Nat.sub_le _ _)
    (Fintype.card_fin _) (Fintype.card_fin (2^L))
  have hcut' : (FinDist.univUniform (α := Fin (2^(n^40)))).map cut =
      FinDist.univUniform := by
    generalize (FinDist.univUniform (α := Fin (2^(n^40)))).map cut = z at *
    cases z
    congr
    funext j
    exact hcut j
  let E := guvTargetExt N (n^40) e hsl
  let Ext := fun (j : Fin (w*p)) x => cut (E (rowSeed40 S j.val) x)
  have hExt : ∀ B : Finset Z, ∀ hB : B.Nonempty, 2^K ≤ B.card →
      (strongExtDist (FinDist.uniform B hB) Ext).tvd FinDist.univUniform ≤ 2*(1/(2:ℝ)^e) := by
    intro B hB hcard
    exact adapt40 _ S hS (Equiv.refl _) cut hcut' _ E _
      (guvTargetExt_strongExt N (n^40) e hsl B hB
        ((Nat.pow_le_pow_right (by decide) hK).trans hcard))
  obtain ⟨row,eY,hcol⟩ := flat_rectangle40 i hi hx n hn hy p d w s₀ (2^b) K hW Ext
    _ hExt hw hd hwp heven ht (rs_count43 n p w _ a b e hpu.le ha he hcount)
    (rs_choose43 p P b d hp.le hchoose) low high
  exact ⟨_,hcol⟩

end Erdos78CZ16

end

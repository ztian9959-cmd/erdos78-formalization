module

public import Mod2y44_Scale

@[expose] public section

/-! Choose all auxiliary RS parameters from the seed budget and degree. -/
namespace Erdos78CZ16

def loss45 (P d : ℕ) := Nat.clog 2 ((P+2)*d+3)
def gap45 (P d : ℕ) := loss45 P d+d+3+P/(d+1)

theorem choice_rectangle45 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (N P d e K : ℕ)
    (hsl : guvSlackCond N (n^40) e)
    (hseed : guvSeedBits N (n^40) e ≤ P)
    (hK : guvEntropyReq N (n^40) e ≤ K)
    (hgap : gap45 P d ≤ P)
    (hprec : Nat.clog 2 P + 4 + gap45 P d ≤ e)
    (he : e ≤ n/65536)
    (hroom : Nat.clog 2 (n+1)+(P+3)*(32*2^(loss45 P d)+1) ≤ n/65536) :
    ∃ color : X → Fin (2^guvInputBits N (n^40) e) → Bool,
      ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset (Fin (2^guvInputBits N (n^40) e)), 2^K ≤ B.card → ∀ c : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = c := by
  let l := loss45 P d
  let g := gap45 P d
  let w := P-l
  let b := P-g
  let s := 32*2^l
  have hg : g = l+d+3+P/(d+1) := rfl
  have hgP : g ≤ P := hgap
  have hp : Nat.clog 2 P + 4 + g ≤ e := hprec
  have hr : Nat.clog 2 (n+1)+(P+3)*(s+1) ≤ n/65536 := hroom
  have h1 : (P+3)*(s+1) ≤ n/65536 := by omega
  have h2 : P+3 ≤ n/65536 := (Nat.le_mul_of_pos_right _ (by omega)).trans h1
  have h3 : n ≤ n^40 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h4 : P < g*(d+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d+1)).mp
    omega
  have h5 : b*(d+1)<P*d := by
    have h6 : b+g=P := Nat.sub_add_cancel hgP
    have h7 : b*(d+1)+g*(d+1) = P*d+P := by rw [← add_mul,h6]; ring
    omega
  have hgdef : g = gap45 P d := rfl
  have hldef : l = loss45 P d := rfl
  have hbound : l+d+3 ≤ g := by rw [hg]; exact Nat.le_add_right _ _
  have hwdef : w+l=P := Nat.sub_add_cancel (by omega)
  have hbdef : b+g=P := Nat.sub_add_cancel hgP
  refine scaled_rectangle44 i hi hx n hn hy N P (Nat.clog 2 P) w l d b s e K
    hsl hseed hK hwdef (by omega) (by omega)
    ((Nat.sub_le P l).trans (Nat.le_pow_clog (by decide) P))
    (by omega) (Nat.le_pow_clog (by decide) _) (by unfold s; omega)
    ⟨16*2^l, by unfold s; ring⟩ ?_ (by omega) h5 he (by omega) ?_
  · exact (Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right (s+1)
      (show w ≤ P+3 by omega)).trans (h1.trans (Nat.div_le_self _ _)))
  · rw [show P+3=P+2+1 by omega,Nat.succ_mul] at hr
    omega

end Erdos78CZ16

end

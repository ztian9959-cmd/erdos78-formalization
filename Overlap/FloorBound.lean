module

public import Greedy
public import Robust

@[expose] public section

/-! A necessary side length, independent of computability. -/
namespace Overlap78
open Finset Filter
theorem large (w : ℕ) (hw : 16 ≤ w) : 8*w*w < 2^w := by
  induction w,hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [pow_succ]
    nlinarith

theorem floorBound {w r : ℕ} {f : Cell → Bool} (hw : 16 ≤ w) (hr : 0 < r)
    (h : balance f (range (2^w)) r) :
    2*w < r + 2*Nat.log 2 w + 12 := by
  by_contra! hab
  let l := r/2+1
  have le : l ≤ r := by unfold l; omega
  have gt : r < 2*l := by unfold l; omega
  have cut : l+1+(Nat.log 2 w+4) ≤ w := by unfold l; omega
  have bound : 3*r ≤ 2^(Nat.log 2 w+4) := by
    have h1 := Nat.lt_pow_succ_log_self (b:=2) (by decide) w
    rw [show Nat.log 2 w + 4 = (Nat.log 2 w).succ + 3 by omega,pow_add]
    omega
  have hn : 2^(l+1)*(3*r) ≤ 2^w := by
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) cut
  apply forbidden le gt _ _ h
  · rwa [card_range]
  · rw [card_range]
    have hm := Nat.mul_le_mul (show r ≤ 2*w by omega) (show r ≤ 2*w by omega)
    nlinarith [large w hw]

theorem oneFails {w : ℕ} (hw : 32 ≤ w) (f : Cell → Bool) :
    ¬balance f (range (2^w)) w := by
  intro h
  have z := floorBound (by omega : 16 ≤ w) (by omega : 0 < w) h
  let l := Nat.log 2 w
  have hl : 5 ≤ l := by
    have le := Nat.log_mono_right (b:=2) (show 2^5 ≤ w by omega)
    rwa [Nat.log_pow (by decide)] at le
  have aux (m : ℕ) (hm : 5 ≤ m) : 2*m+12 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have x := (aux l hl).trans (Nat.pow_log_le_self 2 (by omega : w ≠ 0))
  unfold l at x
  omega

theorem necessary {D : ℕ} {f : Oracle} (h : Flat f D) : 2 ≤ D := by
  have hd := nonzero h
  by_contra! hn
  obtain rfl : D = 1 := by omega
  obtain ⟨w,hf,hw⟩ := (h.and (eventually_ge_atTop 32)).exists
  apply oneFails hw (fun z => f (2^w,z))
  intro A ha B hb ca cb c
  have h0 := hf A B (fun a h => mem_range.mp (ha h)) (fun b h => mem_range.mp (hb h))
    (by simp [ca]) (by simp [cb]) c
  rwa [ca,cb] at h0
#print axioms floorBound
#print axioms necessary
end Overlap78

end

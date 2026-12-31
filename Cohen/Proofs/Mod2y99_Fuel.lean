module

public import Mod2y95_Row

@[expose] public section

/-! A uniform row budget in any length covering both input blocks. -/
namespace Erdos78CZ16
open Polynomial

noncomputable def rowPoly99 : Polynomial ℕ :=
  118 + X * 411 + X^2 * 11072 + X^3 * 64992 + X^4 * 115920 + X^5 * 57456

def callBound99 (L : ℕ) := 14 + (L * trevStepFuel L L L + 1)

theorem call99 {k w o L : ℕ} (hs : seedWidth (outerN k) ≤ L)
    (hw : w ≤ L) (ho : o ≤ L) : fuel87 k w o ≤ callBound99 L := by
  have dn : designSize (outerN k) ≤ L :=
    le_trans (Nat.le_mul_of_pos_left _ (by unfold outerN; positivity : 0 < 2 * outerN k)) hs
  have h := design_lower (outerN k)
  have d : 2*3^designIndex (outerN k) < designSize (outerN k) := Nat.lt_two_pow_self
  have a : 3^k ≤ L := by unfold outerN at *; omega
  have b : 3^designIndex (2*3^k) ≤ L := by unfold outerN at *; omega
  have c := (Nat.div_le_self w (2*3^k)).trans hw
  simp only [fuel87,callBound99,trevStepFuel,gatherStepFuel]
  gcongr

theorem rowFuel99 (a L : ℕ) (hk : 46 ≤ a+8)
    (hx : wx89 (a+8) ≤ L) (hy : wy89 (a+8) ≤ L) :
    let k := a+8
    let N := outerN k / 256
    pointAdviceFuel (3^a) (3^(a+1)) (wx89 k / (2*3^(a+1))) (wy89 k) N + 2 +
      cost94 k N ≤ rowPoly99.eval L := by
  intro k N
  have hn := inner_large k hk
  have np : 0 < outerN k := by omega
  have q : wq89 k ≤ L := (Nat.pow_le_pow_right np (by decide : 32 ≤ 40)).trans hy
  have s : ws89 k ≤ L := calc
    _ ≤ 16*(outerN k)^4 := (inner_seed_sizes k).2.2
    _ ≤ outerN k*(outerN k)^4 := Nat.mul_le_mul_right _ (by omega)
    _ = (outerN k)^5 := by ring
    _ ≤ L := (Nat.pow_le_pow_right np (by decide : 5 ≤ 40)).trans hy
  have sw : seedWidth (outerN (7*k)) ≤ L := (inner_spaces k hk).1.trans q
  have w := call99 sw hx s
  have v := call99 (k:=k) s hx s
  have z := call99 (k:=k) s q s
  have g := call99 (k:=k) s hy q
  have nl := (Nat.le_self_pow (by decide : 40 ≠ 0) (outerN k)).trans hy
  have n : N ≤ L := (Nat.div_le_self _ _).trans nl
  have pa : 3^(a+1) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have pb : 3^a ≤ 3^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have pl : 3^(a+1) ≤ L := by unfold outerN at nl; omega
  have dl := (Nat.div_le_self (wx89 k) (2*3^(a+1))).trans hx
  have adv : pointAdviceFuel (3^a) (3^(a+1)) (wx89 k / (2*3^(a+1))) (wy89 k) N ≤
      pointAdviceFuel L L L L L := by
    have al := pb.trans pl
    unfold pointAdviceFuel pointAdvice1Fuel pointAdvice2Fuel copyPubFuel shortPointFuel evalBitsPolyStepFuel
    gcongr
  let F := callBound99 L
  have fast : halfCost89 k false ≤ F+F := Nat.add_le_add w g
  have slow : halfCost89 k true ≤ F+(F+(F+F)) :=
    Nat.add_le_add w (Nat.add_le_add z (Nat.add_le_add v g))
  calc
    _ ≤ pointAdviceFuel L L L L L + 2 + ((F+F)+(((F+F+(F+(F+(F+F)))+2+5)*L+1)+F)) := by
      unfold cost94 cost90
      exact Nat.add_le_add (Nat.add_le_add_right adv _) (Nat.add_le_add fast
        (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add fast slow) _) _) n) _) w))
    _ = _ := by
      simp only [rowPoly99,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,F,callBound99,
        pointAdviceFuel,pointAdvice1Fuel,pointAdvice2Fuel,copyPubFuel,shortPointFuel,
        evalBitsPolyStepFuel,trevStepFuel,gatherStepFuel]
      ring

open BitstringEncoding

theorem rowInput99 (a N x y : ℕ) (hk : 46 ≤ a+8)
    (hx : wx89 (a+8) ≤ N) (hy : wy89 (a+8) ≤ N) :
    let k := a+8
    let n := outerN k / 256
    pointAdviceFuel (3^a) (3^(a+1)) (wx89 k / (2*3^(a+1))) (wy89 k) n + 2 +
      cost94 k n ≤ rowPoly99.eval (bitEncode (List.replicate N true,x,y)).length := by
  have le : N ≤ (bitEncode (List.replicate N true,x,y)).length := by
    change N ≤ (delimit (bitEncode (List.replicate N true)) ++ bitEncode (x,y)).length
    rw [List.length_append,length_delimit,bitEncode_listBool_length,List.length_replicate]
    omega
  exact rowFuel99 a _ hk (hx.trans le) (hy.trans le)

#print axioms rowFuel99
#print axioms rowInput99
end Erdos78CZ16

end

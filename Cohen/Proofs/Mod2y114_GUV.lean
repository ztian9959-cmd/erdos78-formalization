module

public import Mod2y112_SeedWidth
public import Mod2y66_Coordinates

@[expose] public section

/-! Connect the PV coordinate array, tower result and the low bits used by blocks110. -/
namespace Erdos78CZ16
open Polynomial

noncomputable def coords114 (k : ℕ)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k)) :=
  let n := fullNMin k
  let W := wy89 k
  let e := fullE k
  let F := guvKF n W e
  let b := guvK0 W e
  let S := 2^guvSeedBits n W e
  haveI : NeZero S := ⟨by positivity⟩
  let x := (binSeedEquiv F b (rowSeed40 S r.val)).1
  let c := binInputEquiv F (guvR n) y
  (pvEval (binFieldBinomial F (guvR n)) (2^(2*3^F-guvGap n W e)) (guvM n W e)
    (∑ l, C (c l)*Polynomial.X^l.val) x).2

theorem pv114 (k : ℕ)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k)) :
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let S := 2^guvSeedBits n W e
    letI : NeZero S := ⟨by positivity⟩
    let x := (binSeedEquiv F b (rowSeed40 S r.val)).1
    let c := binInputEquiv F (guvR n) y
    ∀ j : Fin (guvM n W e), coords114 k y r j =
      ∑ l, array66 F (guvR n) c ((2*3^F-guvGap n W e)*j.val) l * x^l.val := by
  intro n W e F b S x c j
  exact coordinate66 F (guvR n) (2*3^F-guvGap n W e) _ c x j

noncomputable def tower114 (k : ℕ) (hk : 210 ≤ k)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k)) :=
  let n := fullNMin k
  let W := wy89 k
  let e := fullE k
  let F := guvKF n W e
  let b := guvK0 W e
  let T := guvT W
  let S := 2^guvSeedBits n W e
  haveI : NeZero S := ⟨by positivity⟩
  let seed := (binSeedEquiv F b (rowSeed40 S r.val)).2
  let width := guvKF_le_of_slack n W e (full_params_ok k hk).2.1
  guvTowerExt b T T seed (binTowerCardEquiv F b T width (coords114 k y r))

theorem low114 (k : ℕ) (hk : 210 ≤ k)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k))
    (m : List Bool) (a : ℕ)
    (h : Triple62 m a (guvK0 (wy89 k) (fullE k)+guvT (wy89 k)+1) (tower114 k hk y r)) :
    MemBits m a (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val := by
  let b := guvK0 (wy89 k) (fullE k)
  let T := guvT (wy89 k)
  have width : wy89 k ≤ 18*3^(b+T) := calc
    _ ≤ 3^T := Nat.le_pow_clog (by decide : 1 < 3) _
    _ ≤ 3^(b+T) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have bits : Block61 m a (wy89 k) (ext110 k hk y r).val :=
    output62 m a b T (wy89 k) (tower114 k hk y r) h width
  exact fun j hj => bits j (by omega)

#print axioms pv114
#print axioms low114
end Erdos78CZ16

end

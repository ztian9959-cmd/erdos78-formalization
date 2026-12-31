module

public import Mod2y101_Geometry

@[expose] public section

/-! Fixed straight-line row setup. Only field scales, widths and X are supplied. -/
namespace Erdos78CZ16

private theorem write102 {R B d v : ℕ} {i m : List Bool} {s : List ℕ} {p : RAMProg}
    (l : s.length = R+1) (b : RegsBound R B s) (hd : d < R+1)
    (h : evalRAMB R B p 1 i s m = some (0,s.set d v,m)) (hv : v ≤ B) :
    ∃ t, evalRAMB R B p 1 i s m = some (0,t,m) ∧ t.length = R+1 ∧ RegsBound R B t ∧
      t.getD d 0 = v ∧ (∀ j, d ≠ j → t.getD j 0 = s.getD j 0) :=
  ⟨_,h,by simp [l],regsBound_set b d v hv,getD_set_eq_of_lt _ _ _ (by omega),
    fun j hn => getD_set_ne_of_ne _ _ _ _ hn⟩

def seed102 (s : List ℕ) (a X : ℕ) : Prop :=
  let k := a+8
  s.getD 18 0 = X ∧ s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧
  s.getD 43 0 = wy89 k ∧ s.getD 52 0 = 3^designIndex (wideField k) ∧
  s.getD 53 0 = designSize (wideField k) ∧ s.getD 54 0 = 3^(7*k) ∧
  s.getD 64 0 = 3^designIndex (outerN k) ∧ s.getD 65 0 = designSize (outerN k) ∧
  s.getD 66 0 = 3^k ∧ s.getD 70 0 = wq89 k ∧ s.getD 72 0 = wx89 k

def ready102 (s : List ℕ) (a X : ℕ) : Prop :=
  let k := a+8
  let Y := X+wx89 k
  let D := Y+wy89 k
  let Z := D+outerN k/256
  let J := Z+wq89 k
  let K := J+ws89 k
  let A := K+ws89 k
  params97 s k X Y Z J K A ∧
  (s.getD 3 0 = 1 ∧ s.getD 21 0 = 2 ∧ s.getD 28 0 = 0 ∧
   s.getD 18 0 = X ∧ s.getD 19 0 = Y ∧ s.getD 38 0 = Z ∧ s.getD 39 0 = D ∧
   s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧ s.getD 42 0 = wx89 k / (2*3^(a+1)) ∧
   s.getD 43 0 = wy89 k ∧ s.getD 44 0 = outerN k / 256)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem bounds102 (a X B : ℕ) (hk : 46 ≤ a+8)
    (L : ℕ) (hx : wx89 (a+8) ≤ L) (hy : wy89 (a+8) ≤ L) (cap : X+7*L ≤ B) :
  let k := a+8
  let Y := X+wx89 k
  let D := Y+wy89 k
  let Z := D+outerN k/256
  let J := Z+wq89 k
  let K := J+ws89 k
  let A := K+ws89 k
  let hw := 3^(7*k)
  let hn := 3^k
  let dw := 3^designIndex (wideField k)
  let dn := 3^designIndex (outerN k)
  let uw := A+4*hw+66*dw
  let un := A+4*hn+66*dn
  1 ≤ B ∧
  2 ≤ B ∧
  0 ≤ B ∧
  4 ≤ B ∧
  6 ≤ B ∧
  66 ≤ B ∧
  256 ≤ B ∧
  2*3^(a+1) ≤ B ∧
  wx89 k/(2*3^(a+1)) ≤ B ∧
  outerN k ≤ B ∧
  wideField k ≤ B ∧
  outerN k/256 ≤ B ∧
  Y ≤ B ∧
  D ≤ B ∧
  Z ≤ B ∧
  Z ≤ B ∧
  J ≤ B ∧
  2*outerN k ≤ B ∧
  ws89 k ≤ B ∧
  K ≤ B ∧
  A ≤ B ∧
  2*wideField k ≤ B ∧
  seedWidth (wideField k) ≤ B ∧
  wq89 k-seedWidth (wideField k) ≤ B ∧
  Z+(wq89 k-seedWidth (wideField k)) ≤ B ∧
  wx89 k/wideField k ≤ B ∧
  wq89 k/outerN k ≤ B ∧
  wx89 k/outerN k ≤ B ∧
  wy89 k/outerN k ≤ B ∧
  4*hw ≤ B ∧
  A+4*hw ≤ B ∧
  66*dw ≤ B ∧
  uw ≤ B ∧
  2*dw ≤ B ∧
  uw+2*dw ≤ B ∧
  4*dw ≤ B ∧
  uw+4*dw ≤ B ∧
  6*dw ≤ B ∧
  uw+6*dw ≤ B ∧
  4*hn ≤ B ∧
  A+4*hn ≤ B ∧
  66*dn ≤ B ∧
  un ≤ B ∧
  2*dn ≤ B ∧
  un+2*dn ≤ B ∧
  4*dn ≤ B ∧
  un+4*dn ≤ B ∧
  6*dn ≤ B ∧
  un+6*dn ≤ B := by
  intro k Y D Z J K A hw hn dw dn uw un
  have c : A + 84*(2*wideField k)^3 ≤ B := (geometry101 k L X hk hx hy).trans cap
  have room := (capacity98 k A B c).1
  have rn : A+(4*hn+66*dn+max (8*dn) (6*hn)) ≤ B :=
    le_trans (Nat.add_le_add_left (le_max_left _ _) A) room
  have rw : A+(4*hw+66*dw+max (8*dw) (6*hw)) ≤ B :=
    le_trans (Nat.add_le_add_left (le_max_right _ _) A) room
  have big := inner_large k hk
  have small := wide_ge k
  have w : wideField k = 2*hw := rfl
  have n : outerN k = 2*hn := rfl
  have h1 : 3^(a+1) ≤ hn := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have seed : seedWidth (wideField k) ≤ wq89 k := (inner_spaces k hk).1
  have q := Nat.div_le_self (wx89 k) (2*3^(a+1))
  have q1 := Nat.div_le_self (wx89 k) (wideField k)
  have q2 := Nat.div_le_self (wq89 k) (outerN k)
  have q3 := Nat.div_le_self (wx89 k) (outerN k)
  have q4 := Nat.div_le_self (wy89 k) (outerN k)
  repeat' apply And.intro
  all_goals omega

def setup102 : RAMProg :=
.seq (progConst 3 1) (
  .seq (progConst 21 2) (
  .seq (progConst 28 0) (
  .seq (progConst 73 4) (
  .seq (progConst 74 6) (
  .seq (progConst 75 66) (
  .seq (progConst 76 256) (
  .seq (progMul 77 21 41) (
  .seq (progDiv 42 72 77) (
  .seq (progMul 78 21 66) (
  .seq (progMul 79 21 54) (
  .seq (progDiv 44 78 76) (
  .seq (progAdd 19 18 72) (
  .seq (progAdd 39 19 43) (
  .seq (progAdd 38 39 44) (
  .seq (progAdd 57 39 44) (
  .seq (progAdd 46 38 70) (
  .seq (progMul 56 21 78) (
  .seq (progMul 56 56 65) (
  .seq (progAdd 58 46 56) (
  .seq (progAdd 71 58 56) (
  .seq (progMul 80 21 79) (
  .seq (progMul 80 80 53) (
  .seq (progSub 45 70 80) (
  .seq (progAdd 45 38 45) (
  .seq (progDiv 55 72 79) (
  .seq (progDiv 67 70 78) (
  .seq (progDiv 68 72 78) (
  .seq (progDiv 69 43 78) (
  .seq (progMul 47 73 54) (
  .seq (progAdd 47 71 47) (
  .seq (progMul 48 75 52) (
  .seq (progAdd 48 47 48) (
  .seq (progMul 49 21 52) (
  .seq (progAdd 49 48 49) (
  .seq (progMul 50 73 52) (
  .seq (progAdd 50 48 50) (
  .seq (progMul 51 74 52) (
  .seq (progAdd 51 48 51) (
  .seq (progMul 59 73 66) (
  .seq (progAdd 59 71 59) (
  .seq (progMul 60 75 64) (
  .seq (progAdd 60 59 60) (
  .seq (progMul 61 21 64) (
  .seq (progAdd 61 60 61) (
  .seq (progMul 62 73 64) (
  .seq (progAdd 62 60 62) (
  .seq (progMul 63 74 64) (
  (progAdd 63 60 63)))))))))))))))))))))))))))))))))))))))))))))))))

theorem setup102_spec (R B a X L : ℕ) (s0 : List ℕ) (i m : List Bool)
    (r : 236 ≤ R) (l0 : s0.length = R+1) (b0 : RegsBound R B s0)
    (hk : 46 ≤ a+8) (hx : wx89 (a+8) ≤ L) (hy : wy89 (a+8) ≤ L)
    (cap : X+7*L ≤ B) (seed : seed102 s0 a X) :
    ∃ t, evalRAMB R B setup102 49 i s0 m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ ready102 t a X := by
  let k := a+8
  let Y := X+wx89 k
  let D := Y+wy89 k
  let Z := D+outerN k/256
  let J := Z+wq89 k
  let K := J+ws89 k
  let A := K+ws89 k
  let hw := 3^(7*k)
  let hn := 3^k
  let dw := 3^designIndex (wideField k)
  let dn := 3^designIndex (outerN k)
  let uw := A+4*hw+66*dw
  let un := A+4*hn+66*dn
  obtain ⟨v18,v40,v41,v43,v52,v53,v54,v64,v65,v66,v70,v72⟩ := seed
  obtain ⟨bnd1,bnd2,bnd3,bnd4,bnd5,bnd6,bnd7,bnd8,bnd9,bnd10,bnd11,bnd12,bnd13,bnd14,bnd15,bnd16,bnd17,bnd18,bnd19,bnd20,bnd21,bnd22,bnd23,bnd24,bnd25,bnd26,bnd27,bnd28,bnd29,bnd30,bnd31,bnd32,bnd33,bnd34,bnd35,bnd36,bnd37,bnd38,bnd39,bnd40,bnd41,bnd42,bnd43,bnd44,bnd45,bnd46,bnd47,bnd48,bnd49⟩ := bounds102 a X B hk L hx hy cap
  have reg (j : ℕ) (hj : j ≤ 81) : j < R+1 := by omega
  have op1 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=1) (reg 3 (by decide)) b0
  obtain ⟨s1,e1,l1,b1,h1,k1⟩ := write102 l0 b0 (reg 3 (by decide)) op1 bnd1
  have op2 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=2) (reg 21 (by decide)) b1
  obtain ⟨s2,e2,l2,b2,h2,k2⟩ := write102 l1 b1 (reg 21 (by decide)) op2 bnd2
  have op3 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=0) (reg 28 (by decide)) b2
  obtain ⟨s3,e3,l3,b3,h3,k3⟩ := write102 l2 b2 (reg 28 (by decide)) op3 bnd3
  have op4 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=4) (reg 73 (by decide)) b3
  obtain ⟨s4,e4,l4,b4,h4,k4⟩ := write102 l3 b3 (reg 73 (by decide)) op4 bnd4
  have op5 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=6) (reg 74 (by decide)) b4
  obtain ⟨s5,e5,l5,b5,h5,k5⟩ := write102 l4 b4 (reg 74 (by decide)) op5 bnd5
  have op6 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=66) (reg 75 (by decide)) b5
  obtain ⟨s6,e6,l6,b6,h6,k6⟩ := write102 l5 b5 (reg 75 (by decide)) op6 bnd6
  have op7 := evalRAMB_const (i:=i) (m:=m) (f:=0) (a:=256) (reg 76 (by decide)) b6
  obtain ⟨s7,e7,l7,b7,h7,k7⟩ := write102 l6 b6 (reg 76 (by decide)) op7 bnd7
  have read1 := (k7 21 (by decide)).trans ((k6 21 (by decide)).trans ((k5 21 (by decide)).trans ((k4 21 (by decide)).trans ((k3 21 (by decide)).trans (h2)))))
  have read2 := (k7 41 (by decide)).trans ((k6 41 (by decide)).trans ((k5 41 (by decide)).trans ((k4 41 (by decide)).trans ((k3 41 (by decide)).trans ((k2 41 (by decide)).trans ((k1 41 (by decide)).trans (v41)))))))
  have op8 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=41) (reg 77 (by decide)) (reg 21 (by decide)) (reg 41 (by decide)) b7
  rw [read1,read2] at op8
  obtain ⟨s8,e8,l8,b8,h8,k8⟩ := write102 l7 b7 (reg 77 (by decide)) op8 bnd8
  have read3 := (k8 72 (by decide)).trans ((k7 72 (by decide)).trans ((k6 72 (by decide)).trans ((k5 72 (by decide)).trans ((k4 72 (by decide)).trans ((k3 72 (by decide)).trans ((k2 72 (by decide)).trans ((k1 72 (by decide)).trans (v72))))))))
  have read4 := h8
  have op9 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=72) (b:=77) (reg 42 (by decide)) (reg 72 (by decide)) (reg 77 (by decide)) b8
  rw [read3,read4] at op9
  obtain ⟨s9,e9,l9,b9,h9,k9⟩ := write102 l8 b8 (reg 42 (by decide)) op9 bnd9
  have read5 := (k9 21 (by decide)).trans ((k8 21 (by decide)).trans (read1))
  have read6 := (k9 66 (by decide)).trans ((k8 66 (by decide)).trans ((k7 66 (by decide)).trans ((k6 66 (by decide)).trans ((k5 66 (by decide)).trans ((k4 66 (by decide)).trans ((k3 66 (by decide)).trans ((k2 66 (by decide)).trans ((k1 66 (by decide)).trans (v66)))))))))
  have op10 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=66) (reg 78 (by decide)) (reg 21 (by decide)) (reg 66 (by decide)) b9
  rw [read5,read6] at op10
  obtain ⟨s10,e10,l10,b10,h10,k10⟩ := write102 l9 b9 (reg 78 (by decide)) op10 bnd10
  have read7 := (k10 21 (by decide)).trans (read5)
  have read8 := (k10 54 (by decide)).trans ((k9 54 (by decide)).trans ((k8 54 (by decide)).trans ((k7 54 (by decide)).trans ((k6 54 (by decide)).trans ((k5 54 (by decide)).trans ((k4 54 (by decide)).trans ((k3 54 (by decide)).trans ((k2 54 (by decide)).trans ((k1 54 (by decide)).trans (v54))))))))))
  have op11 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=54) (reg 79 (by decide)) (reg 21 (by decide)) (reg 54 (by decide)) b10
  rw [read7,read8] at op11
  obtain ⟨s11,e11,l11,b11,h11,k11⟩ := write102 l10 b10 (reg 79 (by decide)) op11 bnd11
  have read9 := (k11 78 (by decide)).trans (h10)
  have read10 := (k11 76 (by decide)).trans ((k10 76 (by decide)).trans ((k9 76 (by decide)).trans ((k8 76 (by decide)).trans (h7))))
  have op12 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=78) (b:=76) (reg 44 (by decide)) (reg 78 (by decide)) (reg 76 (by decide)) b11
  rw [read9,read10] at op12
  obtain ⟨s12,e12,l12,b12,h12,k12⟩ := write102 l11 b11 (reg 44 (by decide)) op12 bnd12
  have read11 := (k12 18 (by decide)).trans ((k11 18 (by decide)).trans ((k10 18 (by decide)).trans ((k9 18 (by decide)).trans ((k8 18 (by decide)).trans ((k7 18 (by decide)).trans ((k6 18 (by decide)).trans ((k5 18 (by decide)).trans ((k4 18 (by decide)).trans ((k3 18 (by decide)).trans ((k2 18 (by decide)).trans ((k1 18 (by decide)).trans (v18))))))))))))
  have read12 := (k12 72 (by decide)).trans ((k11 72 (by decide)).trans ((k10 72 (by decide)).trans ((k9 72 (by decide)).trans (read3))))
  have op13 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=18) (b:=72) (reg 19 (by decide)) (reg 18 (by decide)) (reg 72 (by decide)) b12
  rw [read11,read12] at op13
  obtain ⟨s13,e13,l13,b13,h13,k13⟩ := write102 l12 b12 (reg 19 (by decide)) op13 bnd13
  have read13 := h13
  have read14 := (k13 43 (by decide)).trans ((k12 43 (by decide)).trans ((k11 43 (by decide)).trans ((k10 43 (by decide)).trans ((k9 43 (by decide)).trans ((k8 43 (by decide)).trans ((k7 43 (by decide)).trans ((k6 43 (by decide)).trans ((k5 43 (by decide)).trans ((k4 43 (by decide)).trans ((k3 43 (by decide)).trans ((k2 43 (by decide)).trans ((k1 43 (by decide)).trans (v43)))))))))))))
  have op14 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=19) (b:=43) (reg 39 (by decide)) (reg 19 (by decide)) (reg 43 (by decide)) b13
  rw [read13,read14] at op14
  obtain ⟨s14,e14,l14,b14,h14,k14⟩ := write102 l13 b13 (reg 39 (by decide)) op14 bnd14
  have read15 := h14
  have read16 := (k14 44 (by decide)).trans ((k13 44 (by decide)).trans (h12))
  have op15 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=39) (b:=44) (reg 38 (by decide)) (reg 39 (by decide)) (reg 44 (by decide)) b14
  rw [read15,read16] at op15
  obtain ⟨s15,e15,l15,b15,h15,k15⟩ := write102 l14 b14 (reg 38 (by decide)) op15 bnd15
  have read17 := (k15 39 (by decide)).trans (read15)
  have read18 := (k15 44 (by decide)).trans (read16)
  have op16 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=39) (b:=44) (reg 57 (by decide)) (reg 39 (by decide)) (reg 44 (by decide)) b15
  rw [read17,read18] at op16
  obtain ⟨s16,e16,l16,b16,h16,k16⟩ := write102 l15 b15 (reg 57 (by decide)) op16 bnd16
  have read19 := (k16 38 (by decide)).trans (h15)
  have read20 := (k16 70 (by decide)).trans ((k15 70 (by decide)).trans ((k14 70 (by decide)).trans ((k13 70 (by decide)).trans ((k12 70 (by decide)).trans ((k11 70 (by decide)).trans ((k10 70 (by decide)).trans ((k9 70 (by decide)).trans ((k8 70 (by decide)).trans ((k7 70 (by decide)).trans ((k6 70 (by decide)).trans ((k5 70 (by decide)).trans ((k4 70 (by decide)).trans ((k3 70 (by decide)).trans ((k2 70 (by decide)).trans ((k1 70 (by decide)).trans (v70))))))))))))))))
  have op17 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=38) (b:=70) (reg 46 (by decide)) (reg 38 (by decide)) (reg 70 (by decide)) b16
  rw [read19,read20] at op17
  obtain ⟨s17,e17,l17,b17,h17,k17⟩ := write102 l16 b16 (reg 46 (by decide)) op17 bnd17
  have read21 := (k17 21 (by decide)).trans ((k16 21 (by decide)).trans ((k15 21 (by decide)).trans ((k14 21 (by decide)).trans ((k13 21 (by decide)).trans ((k12 21 (by decide)).trans ((k11 21 (by decide)).trans (read7)))))))
  have read22 := (k17 78 (by decide)).trans ((k16 78 (by decide)).trans ((k15 78 (by decide)).trans ((k14 78 (by decide)).trans ((k13 78 (by decide)).trans ((k12 78 (by decide)).trans (read9))))))
  have op18 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=78) (reg 56 (by decide)) (reg 21 (by decide)) (reg 78 (by decide)) b17
  rw [read21,read22] at op18
  obtain ⟨s18,e18,l18,b18,h18,k18⟩ := write102 l17 b17 (reg 56 (by decide)) op18 bnd18
  have read23 := h18
  have read24 := (k18 65 (by decide)).trans ((k17 65 (by decide)).trans ((k16 65 (by decide)).trans ((k15 65 (by decide)).trans ((k14 65 (by decide)).trans ((k13 65 (by decide)).trans ((k12 65 (by decide)).trans ((k11 65 (by decide)).trans ((k10 65 (by decide)).trans ((k9 65 (by decide)).trans ((k8 65 (by decide)).trans ((k7 65 (by decide)).trans ((k6 65 (by decide)).trans ((k5 65 (by decide)).trans ((k4 65 (by decide)).trans ((k3 65 (by decide)).trans ((k2 65 (by decide)).trans ((k1 65 (by decide)).trans (v65))))))))))))))))))
  have op19 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=56) (b:=65) (reg 56 (by decide)) (reg 56 (by decide)) (reg 65 (by decide)) b18
  rw [read23,read24] at op19
  obtain ⟨s19,e19,l19,b19,h19,k19⟩ := write102 l18 b18 (reg 56 (by decide)) op19 bnd19
  have read25 := (k19 46 (by decide)).trans ((k18 46 (by decide)).trans (h17))
  have read26 := h19
  have op20 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=46) (b:=56) (reg 58 (by decide)) (reg 46 (by decide)) (reg 56 (by decide)) b19
  rw [read25,read26] at op20
  obtain ⟨s20,e20,l20,b20,h20,k20⟩ := write102 l19 b19 (reg 58 (by decide)) op20 bnd20
  have read27 := h20
  have read28 := (k20 56 (by decide)).trans (read26)
  have op21 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=58) (b:=56) (reg 71 (by decide)) (reg 58 (by decide)) (reg 56 (by decide)) b20
  rw [read27,read28] at op21
  obtain ⟨s21,e21,l21,b21,h21,k21⟩ := write102 l20 b20 (reg 71 (by decide)) op21 bnd21
  have read29 := (k21 21 (by decide)).trans ((k20 21 (by decide)).trans ((k19 21 (by decide)).trans ((k18 21 (by decide)).trans (read21))))
  have read30 := (k21 79 (by decide)).trans ((k20 79 (by decide)).trans ((k19 79 (by decide)).trans ((k18 79 (by decide)).trans ((k17 79 (by decide)).trans ((k16 79 (by decide)).trans ((k15 79 (by decide)).trans ((k14 79 (by decide)).trans ((k13 79 (by decide)).trans ((k12 79 (by decide)).trans (h11))))))))))
  have op22 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=79) (reg 80 (by decide)) (reg 21 (by decide)) (reg 79 (by decide)) b21
  rw [read29,read30] at op22
  obtain ⟨s22,e22,l22,b22,h22,k22⟩ := write102 l21 b21 (reg 80 (by decide)) op22 bnd22
  have read31 := h22
  have read32 := (k22 53 (by decide)).trans ((k21 53 (by decide)).trans ((k20 53 (by decide)).trans ((k19 53 (by decide)).trans ((k18 53 (by decide)).trans ((k17 53 (by decide)).trans ((k16 53 (by decide)).trans ((k15 53 (by decide)).trans ((k14 53 (by decide)).trans ((k13 53 (by decide)).trans ((k12 53 (by decide)).trans ((k11 53 (by decide)).trans ((k10 53 (by decide)).trans ((k9 53 (by decide)).trans ((k8 53 (by decide)).trans ((k7 53 (by decide)).trans ((k6 53 (by decide)).trans ((k5 53 (by decide)).trans ((k4 53 (by decide)).trans ((k3 53 (by decide)).trans ((k2 53 (by decide)).trans ((k1 53 (by decide)).trans (v53))))))))))))))))))))))
  have op23 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=80) (b:=53) (reg 80 (by decide)) (reg 80 (by decide)) (reg 53 (by decide)) b22
  rw [read31,read32] at op23
  obtain ⟨s23,e23,l23,b23,h23,k23⟩ := write102 l22 b22 (reg 80 (by decide)) op23 bnd23
  have read33 := (k23 70 (by decide)).trans ((k22 70 (by decide)).trans ((k21 70 (by decide)).trans ((k20 70 (by decide)).trans ((k19 70 (by decide)).trans ((k18 70 (by decide)).trans ((k17 70 (by decide)).trans (read20)))))))
  have read34 := h23
  have op24 := evalRAMB_sub (i:=i) (m:=m) (f:=0) (a:=70) (b:=80) (reg 45 (by decide)) (reg 70 (by decide)) (reg 80 (by decide)) b23
  rw [read33,read34] at op24
  obtain ⟨s24,e24,l24,b24,h24,k24⟩ := write102 l23 b23 (reg 45 (by decide)) op24 bnd24
  have read35 := (k24 38 (by decide)).trans ((k23 38 (by decide)).trans ((k22 38 (by decide)).trans ((k21 38 (by decide)).trans ((k20 38 (by decide)).trans ((k19 38 (by decide)).trans ((k18 38 (by decide)).trans ((k17 38 (by decide)).trans (read19))))))))
  have read36 := h24
  have op25 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=38) (b:=45) (reg 45 (by decide)) (reg 38 (by decide)) (reg 45 (by decide)) b24
  rw [read35,read36] at op25
  obtain ⟨s25,e25,l25,b25,h25,k25⟩ := write102 l24 b24 (reg 45 (by decide)) op25 bnd25
  have read37 := (k25 72 (by decide)).trans ((k24 72 (by decide)).trans ((k23 72 (by decide)).trans ((k22 72 (by decide)).trans ((k21 72 (by decide)).trans ((k20 72 (by decide)).trans ((k19 72 (by decide)).trans ((k18 72 (by decide)).trans ((k17 72 (by decide)).trans ((k16 72 (by decide)).trans ((k15 72 (by decide)).trans ((k14 72 (by decide)).trans ((k13 72 (by decide)).trans (read12)))))))))))))
  have read38 := (k25 79 (by decide)).trans ((k24 79 (by decide)).trans ((k23 79 (by decide)).trans ((k22 79 (by decide)).trans (read30))))
  have op26 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=72) (b:=79) (reg 55 (by decide)) (reg 72 (by decide)) (reg 79 (by decide)) b25
  rw [read37,read38] at op26
  obtain ⟨s26,e26,l26,b26,h26,k26⟩ := write102 l25 b25 (reg 55 (by decide)) op26 bnd26
  have read39 := (k26 70 (by decide)).trans ((k25 70 (by decide)).trans ((k24 70 (by decide)).trans (read33)))
  have read40 := (k26 78 (by decide)).trans ((k25 78 (by decide)).trans ((k24 78 (by decide)).trans ((k23 78 (by decide)).trans ((k22 78 (by decide)).trans ((k21 78 (by decide)).trans ((k20 78 (by decide)).trans ((k19 78 (by decide)).trans ((k18 78 (by decide)).trans (read22)))))))))
  have op27 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=70) (b:=78) (reg 67 (by decide)) (reg 70 (by decide)) (reg 78 (by decide)) b26
  rw [read39,read40] at op27
  obtain ⟨s27,e27,l27,b27,h27,k27⟩ := write102 l26 b26 (reg 67 (by decide)) op27 bnd27
  have read41 := (k27 72 (by decide)).trans ((k26 72 (by decide)).trans (read37))
  have read42 := (k27 78 (by decide)).trans (read40)
  have op28 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=72) (b:=78) (reg 68 (by decide)) (reg 72 (by decide)) (reg 78 (by decide)) b27
  rw [read41,read42] at op28
  obtain ⟨s28,e28,l28,b28,h28,k28⟩ := write102 l27 b27 (reg 68 (by decide)) op28 bnd28
  have read43 := (k28 43 (by decide)).trans ((k27 43 (by decide)).trans ((k26 43 (by decide)).trans ((k25 43 (by decide)).trans ((k24 43 (by decide)).trans ((k23 43 (by decide)).trans ((k22 43 (by decide)).trans ((k21 43 (by decide)).trans ((k20 43 (by decide)).trans ((k19 43 (by decide)).trans ((k18 43 (by decide)).trans ((k17 43 (by decide)).trans ((k16 43 (by decide)).trans ((k15 43 (by decide)).trans ((k14 43 (by decide)).trans (read14)))))))))))))))
  have read44 := (k28 78 (by decide)).trans (read42)
  have op29 := evalRAMB_div (i:=i) (m:=m) (f:=0) (a:=43) (b:=78) (reg 69 (by decide)) (reg 43 (by decide)) (reg 78 (by decide)) b28
  rw [read43,read44] at op29
  obtain ⟨s29,e29,l29,b29,h29,k29⟩ := write102 l28 b28 (reg 69 (by decide)) op29 bnd29
  have read45 := (k29 73 (by decide)).trans ((k28 73 (by decide)).trans ((k27 73 (by decide)).trans ((k26 73 (by decide)).trans ((k25 73 (by decide)).trans ((k24 73 (by decide)).trans ((k23 73 (by decide)).trans ((k22 73 (by decide)).trans ((k21 73 (by decide)).trans ((k20 73 (by decide)).trans ((k19 73 (by decide)).trans ((k18 73 (by decide)).trans ((k17 73 (by decide)).trans ((k16 73 (by decide)).trans ((k15 73 (by decide)).trans ((k14 73 (by decide)).trans ((k13 73 (by decide)).trans ((k12 73 (by decide)).trans ((k11 73 (by decide)).trans ((k10 73 (by decide)).trans ((k9 73 (by decide)).trans ((k8 73 (by decide)).trans ((k7 73 (by decide)).trans ((k6 73 (by decide)).trans ((k5 73 (by decide)).trans (h4)))))))))))))))))))))))))
  have read46 := (k29 54 (by decide)).trans ((k28 54 (by decide)).trans ((k27 54 (by decide)).trans ((k26 54 (by decide)).trans ((k25 54 (by decide)).trans ((k24 54 (by decide)).trans ((k23 54 (by decide)).trans ((k22 54 (by decide)).trans ((k21 54 (by decide)).trans ((k20 54 (by decide)).trans ((k19 54 (by decide)).trans ((k18 54 (by decide)).trans ((k17 54 (by decide)).trans ((k16 54 (by decide)).trans ((k15 54 (by decide)).trans ((k14 54 (by decide)).trans ((k13 54 (by decide)).trans ((k12 54 (by decide)).trans ((k11 54 (by decide)).trans (read8)))))))))))))))))))
  have op30 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=73) (b:=54) (reg 47 (by decide)) (reg 73 (by decide)) (reg 54 (by decide)) b29
  rw [read45,read46] at op30
  obtain ⟨s30,e30,l30,b30,h30,k30⟩ := write102 l29 b29 (reg 47 (by decide)) op30 bnd30
  have read47 := (k30 71 (by decide)).trans ((k29 71 (by decide)).trans ((k28 71 (by decide)).trans ((k27 71 (by decide)).trans ((k26 71 (by decide)).trans ((k25 71 (by decide)).trans ((k24 71 (by decide)).trans ((k23 71 (by decide)).trans ((k22 71 (by decide)).trans (h21)))))))))
  have read48 := h30
  have op31 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=71) (b:=47) (reg 47 (by decide)) (reg 71 (by decide)) (reg 47 (by decide)) b30
  rw [read47,read48] at op31
  obtain ⟨s31,e31,l31,b31,h31,k31⟩ := write102 l30 b30 (reg 47 (by decide)) op31 bnd31
  have read49 := (k31 75 (by decide)).trans ((k30 75 (by decide)).trans ((k29 75 (by decide)).trans ((k28 75 (by decide)).trans ((k27 75 (by decide)).trans ((k26 75 (by decide)).trans ((k25 75 (by decide)).trans ((k24 75 (by decide)).trans ((k23 75 (by decide)).trans ((k22 75 (by decide)).trans ((k21 75 (by decide)).trans ((k20 75 (by decide)).trans ((k19 75 (by decide)).trans ((k18 75 (by decide)).trans ((k17 75 (by decide)).trans ((k16 75 (by decide)).trans ((k15 75 (by decide)).trans ((k14 75 (by decide)).trans ((k13 75 (by decide)).trans ((k12 75 (by decide)).trans ((k11 75 (by decide)).trans ((k10 75 (by decide)).trans ((k9 75 (by decide)).trans ((k8 75 (by decide)).trans ((k7 75 (by decide)).trans (h6)))))))))))))))))))))))))
  have read50 := (k31 52 (by decide)).trans ((k30 52 (by decide)).trans ((k29 52 (by decide)).trans ((k28 52 (by decide)).trans ((k27 52 (by decide)).trans ((k26 52 (by decide)).trans ((k25 52 (by decide)).trans ((k24 52 (by decide)).trans ((k23 52 (by decide)).trans ((k22 52 (by decide)).trans ((k21 52 (by decide)).trans ((k20 52 (by decide)).trans ((k19 52 (by decide)).trans ((k18 52 (by decide)).trans ((k17 52 (by decide)).trans ((k16 52 (by decide)).trans ((k15 52 (by decide)).trans ((k14 52 (by decide)).trans ((k13 52 (by decide)).trans ((k12 52 (by decide)).trans ((k11 52 (by decide)).trans ((k10 52 (by decide)).trans ((k9 52 (by decide)).trans ((k8 52 (by decide)).trans ((k7 52 (by decide)).trans ((k6 52 (by decide)).trans ((k5 52 (by decide)).trans ((k4 52 (by decide)).trans ((k3 52 (by decide)).trans ((k2 52 (by decide)).trans ((k1 52 (by decide)).trans (v52)))))))))))))))))))))))))))))))
  have op32 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=75) (b:=52) (reg 48 (by decide)) (reg 75 (by decide)) (reg 52 (by decide)) b31
  rw [read49,read50] at op32
  obtain ⟨s32,e32,l32,b32,h32,k32⟩ := write102 l31 b31 (reg 48 (by decide)) op32 bnd32
  have read51 := (k32 47 (by decide)).trans (h31)
  have read52 := h32
  have op33 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=47) (b:=48) (reg 48 (by decide)) (reg 47 (by decide)) (reg 48 (by decide)) b32
  rw [read51,read52] at op33
  obtain ⟨s33,e33,l33,b33,h33,k33⟩ := write102 l32 b32 (reg 48 (by decide)) op33 bnd33
  have read53 := (k33 21 (by decide)).trans ((k32 21 (by decide)).trans ((k31 21 (by decide)).trans ((k30 21 (by decide)).trans ((k29 21 (by decide)).trans ((k28 21 (by decide)).trans ((k27 21 (by decide)).trans ((k26 21 (by decide)).trans ((k25 21 (by decide)).trans ((k24 21 (by decide)).trans ((k23 21 (by decide)).trans ((k22 21 (by decide)).trans (read29))))))))))))
  have read54 := (k33 52 (by decide)).trans ((k32 52 (by decide)).trans (read50))
  have op34 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=52) (reg 49 (by decide)) (reg 21 (by decide)) (reg 52 (by decide)) b33
  rw [read53,read54] at op34
  obtain ⟨s34,e34,l34,b34,h34,k34⟩ := write102 l33 b33 (reg 49 (by decide)) op34 bnd34
  have read55 := (k34 48 (by decide)).trans (h33)
  have read56 := h34
  have op35 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=48) (b:=49) (reg 49 (by decide)) (reg 48 (by decide)) (reg 49 (by decide)) b34
  rw [read55,read56] at op35
  obtain ⟨s35,e35,l35,b35,h35,k35⟩ := write102 l34 b34 (reg 49 (by decide)) op35 bnd35
  have read57 := (k35 73 (by decide)).trans ((k34 73 (by decide)).trans ((k33 73 (by decide)).trans ((k32 73 (by decide)).trans ((k31 73 (by decide)).trans ((k30 73 (by decide)).trans (read45))))))
  have read58 := (k35 52 (by decide)).trans ((k34 52 (by decide)).trans (read54))
  have op36 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=73) (b:=52) (reg 50 (by decide)) (reg 73 (by decide)) (reg 52 (by decide)) b35
  rw [read57,read58] at op36
  obtain ⟨s36,e36,l36,b36,h36,k36⟩ := write102 l35 b35 (reg 50 (by decide)) op36 bnd36
  have read59 := (k36 48 (by decide)).trans ((k35 48 (by decide)).trans (read55))
  have read60 := h36
  have op37 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=48) (b:=50) (reg 50 (by decide)) (reg 48 (by decide)) (reg 50 (by decide)) b36
  rw [read59,read60] at op37
  obtain ⟨s37,e37,l37,b37,h37,k37⟩ := write102 l36 b36 (reg 50 (by decide)) op37 bnd37
  have read61 := (k37 74 (by decide)).trans ((k36 74 (by decide)).trans ((k35 74 (by decide)).trans ((k34 74 (by decide)).trans ((k33 74 (by decide)).trans ((k32 74 (by decide)).trans ((k31 74 (by decide)).trans ((k30 74 (by decide)).trans ((k29 74 (by decide)).trans ((k28 74 (by decide)).trans ((k27 74 (by decide)).trans ((k26 74 (by decide)).trans ((k25 74 (by decide)).trans ((k24 74 (by decide)).trans ((k23 74 (by decide)).trans ((k22 74 (by decide)).trans ((k21 74 (by decide)).trans ((k20 74 (by decide)).trans ((k19 74 (by decide)).trans ((k18 74 (by decide)).trans ((k17 74 (by decide)).trans ((k16 74 (by decide)).trans ((k15 74 (by decide)).trans ((k14 74 (by decide)).trans ((k13 74 (by decide)).trans ((k12 74 (by decide)).trans ((k11 74 (by decide)).trans ((k10 74 (by decide)).trans ((k9 74 (by decide)).trans ((k8 74 (by decide)).trans ((k7 74 (by decide)).trans ((k6 74 (by decide)).trans (h5))))))))))))))))))))))))))))))))
  have read62 := (k37 52 (by decide)).trans ((k36 52 (by decide)).trans (read58))
  have op38 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=74) (b:=52) (reg 51 (by decide)) (reg 74 (by decide)) (reg 52 (by decide)) b37
  rw [read61,read62] at op38
  obtain ⟨s38,e38,l38,b38,h38,k38⟩ := write102 l37 b37 (reg 51 (by decide)) op38 bnd38
  have read63 := (k38 48 (by decide)).trans ((k37 48 (by decide)).trans (read59))
  have read64 := h38
  have op39 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=48) (b:=51) (reg 51 (by decide)) (reg 48 (by decide)) (reg 51 (by decide)) b38
  rw [read63,read64] at op39
  obtain ⟨s39,e39,l39,b39,h39,k39⟩ := write102 l38 b38 (reg 51 (by decide)) op39 bnd39
  have read65 := (k39 73 (by decide)).trans ((k38 73 (by decide)).trans ((k37 73 (by decide)).trans ((k36 73 (by decide)).trans (read57))))
  have read66 := (k39 66 (by decide)).trans ((k38 66 (by decide)).trans ((k37 66 (by decide)).trans ((k36 66 (by decide)).trans ((k35 66 (by decide)).trans ((k34 66 (by decide)).trans ((k33 66 (by decide)).trans ((k32 66 (by decide)).trans ((k31 66 (by decide)).trans ((k30 66 (by decide)).trans ((k29 66 (by decide)).trans ((k28 66 (by decide)).trans ((k27 66 (by decide)).trans ((k26 66 (by decide)).trans ((k25 66 (by decide)).trans ((k24 66 (by decide)).trans ((k23 66 (by decide)).trans ((k22 66 (by decide)).trans ((k21 66 (by decide)).trans ((k20 66 (by decide)).trans ((k19 66 (by decide)).trans ((k18 66 (by decide)).trans ((k17 66 (by decide)).trans ((k16 66 (by decide)).trans ((k15 66 (by decide)).trans ((k14 66 (by decide)).trans ((k13 66 (by decide)).trans ((k12 66 (by decide)).trans ((k11 66 (by decide)).trans ((k10 66 (by decide)).trans (read6))))))))))))))))))))))))))))))
  have op40 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=73) (b:=66) (reg 59 (by decide)) (reg 73 (by decide)) (reg 66 (by decide)) b39
  rw [read65,read66] at op40
  obtain ⟨s40,e40,l40,b40,h40,k40⟩ := write102 l39 b39 (reg 59 (by decide)) op40 bnd40
  have read67 := (k40 71 (by decide)).trans ((k39 71 (by decide)).trans ((k38 71 (by decide)).trans ((k37 71 (by decide)).trans ((k36 71 (by decide)).trans ((k35 71 (by decide)).trans ((k34 71 (by decide)).trans ((k33 71 (by decide)).trans ((k32 71 (by decide)).trans ((k31 71 (by decide)).trans (read47))))))))))
  have read68 := h40
  have op41 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=71) (b:=59) (reg 59 (by decide)) (reg 71 (by decide)) (reg 59 (by decide)) b40
  rw [read67,read68] at op41
  obtain ⟨s41,e41,l41,b41,h41,k41⟩ := write102 l40 b40 (reg 59 (by decide)) op41 bnd41
  have read69 := (k41 75 (by decide)).trans ((k40 75 (by decide)).trans ((k39 75 (by decide)).trans ((k38 75 (by decide)).trans ((k37 75 (by decide)).trans ((k36 75 (by decide)).trans ((k35 75 (by decide)).trans ((k34 75 (by decide)).trans ((k33 75 (by decide)).trans ((k32 75 (by decide)).trans (read49))))))))))
  have read70 := (k41 64 (by decide)).trans ((k40 64 (by decide)).trans ((k39 64 (by decide)).trans ((k38 64 (by decide)).trans ((k37 64 (by decide)).trans ((k36 64 (by decide)).trans ((k35 64 (by decide)).trans ((k34 64 (by decide)).trans ((k33 64 (by decide)).trans ((k32 64 (by decide)).trans ((k31 64 (by decide)).trans ((k30 64 (by decide)).trans ((k29 64 (by decide)).trans ((k28 64 (by decide)).trans ((k27 64 (by decide)).trans ((k26 64 (by decide)).trans ((k25 64 (by decide)).trans ((k24 64 (by decide)).trans ((k23 64 (by decide)).trans ((k22 64 (by decide)).trans ((k21 64 (by decide)).trans ((k20 64 (by decide)).trans ((k19 64 (by decide)).trans ((k18 64 (by decide)).trans ((k17 64 (by decide)).trans ((k16 64 (by decide)).trans ((k15 64 (by decide)).trans ((k14 64 (by decide)).trans ((k13 64 (by decide)).trans ((k12 64 (by decide)).trans ((k11 64 (by decide)).trans ((k10 64 (by decide)).trans ((k9 64 (by decide)).trans ((k8 64 (by decide)).trans ((k7 64 (by decide)).trans ((k6 64 (by decide)).trans ((k5 64 (by decide)).trans ((k4 64 (by decide)).trans ((k3 64 (by decide)).trans ((k2 64 (by decide)).trans ((k1 64 (by decide)).trans (v64)))))))))))))))))))))))))))))))))))))))))
  have op42 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=75) (b:=64) (reg 60 (by decide)) (reg 75 (by decide)) (reg 64 (by decide)) b41
  rw [read69,read70] at op42
  obtain ⟨s42,e42,l42,b42,h42,k42⟩ := write102 l41 b41 (reg 60 (by decide)) op42 bnd42
  have read71 := (k42 59 (by decide)).trans (h41)
  have read72 := h42
  have op43 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=59) (b:=60) (reg 60 (by decide)) (reg 59 (by decide)) (reg 60 (by decide)) b42
  rw [read71,read72] at op43
  obtain ⟨s43,e43,l43,b43,h43,k43⟩ := write102 l42 b42 (reg 60 (by decide)) op43 bnd43
  have read73 := (k43 21 (by decide)).trans ((k42 21 (by decide)).trans ((k41 21 (by decide)).trans ((k40 21 (by decide)).trans ((k39 21 (by decide)).trans ((k38 21 (by decide)).trans ((k37 21 (by decide)).trans ((k36 21 (by decide)).trans ((k35 21 (by decide)).trans ((k34 21 (by decide)).trans (read53))))))))))
  have read74 := (k43 64 (by decide)).trans ((k42 64 (by decide)).trans (read70))
  have op44 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=21) (b:=64) (reg 61 (by decide)) (reg 21 (by decide)) (reg 64 (by decide)) b43
  rw [read73,read74] at op44
  obtain ⟨s44,e44,l44,b44,h44,k44⟩ := write102 l43 b43 (reg 61 (by decide)) op44 bnd44
  have read75 := (k44 60 (by decide)).trans (h43)
  have read76 := h44
  have op45 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=60) (b:=61) (reg 61 (by decide)) (reg 60 (by decide)) (reg 61 (by decide)) b44
  rw [read75,read76] at op45
  obtain ⟨s45,e45,l45,b45,h45,k45⟩ := write102 l44 b44 (reg 61 (by decide)) op45 bnd45
  have read77 := (k45 73 (by decide)).trans ((k44 73 (by decide)).trans ((k43 73 (by decide)).trans ((k42 73 (by decide)).trans ((k41 73 (by decide)).trans ((k40 73 (by decide)).trans (read65))))))
  have read78 := (k45 64 (by decide)).trans ((k44 64 (by decide)).trans (read74))
  have op46 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=73) (b:=64) (reg 62 (by decide)) (reg 73 (by decide)) (reg 64 (by decide)) b45
  rw [read77,read78] at op46
  obtain ⟨s46,e46,l46,b46,h46,k46⟩ := write102 l45 b45 (reg 62 (by decide)) op46 bnd46
  have read79 := (k46 60 (by decide)).trans ((k45 60 (by decide)).trans (read75))
  have read80 := h46
  have op47 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=60) (b:=62) (reg 62 (by decide)) (reg 60 (by decide)) (reg 62 (by decide)) b46
  rw [read79,read80] at op47
  obtain ⟨s47,e47,l47,b47,h47,k47⟩ := write102 l46 b46 (reg 62 (by decide)) op47 bnd47
  have read81 := (k47 74 (by decide)).trans ((k46 74 (by decide)).trans ((k45 74 (by decide)).trans ((k44 74 (by decide)).trans ((k43 74 (by decide)).trans ((k42 74 (by decide)).trans ((k41 74 (by decide)).trans ((k40 74 (by decide)).trans ((k39 74 (by decide)).trans ((k38 74 (by decide)).trans (read61))))))))))
  have read82 := (k47 64 (by decide)).trans ((k46 64 (by decide)).trans (read78))
  have op48 := evalRAMB_mul (i:=i) (m:=m) (f:=0) (a:=74) (b:=64) (reg 63 (by decide)) (reg 74 (by decide)) (reg 64 (by decide)) b47
  rw [read81,read82] at op48
  obtain ⟨s48,e48,l48,b48,h48,k48⟩ := write102 l47 b47 (reg 63 (by decide)) op48 bnd48
  have read83 := (k48 60 (by decide)).trans ((k47 60 (by decide)).trans (read79))
  have read84 := h48
  have op49 := evalRAMB_add (i:=i) (m:=m) (f:=0) (a:=60) (b:=63) (reg 63 (by decide)) (reg 60 (by decide)) (reg 63 (by decide)) b48
  rw [read83,read84] at op49
  obtain ⟨s49,e49,l49,b49,h49,k49⟩ := write102 l48 b48 (reg 63 (by decide)) op49 bnd49
  have read85 := (k49 18 (by decide)).trans ((k48 18 (by decide)).trans ((k47 18 (by decide)).trans ((k46 18 (by decide)).trans ((k45 18 (by decide)).trans ((k44 18 (by decide)).trans ((k43 18 (by decide)).trans ((k42 18 (by decide)).trans ((k41 18 (by decide)).trans ((k40 18 (by decide)).trans ((k39 18 (by decide)).trans ((k38 18 (by decide)).trans ((k37 18 (by decide)).trans ((k36 18 (by decide)).trans ((k35 18 (by decide)).trans ((k34 18 (by decide)).trans ((k33 18 (by decide)).trans ((k32 18 (by decide)).trans ((k31 18 (by decide)).trans ((k30 18 (by decide)).trans ((k29 18 (by decide)).trans ((k28 18 (by decide)).trans ((k27 18 (by decide)).trans ((k26 18 (by decide)).trans ((k25 18 (by decide)).trans ((k24 18 (by decide)).trans ((k23 18 (by decide)).trans ((k22 18 (by decide)).trans ((k21 18 (by decide)).trans ((k20 18 (by decide)).trans ((k19 18 (by decide)).trans ((k18 18 (by decide)).trans ((k17 18 (by decide)).trans ((k16 18 (by decide)).trans ((k15 18 (by decide)).trans ((k14 18 (by decide)).trans ((k13 18 (by decide)).trans (read11)))))))))))))))))))))))))))))))))))))
  have read86 := (k49 19 (by decide)).trans ((k48 19 (by decide)).trans ((k47 19 (by decide)).trans ((k46 19 (by decide)).trans ((k45 19 (by decide)).trans ((k44 19 (by decide)).trans ((k43 19 (by decide)).trans ((k42 19 (by decide)).trans ((k41 19 (by decide)).trans ((k40 19 (by decide)).trans ((k39 19 (by decide)).trans ((k38 19 (by decide)).trans ((k37 19 (by decide)).trans ((k36 19 (by decide)).trans ((k35 19 (by decide)).trans ((k34 19 (by decide)).trans ((k33 19 (by decide)).trans ((k32 19 (by decide)).trans ((k31 19 (by decide)).trans ((k30 19 (by decide)).trans ((k29 19 (by decide)).trans ((k28 19 (by decide)).trans ((k27 19 (by decide)).trans ((k26 19 (by decide)).trans ((k25 19 (by decide)).trans ((k24 19 (by decide)).trans ((k23 19 (by decide)).trans ((k22 19 (by decide)).trans ((k21 19 (by decide)).trans ((k20 19 (by decide)).trans ((k19 19 (by decide)).trans ((k18 19 (by decide)).trans ((k17 19 (by decide)).trans ((k16 19 (by decide)).trans ((k15 19 (by decide)).trans ((k14 19 (by decide)).trans (read13))))))))))))))))))))))))))))))))))))
  have read87 := (k49 45 (by decide)).trans ((k48 45 (by decide)).trans ((k47 45 (by decide)).trans ((k46 45 (by decide)).trans ((k45 45 (by decide)).trans ((k44 45 (by decide)).trans ((k43 45 (by decide)).trans ((k42 45 (by decide)).trans ((k41 45 (by decide)).trans ((k40 45 (by decide)).trans ((k39 45 (by decide)).trans ((k38 45 (by decide)).trans ((k37 45 (by decide)).trans ((k36 45 (by decide)).trans ((k35 45 (by decide)).trans ((k34 45 (by decide)).trans ((k33 45 (by decide)).trans ((k32 45 (by decide)).trans ((k31 45 (by decide)).trans ((k30 45 (by decide)).trans ((k29 45 (by decide)).trans ((k28 45 (by decide)).trans ((k27 45 (by decide)).trans ((k26 45 (by decide)).trans (h25))))))))))))))))))))))))
  have read88 := (k49 46 (by decide)).trans ((k48 46 (by decide)).trans ((k47 46 (by decide)).trans ((k46 46 (by decide)).trans ((k45 46 (by decide)).trans ((k44 46 (by decide)).trans ((k43 46 (by decide)).trans ((k42 46 (by decide)).trans ((k41 46 (by decide)).trans ((k40 46 (by decide)).trans ((k39 46 (by decide)).trans ((k38 46 (by decide)).trans ((k37 46 (by decide)).trans ((k36 46 (by decide)).trans ((k35 46 (by decide)).trans ((k34 46 (by decide)).trans ((k33 46 (by decide)).trans ((k32 46 (by decide)).trans ((k31 46 (by decide)).trans ((k30 46 (by decide)).trans ((k29 46 (by decide)).trans ((k28 46 (by decide)).trans ((k27 46 (by decide)).trans ((k26 46 (by decide)).trans ((k25 46 (by decide)).trans ((k24 46 (by decide)).trans ((k23 46 (by decide)).trans ((k22 46 (by decide)).trans ((k21 46 (by decide)).trans ((k20 46 (by decide)).trans (read25))))))))))))))))))))))))))))))
  have read89 := (k49 47 (by decide)).trans ((k48 47 (by decide)).trans ((k47 47 (by decide)).trans ((k46 47 (by decide)).trans ((k45 47 (by decide)).trans ((k44 47 (by decide)).trans ((k43 47 (by decide)).trans ((k42 47 (by decide)).trans ((k41 47 (by decide)).trans ((k40 47 (by decide)).trans ((k39 47 (by decide)).trans ((k38 47 (by decide)).trans ((k37 47 (by decide)).trans ((k36 47 (by decide)).trans ((k35 47 (by decide)).trans ((k34 47 (by decide)).trans ((k33 47 (by decide)).trans (read51)))))))))))))))))
  have read90 := (k49 48 (by decide)).trans ((k48 48 (by decide)).trans ((k47 48 (by decide)).trans ((k46 48 (by decide)).trans ((k45 48 (by decide)).trans ((k44 48 (by decide)).trans ((k43 48 (by decide)).trans ((k42 48 (by decide)).trans ((k41 48 (by decide)).trans ((k40 48 (by decide)).trans ((k39 48 (by decide)).trans (read63)))))))))))
  have read91 := (k49 49 (by decide)).trans ((k48 49 (by decide)).trans ((k47 49 (by decide)).trans ((k46 49 (by decide)).trans ((k45 49 (by decide)).trans ((k44 49 (by decide)).trans ((k43 49 (by decide)).trans ((k42 49 (by decide)).trans ((k41 49 (by decide)).trans ((k40 49 (by decide)).trans ((k39 49 (by decide)).trans ((k38 49 (by decide)).trans ((k37 49 (by decide)).trans ((k36 49 (by decide)).trans (h35))))))))))))))
  have read92 := (k49 50 (by decide)).trans ((k48 50 (by decide)).trans ((k47 50 (by decide)).trans ((k46 50 (by decide)).trans ((k45 50 (by decide)).trans ((k44 50 (by decide)).trans ((k43 50 (by decide)).trans ((k42 50 (by decide)).trans ((k41 50 (by decide)).trans ((k40 50 (by decide)).trans ((k39 50 (by decide)).trans ((k38 50 (by decide)).trans (h37))))))))))))
  have read93 := (k49 51 (by decide)).trans ((k48 51 (by decide)).trans ((k47 51 (by decide)).trans ((k46 51 (by decide)).trans ((k45 51 (by decide)).trans ((k44 51 (by decide)).trans ((k43 51 (by decide)).trans ((k42 51 (by decide)).trans ((k41 51 (by decide)).trans ((k40 51 (by decide)).trans (h39))))))))))
  have read94 := (k49 52 (by decide)).trans ((k48 52 (by decide)).trans ((k47 52 (by decide)).trans ((k46 52 (by decide)).trans ((k45 52 (by decide)).trans ((k44 52 (by decide)).trans ((k43 52 (by decide)).trans ((k42 52 (by decide)).trans ((k41 52 (by decide)).trans ((k40 52 (by decide)).trans ((k39 52 (by decide)).trans ((k38 52 (by decide)).trans (read62))))))))))))
  have read95 := (k49 53 (by decide)).trans ((k48 53 (by decide)).trans ((k47 53 (by decide)).trans ((k46 53 (by decide)).trans ((k45 53 (by decide)).trans ((k44 53 (by decide)).trans ((k43 53 (by decide)).trans ((k42 53 (by decide)).trans ((k41 53 (by decide)).trans ((k40 53 (by decide)).trans ((k39 53 (by decide)).trans ((k38 53 (by decide)).trans ((k37 53 (by decide)).trans ((k36 53 (by decide)).trans ((k35 53 (by decide)).trans ((k34 53 (by decide)).trans ((k33 53 (by decide)).trans ((k32 53 (by decide)).trans ((k31 53 (by decide)).trans ((k30 53 (by decide)).trans ((k29 53 (by decide)).trans ((k28 53 (by decide)).trans ((k27 53 (by decide)).trans ((k26 53 (by decide)).trans ((k25 53 (by decide)).trans ((k24 53 (by decide)).trans ((k23 53 (by decide)).trans (read32)))))))))))))))))))))))))))
  have read96 := (k49 54 (by decide)).trans ((k48 54 (by decide)).trans ((k47 54 (by decide)).trans ((k46 54 (by decide)).trans ((k45 54 (by decide)).trans ((k44 54 (by decide)).trans ((k43 54 (by decide)).trans ((k42 54 (by decide)).trans ((k41 54 (by decide)).trans ((k40 54 (by decide)).trans ((k39 54 (by decide)).trans ((k38 54 (by decide)).trans ((k37 54 (by decide)).trans ((k36 54 (by decide)).trans ((k35 54 (by decide)).trans ((k34 54 (by decide)).trans ((k33 54 (by decide)).trans ((k32 54 (by decide)).trans ((k31 54 (by decide)).trans ((k30 54 (by decide)).trans (read46))))))))))))))))))))
  have read97 := (k49 55 (by decide)).trans ((k48 55 (by decide)).trans ((k47 55 (by decide)).trans ((k46 55 (by decide)).trans ((k45 55 (by decide)).trans ((k44 55 (by decide)).trans ((k43 55 (by decide)).trans ((k42 55 (by decide)).trans ((k41 55 (by decide)).trans ((k40 55 (by decide)).trans ((k39 55 (by decide)).trans ((k38 55 (by decide)).trans ((k37 55 (by decide)).trans ((k36 55 (by decide)).trans ((k35 55 (by decide)).trans ((k34 55 (by decide)).trans ((k33 55 (by decide)).trans ((k32 55 (by decide)).trans ((k31 55 (by decide)).trans ((k30 55 (by decide)).trans ((k29 55 (by decide)).trans ((k28 55 (by decide)).trans ((k27 55 (by decide)).trans (h26)))))))))))))))))))))))
  have read98 := (k49 56 (by decide)).trans ((k48 56 (by decide)).trans ((k47 56 (by decide)).trans ((k46 56 (by decide)).trans ((k45 56 (by decide)).trans ((k44 56 (by decide)).trans ((k43 56 (by decide)).trans ((k42 56 (by decide)).trans ((k41 56 (by decide)).trans ((k40 56 (by decide)).trans ((k39 56 (by decide)).trans ((k38 56 (by decide)).trans ((k37 56 (by decide)).trans ((k36 56 (by decide)).trans ((k35 56 (by decide)).trans ((k34 56 (by decide)).trans ((k33 56 (by decide)).trans ((k32 56 (by decide)).trans ((k31 56 (by decide)).trans ((k30 56 (by decide)).trans ((k29 56 (by decide)).trans ((k28 56 (by decide)).trans ((k27 56 (by decide)).trans ((k26 56 (by decide)).trans ((k25 56 (by decide)).trans ((k24 56 (by decide)).trans ((k23 56 (by decide)).trans ((k22 56 (by decide)).trans ((k21 56 (by decide)).trans (read28)))))))))))))))))))))))))))))
  have read99 := (k49 57 (by decide)).trans ((k48 57 (by decide)).trans ((k47 57 (by decide)).trans ((k46 57 (by decide)).trans ((k45 57 (by decide)).trans ((k44 57 (by decide)).trans ((k43 57 (by decide)).trans ((k42 57 (by decide)).trans ((k41 57 (by decide)).trans ((k40 57 (by decide)).trans ((k39 57 (by decide)).trans ((k38 57 (by decide)).trans ((k37 57 (by decide)).trans ((k36 57 (by decide)).trans ((k35 57 (by decide)).trans ((k34 57 (by decide)).trans ((k33 57 (by decide)).trans ((k32 57 (by decide)).trans ((k31 57 (by decide)).trans ((k30 57 (by decide)).trans ((k29 57 (by decide)).trans ((k28 57 (by decide)).trans ((k27 57 (by decide)).trans ((k26 57 (by decide)).trans ((k25 57 (by decide)).trans ((k24 57 (by decide)).trans ((k23 57 (by decide)).trans ((k22 57 (by decide)).trans ((k21 57 (by decide)).trans ((k20 57 (by decide)).trans ((k19 57 (by decide)).trans ((k18 57 (by decide)).trans ((k17 57 (by decide)).trans (h16)))))))))))))))))))))))))))))))))
  have read100 := (k49 58 (by decide)).trans ((k48 58 (by decide)).trans ((k47 58 (by decide)).trans ((k46 58 (by decide)).trans ((k45 58 (by decide)).trans ((k44 58 (by decide)).trans ((k43 58 (by decide)).trans ((k42 58 (by decide)).trans ((k41 58 (by decide)).trans ((k40 58 (by decide)).trans ((k39 58 (by decide)).trans ((k38 58 (by decide)).trans ((k37 58 (by decide)).trans ((k36 58 (by decide)).trans ((k35 58 (by decide)).trans ((k34 58 (by decide)).trans ((k33 58 (by decide)).trans ((k32 58 (by decide)).trans ((k31 58 (by decide)).trans ((k30 58 (by decide)).trans ((k29 58 (by decide)).trans ((k28 58 (by decide)).trans ((k27 58 (by decide)).trans ((k26 58 (by decide)).trans ((k25 58 (by decide)).trans ((k24 58 (by decide)).trans ((k23 58 (by decide)).trans ((k22 58 (by decide)).trans ((k21 58 (by decide)).trans (read27)))))))))))))))))))))))))))))
  have read101 := (k49 59 (by decide)).trans ((k48 59 (by decide)).trans ((k47 59 (by decide)).trans ((k46 59 (by decide)).trans ((k45 59 (by decide)).trans ((k44 59 (by decide)).trans ((k43 59 (by decide)).trans (read71)))))))
  have read102 := (k49 60 (by decide)).trans (read83)
  have read103 := (k49 61 (by decide)).trans ((k48 61 (by decide)).trans ((k47 61 (by decide)).trans ((k46 61 (by decide)).trans (h45))))
  have read104 := (k49 62 (by decide)).trans ((k48 62 (by decide)).trans (h47))
  have read105 := h49
  have read106 := (k49 64 (by decide)).trans ((k48 64 (by decide)).trans (read82))
  have read107 := (k49 65 (by decide)).trans ((k48 65 (by decide)).trans ((k47 65 (by decide)).trans ((k46 65 (by decide)).trans ((k45 65 (by decide)).trans ((k44 65 (by decide)).trans ((k43 65 (by decide)).trans ((k42 65 (by decide)).trans ((k41 65 (by decide)).trans ((k40 65 (by decide)).trans ((k39 65 (by decide)).trans ((k38 65 (by decide)).trans ((k37 65 (by decide)).trans ((k36 65 (by decide)).trans ((k35 65 (by decide)).trans ((k34 65 (by decide)).trans ((k33 65 (by decide)).trans ((k32 65 (by decide)).trans ((k31 65 (by decide)).trans ((k30 65 (by decide)).trans ((k29 65 (by decide)).trans ((k28 65 (by decide)).trans ((k27 65 (by decide)).trans ((k26 65 (by decide)).trans ((k25 65 (by decide)).trans ((k24 65 (by decide)).trans ((k23 65 (by decide)).trans ((k22 65 (by decide)).trans ((k21 65 (by decide)).trans ((k20 65 (by decide)).trans ((k19 65 (by decide)).trans (read24)))))))))))))))))))))))))))))))
  have read108 := (k49 66 (by decide)).trans ((k48 66 (by decide)).trans ((k47 66 (by decide)).trans ((k46 66 (by decide)).trans ((k45 66 (by decide)).trans ((k44 66 (by decide)).trans ((k43 66 (by decide)).trans ((k42 66 (by decide)).trans ((k41 66 (by decide)).trans ((k40 66 (by decide)).trans (read66))))))))))
  have read109 := (k49 67 (by decide)).trans ((k48 67 (by decide)).trans ((k47 67 (by decide)).trans ((k46 67 (by decide)).trans ((k45 67 (by decide)).trans ((k44 67 (by decide)).trans ((k43 67 (by decide)).trans ((k42 67 (by decide)).trans ((k41 67 (by decide)).trans ((k40 67 (by decide)).trans ((k39 67 (by decide)).trans ((k38 67 (by decide)).trans ((k37 67 (by decide)).trans ((k36 67 (by decide)).trans ((k35 67 (by decide)).trans ((k34 67 (by decide)).trans ((k33 67 (by decide)).trans ((k32 67 (by decide)).trans ((k31 67 (by decide)).trans ((k30 67 (by decide)).trans ((k29 67 (by decide)).trans ((k28 67 (by decide)).trans (h27))))))))))))))))))))))
  have read110 := (k49 68 (by decide)).trans ((k48 68 (by decide)).trans ((k47 68 (by decide)).trans ((k46 68 (by decide)).trans ((k45 68 (by decide)).trans ((k44 68 (by decide)).trans ((k43 68 (by decide)).trans ((k42 68 (by decide)).trans ((k41 68 (by decide)).trans ((k40 68 (by decide)).trans ((k39 68 (by decide)).trans ((k38 68 (by decide)).trans ((k37 68 (by decide)).trans ((k36 68 (by decide)).trans ((k35 68 (by decide)).trans ((k34 68 (by decide)).trans ((k33 68 (by decide)).trans ((k32 68 (by decide)).trans ((k31 68 (by decide)).trans ((k30 68 (by decide)).trans ((k29 68 (by decide)).trans (h28)))))))))))))))))))))
  have read111 := (k49 69 (by decide)).trans ((k48 69 (by decide)).trans ((k47 69 (by decide)).trans ((k46 69 (by decide)).trans ((k45 69 (by decide)).trans ((k44 69 (by decide)).trans ((k43 69 (by decide)).trans ((k42 69 (by decide)).trans ((k41 69 (by decide)).trans ((k40 69 (by decide)).trans ((k39 69 (by decide)).trans ((k38 69 (by decide)).trans ((k37 69 (by decide)).trans ((k36 69 (by decide)).trans ((k35 69 (by decide)).trans ((k34 69 (by decide)).trans ((k33 69 (by decide)).trans ((k32 69 (by decide)).trans ((k31 69 (by decide)).trans ((k30 69 (by decide)).trans (h29))))))))))))))))))))
  have read112 := (k49 70 (by decide)).trans ((k48 70 (by decide)).trans ((k47 70 (by decide)).trans ((k46 70 (by decide)).trans ((k45 70 (by decide)).trans ((k44 70 (by decide)).trans ((k43 70 (by decide)).trans ((k42 70 (by decide)).trans ((k41 70 (by decide)).trans ((k40 70 (by decide)).trans ((k39 70 (by decide)).trans ((k38 70 (by decide)).trans ((k37 70 (by decide)).trans ((k36 70 (by decide)).trans ((k35 70 (by decide)).trans ((k34 70 (by decide)).trans ((k33 70 (by decide)).trans ((k32 70 (by decide)).trans ((k31 70 (by decide)).trans ((k30 70 (by decide)).trans ((k29 70 (by decide)).trans ((k28 70 (by decide)).trans ((k27 70 (by decide)).trans (read39)))))))))))))))))))))))
  have read113 := (k49 71 (by decide)).trans ((k48 71 (by decide)).trans ((k47 71 (by decide)).trans ((k46 71 (by decide)).trans ((k45 71 (by decide)).trans ((k44 71 (by decide)).trans ((k43 71 (by decide)).trans ((k42 71 (by decide)).trans ((k41 71 (by decide)).trans (read67)))))))))
  have read114 := (k49 3 (by decide)).trans ((k48 3 (by decide)).trans ((k47 3 (by decide)).trans ((k46 3 (by decide)).trans ((k45 3 (by decide)).trans ((k44 3 (by decide)).trans ((k43 3 (by decide)).trans ((k42 3 (by decide)).trans ((k41 3 (by decide)).trans ((k40 3 (by decide)).trans ((k39 3 (by decide)).trans ((k38 3 (by decide)).trans ((k37 3 (by decide)).trans ((k36 3 (by decide)).trans ((k35 3 (by decide)).trans ((k34 3 (by decide)).trans ((k33 3 (by decide)).trans ((k32 3 (by decide)).trans ((k31 3 (by decide)).trans ((k30 3 (by decide)).trans ((k29 3 (by decide)).trans ((k28 3 (by decide)).trans ((k27 3 (by decide)).trans ((k26 3 (by decide)).trans ((k25 3 (by decide)).trans ((k24 3 (by decide)).trans ((k23 3 (by decide)).trans ((k22 3 (by decide)).trans ((k21 3 (by decide)).trans ((k20 3 (by decide)).trans ((k19 3 (by decide)).trans ((k18 3 (by decide)).trans ((k17 3 (by decide)).trans ((k16 3 (by decide)).trans ((k15 3 (by decide)).trans ((k14 3 (by decide)).trans ((k13 3 (by decide)).trans ((k12 3 (by decide)).trans ((k11 3 (by decide)).trans ((k10 3 (by decide)).trans ((k9 3 (by decide)).trans ((k8 3 (by decide)).trans ((k7 3 (by decide)).trans ((k6 3 (by decide)).trans ((k5 3 (by decide)).trans ((k4 3 (by decide)).trans ((k3 3 (by decide)).trans ((k2 3 (by decide)).trans (h1))))))))))))))))))))))))))))))))))))))))))))))))
  have read115 := (k49 21 (by decide)).trans ((k48 21 (by decide)).trans ((k47 21 (by decide)).trans ((k46 21 (by decide)).trans ((k45 21 (by decide)).trans ((k44 21 (by decide)).trans (read73))))))
  have read116 := (k49 28 (by decide)).trans ((k48 28 (by decide)).trans ((k47 28 (by decide)).trans ((k46 28 (by decide)).trans ((k45 28 (by decide)).trans ((k44 28 (by decide)).trans ((k43 28 (by decide)).trans ((k42 28 (by decide)).trans ((k41 28 (by decide)).trans ((k40 28 (by decide)).trans ((k39 28 (by decide)).trans ((k38 28 (by decide)).trans ((k37 28 (by decide)).trans ((k36 28 (by decide)).trans ((k35 28 (by decide)).trans ((k34 28 (by decide)).trans ((k33 28 (by decide)).trans ((k32 28 (by decide)).trans ((k31 28 (by decide)).trans ((k30 28 (by decide)).trans ((k29 28 (by decide)).trans ((k28 28 (by decide)).trans ((k27 28 (by decide)).trans ((k26 28 (by decide)).trans ((k25 28 (by decide)).trans ((k24 28 (by decide)).trans ((k23 28 (by decide)).trans ((k22 28 (by decide)).trans ((k21 28 (by decide)).trans ((k20 28 (by decide)).trans ((k19 28 (by decide)).trans ((k18 28 (by decide)).trans ((k17 28 (by decide)).trans ((k16 28 (by decide)).trans ((k15 28 (by decide)).trans ((k14 28 (by decide)).trans ((k13 28 (by decide)).trans ((k12 28 (by decide)).trans ((k11 28 (by decide)).trans ((k10 28 (by decide)).trans ((k9 28 (by decide)).trans ((k8 28 (by decide)).trans ((k7 28 (by decide)).trans ((k6 28 (by decide)).trans ((k5 28 (by decide)).trans ((k4 28 (by decide)).trans (h3))))))))))))))))))))))))))))))))))))))))))))))
  have read117 := (k49 38 (by decide)).trans ((k48 38 (by decide)).trans ((k47 38 (by decide)).trans ((k46 38 (by decide)).trans ((k45 38 (by decide)).trans ((k44 38 (by decide)).trans ((k43 38 (by decide)).trans ((k42 38 (by decide)).trans ((k41 38 (by decide)).trans ((k40 38 (by decide)).trans ((k39 38 (by decide)).trans ((k38 38 (by decide)).trans ((k37 38 (by decide)).trans ((k36 38 (by decide)).trans ((k35 38 (by decide)).trans ((k34 38 (by decide)).trans ((k33 38 (by decide)).trans ((k32 38 (by decide)).trans ((k31 38 (by decide)).trans ((k30 38 (by decide)).trans ((k29 38 (by decide)).trans ((k28 38 (by decide)).trans ((k27 38 (by decide)).trans ((k26 38 (by decide)).trans ((k25 38 (by decide)).trans (read35)))))))))))))))))))))))))
  have read118 := (k49 39 (by decide)).trans ((k48 39 (by decide)).trans ((k47 39 (by decide)).trans ((k46 39 (by decide)).trans ((k45 39 (by decide)).trans ((k44 39 (by decide)).trans ((k43 39 (by decide)).trans ((k42 39 (by decide)).trans ((k41 39 (by decide)).trans ((k40 39 (by decide)).trans ((k39 39 (by decide)).trans ((k38 39 (by decide)).trans ((k37 39 (by decide)).trans ((k36 39 (by decide)).trans ((k35 39 (by decide)).trans ((k34 39 (by decide)).trans ((k33 39 (by decide)).trans ((k32 39 (by decide)).trans ((k31 39 (by decide)).trans ((k30 39 (by decide)).trans ((k29 39 (by decide)).trans ((k28 39 (by decide)).trans ((k27 39 (by decide)).trans ((k26 39 (by decide)).trans ((k25 39 (by decide)).trans ((k24 39 (by decide)).trans ((k23 39 (by decide)).trans ((k22 39 (by decide)).trans ((k21 39 (by decide)).trans ((k20 39 (by decide)).trans ((k19 39 (by decide)).trans ((k18 39 (by decide)).trans ((k17 39 (by decide)).trans ((k16 39 (by decide)).trans (read17))))))))))))))))))))))))))))))))))
  have read119 := (k49 40 (by decide)).trans ((k48 40 (by decide)).trans ((k47 40 (by decide)).trans ((k46 40 (by decide)).trans ((k45 40 (by decide)).trans ((k44 40 (by decide)).trans ((k43 40 (by decide)).trans ((k42 40 (by decide)).trans ((k41 40 (by decide)).trans ((k40 40 (by decide)).trans ((k39 40 (by decide)).trans ((k38 40 (by decide)).trans ((k37 40 (by decide)).trans ((k36 40 (by decide)).trans ((k35 40 (by decide)).trans ((k34 40 (by decide)).trans ((k33 40 (by decide)).trans ((k32 40 (by decide)).trans ((k31 40 (by decide)).trans ((k30 40 (by decide)).trans ((k29 40 (by decide)).trans ((k28 40 (by decide)).trans ((k27 40 (by decide)).trans ((k26 40 (by decide)).trans ((k25 40 (by decide)).trans ((k24 40 (by decide)).trans ((k23 40 (by decide)).trans ((k22 40 (by decide)).trans ((k21 40 (by decide)).trans ((k20 40 (by decide)).trans ((k19 40 (by decide)).trans ((k18 40 (by decide)).trans ((k17 40 (by decide)).trans ((k16 40 (by decide)).trans ((k15 40 (by decide)).trans ((k14 40 (by decide)).trans ((k13 40 (by decide)).trans ((k12 40 (by decide)).trans ((k11 40 (by decide)).trans ((k10 40 (by decide)).trans ((k9 40 (by decide)).trans ((k8 40 (by decide)).trans ((k7 40 (by decide)).trans ((k6 40 (by decide)).trans ((k5 40 (by decide)).trans ((k4 40 (by decide)).trans ((k3 40 (by decide)).trans ((k2 40 (by decide)).trans ((k1 40 (by decide)).trans (v40)))))))))))))))))))))))))))))))))))))))))))))))))
  have read120 := (k49 41 (by decide)).trans ((k48 41 (by decide)).trans ((k47 41 (by decide)).trans ((k46 41 (by decide)).trans ((k45 41 (by decide)).trans ((k44 41 (by decide)).trans ((k43 41 (by decide)).trans ((k42 41 (by decide)).trans ((k41 41 (by decide)).trans ((k40 41 (by decide)).trans ((k39 41 (by decide)).trans ((k38 41 (by decide)).trans ((k37 41 (by decide)).trans ((k36 41 (by decide)).trans ((k35 41 (by decide)).trans ((k34 41 (by decide)).trans ((k33 41 (by decide)).trans ((k32 41 (by decide)).trans ((k31 41 (by decide)).trans ((k30 41 (by decide)).trans ((k29 41 (by decide)).trans ((k28 41 (by decide)).trans ((k27 41 (by decide)).trans ((k26 41 (by decide)).trans ((k25 41 (by decide)).trans ((k24 41 (by decide)).trans ((k23 41 (by decide)).trans ((k22 41 (by decide)).trans ((k21 41 (by decide)).trans ((k20 41 (by decide)).trans ((k19 41 (by decide)).trans ((k18 41 (by decide)).trans ((k17 41 (by decide)).trans ((k16 41 (by decide)).trans ((k15 41 (by decide)).trans ((k14 41 (by decide)).trans ((k13 41 (by decide)).trans ((k12 41 (by decide)).trans ((k11 41 (by decide)).trans ((k10 41 (by decide)).trans ((k9 41 (by decide)).trans ((k8 41 (by decide)).trans (read2))))))))))))))))))))))))))))))))))))))))))
  have read121 := (k49 42 (by decide)).trans ((k48 42 (by decide)).trans ((k47 42 (by decide)).trans ((k46 42 (by decide)).trans ((k45 42 (by decide)).trans ((k44 42 (by decide)).trans ((k43 42 (by decide)).trans ((k42 42 (by decide)).trans ((k41 42 (by decide)).trans ((k40 42 (by decide)).trans ((k39 42 (by decide)).trans ((k38 42 (by decide)).trans ((k37 42 (by decide)).trans ((k36 42 (by decide)).trans ((k35 42 (by decide)).trans ((k34 42 (by decide)).trans ((k33 42 (by decide)).trans ((k32 42 (by decide)).trans ((k31 42 (by decide)).trans ((k30 42 (by decide)).trans ((k29 42 (by decide)).trans ((k28 42 (by decide)).trans ((k27 42 (by decide)).trans ((k26 42 (by decide)).trans ((k25 42 (by decide)).trans ((k24 42 (by decide)).trans ((k23 42 (by decide)).trans ((k22 42 (by decide)).trans ((k21 42 (by decide)).trans ((k20 42 (by decide)).trans ((k19 42 (by decide)).trans ((k18 42 (by decide)).trans ((k17 42 (by decide)).trans ((k16 42 (by decide)).trans ((k15 42 (by decide)).trans ((k14 42 (by decide)).trans ((k13 42 (by decide)).trans ((k12 42 (by decide)).trans ((k11 42 (by decide)).trans ((k10 42 (by decide)).trans (h9))))))))))))))))))))))))))))))))))))))))
  have read122 := (k49 43 (by decide)).trans ((k48 43 (by decide)).trans ((k47 43 (by decide)).trans ((k46 43 (by decide)).trans ((k45 43 (by decide)).trans ((k44 43 (by decide)).trans ((k43 43 (by decide)).trans ((k42 43 (by decide)).trans ((k41 43 (by decide)).trans ((k40 43 (by decide)).trans ((k39 43 (by decide)).trans ((k38 43 (by decide)).trans ((k37 43 (by decide)).trans ((k36 43 (by decide)).trans ((k35 43 (by decide)).trans ((k34 43 (by decide)).trans ((k33 43 (by decide)).trans ((k32 43 (by decide)).trans ((k31 43 (by decide)).trans ((k30 43 (by decide)).trans ((k29 43 (by decide)).trans (read43)))))))))))))))))))))
  have read123 := (k49 44 (by decide)).trans ((k48 44 (by decide)).trans ((k47 44 (by decide)).trans ((k46 44 (by decide)).trans ((k45 44 (by decide)).trans ((k44 44 (by decide)).trans ((k43 44 (by decide)).trans ((k42 44 (by decide)).trans ((k41 44 (by decide)).trans ((k40 44 (by decide)).trans ((k39 44 (by decide)).trans ((k38 44 (by decide)).trans ((k37 44 (by decide)).trans ((k36 44 (by decide)).trans ((k35 44 (by decide)).trans ((k34 44 (by decide)).trans ((k33 44 (by decide)).trans ((k32 44 (by decide)).trans ((k31 44 (by decide)).trans ((k30 44 (by decide)).trans ((k29 44 (by decide)).trans ((k28 44 (by decide)).trans ((k27 44 (by decide)).trans ((k26 44 (by decide)).trans ((k25 44 (by decide)).trans ((k24 44 (by decide)).trans ((k23 44 (by decide)).trans ((k22 44 (by decide)).trans ((k21 44 (by decide)).trans ((k20 44 (by decide)).trans ((k19 44 (by decide)).trans ((k18 44 (by decide)).trans ((k17 44 (by decide)).trans ((k16 44 (by decide)).trans (read18))))))))))))))))))))))))))))))))))
  exact ⟨_, seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 (seq50 e9 (seq50 e10 (seq50 e11 (seq50 e12 (seq50 e13 (seq50 e14 (seq50 e15 (seq50 e16 (seq50 e17 (seq50 e18 (seq50 e19 (seq50 e20 (seq50 e21 (seq50 e22 (seq50 e23 (seq50 e24 (seq50 e25 (seq50 e26 (seq50 e27 (seq50 e28 (seq50 e29 (seq50 e30 (seq50 e31 (seq50 e32 (seq50 e33 (seq50 e34 (seq50 e35 (seq50 e36 (seq50 e37 (seq50 e38 (seq50 e39 (seq50 e40 (seq50 e41 (seq50 e42 (seq50 e43 (seq50 e44 (seq50 e45 (seq50 e46 (seq50 e47 (seq50 e48 (e49)))))))))))))))))))))))))))))))))))))))))))))))), l49,b49,
    ⟨read85,read86,read87,read88,read89,read90,read91,read92,read93,read94,read95,read96,read97,read98,read99,read100,read101,read102,read103,read104,read105,read106,read107,read108,read109,read110,read111,read112,read113⟩,
    read114,read115,read116,read85,read86,read117,read118,read119,read120,read121,read122,read123⟩

#print axioms setup102_spec
end Erdos78CZ16

end

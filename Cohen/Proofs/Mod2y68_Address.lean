module

public import Mod2y67_Cell

@[expose] public section

/-! Countdown and address calculation for one PV scatter step. -/
namespace Erdos78CZ16

def addr68 : RAMProg :=
  .seq (progSub 36 36 3) (.seq (progMul 24 36 38) (.seq (progAdd 24 39 24) (.seq (progAdd 25 24 28) (.seq (progAdd 23 36 36) (.seq (progLe 29 37 23) (.seq (progMod 23 23 37) (.seq (progMul 23 23 38) ((progAdd 23 40 23)))))))))

theorem addr68_spec (R B A Z D W j : ℕ) (s : List ℕ) (i m : List Bool)
    (hR : 40 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (hj : j < D) (hw : 2 ≤ W) (ha : A+D*W ≤ B) (hz : Z+D*W ≤ B)
    (h3 : s.getD 3 0 = 1) (h28 : s.getD 28 0 = 0) (h36 : s.getD 36 0 = j+1)
    (h37 : s.getD 37 0 = D) (h38 : s.getD 38 0 = W)
    (h39 : s.getD 39 0 = A) (h40 : s.getD 40 0 = Z) :
    ∃ t, evalRAMB R B addr68 9 i s m = some (0,t,m) ∧ t.length = R+1 ∧
      RegsBound R B t ∧ t.getD 36 0 = j ∧ t.getD 24 0 = A+j*W ∧ t.getD 25 0 = A+j*W ∧
      t.getD 23 0 = Z+(slot65 (⟨j,hj⟩ : Fin D)).val*W ∧
      (t.getD 29 0 = 0 ↔ 2*j < D) ∧
      ∀ q, q ≠ 36 → q ≠ 24 → q ≠ 25 → q ≠ 23 → q ≠ 29 → t.getD q 0 = s.getD q 0 := by
  have hmul := Nat.mul_le_mul_right W hj.le
  have hd := Nat.mul_le_mul_left D hw
  have hm := Nat.mod_lt (j+j) (by omega : 0 < D)
  have hmw := Nat.mul_le_mul_right W hm.le
  have hs : (slot65 (⟨j,hj⟩ : Fin D)).val = (j+j)%D := by
    simp only [slot65,two_mul]
    split
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [Nat.mod_eq_sub_mod (by omega : D ≤ j+j),Nat.mod_eq_of_lt (by omega : j+j-D < D)]
  have r0 := hr

  have e1 := evalRAMB_sub (d:=36) (a:=36) (b:=3) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r0
  simp only [h36,h3,Nat.add_sub_cancel] at e1
  let s1 := s.set 36 (j)
  have r1 : RegsBound R B s1 := regsBound_set r0 36 (j) (by omega)
  have l1 : s1.length = R+1 := by unfold s1; rw [List.length_set,hl]
  have v1 : s1.getD 36 0 = (j) := getD_set_eq_of_lt s _ _ (by omega)
  have g1 (q : ℕ) (h : 36 ≠ q) : s1.getD q 0 = s.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e2 := evalRAMB_mul (d:=24) (a:=36) (b:=38) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r1
  simp only [v1,g1 38 (by decide),h38] at e2
  let s2 := s1.set 24 (j*W)
  have r2 : RegsBound R B s2 := regsBound_set r1 24 (j*W) (by omega)
  have l2 : s2.length = R+1 := by unfold s2; rw [List.length_set,l1]
  have v2 : s2.getD 24 0 = (j*W) := getD_set_eq_of_lt s1 _ _ (by rw [l1]; omega)
  have g2 (q : ℕ) (h : 24 ≠ q) : s2.getD q 0 = s1.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e3 := evalRAMB_add (d:=24) (a:=39) (b:=24) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r2
  simp only [g2 39 (by decide),g1 39 (by decide),h39,v2] at e3
  let s3 := s2.set 24 (A+j*W)
  have r3 : RegsBound R B s3 := regsBound_set r2 24 (A+j*W) (by omega)
  have l3 : s3.length = R+1 := by unfold s3; rw [List.length_set,l2]
  have v3 : s3.getD 24 0 = (A+j*W) := getD_set_eq_of_lt s2 _ _ (by rw [l2]; omega)
  have g3 (q : ℕ) (h : 24 ≠ q) : s3.getD q 0 = s2.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e4 := evalRAMB_add (d:=25) (a:=24) (b:=28) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r3
  simp only [v3,g3 28 (by decide),g2 28 (by decide),g1 28 (by decide),h28,Nat.add_zero] at e4
  let s4 := s3.set 25 (A+j*W)
  have r4 : RegsBound R B s4 := regsBound_set r3 25 (A+j*W) (by omega)
  have l4 : s4.length = R+1 := by unfold s4; rw [List.length_set,l3]
  have v4 : s4.getD 25 0 = (A+j*W) := getD_set_eq_of_lt s3 _ _ (by rw [l3]; omega)
  have g4 (q : ℕ) (h : 25 ≠ q) : s4.getD q 0 = s3.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e5 := evalRAMB_add (d:=23) (a:=36) (b:=36) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r4
  simp only [g4 36 (by decide),g3 36 (by decide),g2 36 (by decide),v1] at e5
  let s5 := s4.set 23 (j+j)
  have r5 : RegsBound R B s5 := regsBound_set r4 23 (j+j) (by omega)
  have l5 : s5.length = R+1 := by unfold s5; rw [List.length_set,l4]
  have v5 : s5.getD 23 0 = (j+j) := getD_set_eq_of_lt s4 _ _ (by rw [l4]; omega)
  have g5 (q : ℕ) (h : 23 ≠ q) : s5.getD q 0 = s4.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e6 := evalRAMB_le (d:=29) (a:=37) (b:=23) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r5
  simp only [g5 37 (by decide),g4 37 (by decide),g3 37 (by decide),g2 37 (by decide),g1 37 (by decide),h37,v5] at e6
  let s6 := s5.set 29 (if D ≤ j+j then 1 else 0)
  have r6 : RegsBound R B s6 := regsBound_set r5 29 (if D ≤ j+j then 1 else 0) (by split <;> omega)
  have l6 : s6.length = R+1 := by unfold s6; rw [List.length_set,l5]
  have v6 : s6.getD 29 0 = (if D ≤ j+j then 1 else 0) := getD_set_eq_of_lt s5 _ _ (by rw [l5]; omega)
  have g6 (q : ℕ) (h : 29 ≠ q) : s6.getD q 0 = s5.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e7 := evalRAMB_mod (d:=23) (a:=23) (b:=37) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r6
  simp only [g6 23 (by decide),v5,g6 37 (by decide),g5 37 (by decide),g4 37 (by decide),g3 37 (by decide),g2 37 (by decide),g1 37 (by decide),h37] at e7
  let s7 := s6.set 23 ((j+j)%D)
  have r7 : RegsBound R B s7 := regsBound_set r6 23 ((j+j)%D) (by omega)
  have l7 : s7.length = R+1 := by unfold s7; rw [List.length_set,l6]
  have v7 : s7.getD 23 0 = ((j+j)%D) := getD_set_eq_of_lt s6 _ _ (by rw [l6]; omega)
  have g7 (q : ℕ) (h : 23 ≠ q) : s7.getD q 0 = s6.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e8 := evalRAMB_mul (d:=23) (a:=23) (b:=38) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r7
  simp only [v7,g7 38 (by decide),g6 38 (by decide),g5 38 (by decide),g4 38 (by decide),g3 38 (by decide),g2 38 (by decide),g1 38 (by decide),h38] at e8
  let s8 := s7.set 23 (((j+j)%D)*W)
  have r8 : RegsBound R B s8 := regsBound_set r7 23 (((j+j)%D)*W) (by omega)
  have l8 : s8.length = R+1 := by unfold s8; rw [List.length_set,l7]
  have v8 : s8.getD 23 0 = (((j+j)%D)*W) := getD_set_eq_of_lt s7 _ _ (by rw [l7]; omega)
  have g8 (q : ℕ) (h : 23 ≠ q) : s8.getD q 0 = s7.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  have e9 := evalRAMB_add (d:=23) (a:=40) (b:=23) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) r8
  simp only [g8 40 (by decide),g7 40 (by decide),g6 40 (by decide),g5 40 (by decide),g4 40 (by decide),g3 40 (by decide),g2 40 (by decide),g1 40 (by decide),h40,v8] at e9
  let s9 := s8.set 23 (Z+((j+j)%D)*W)
  have r9 : RegsBound R B s9 := regsBound_set r8 23 (Z+((j+j)%D)*W) (by omega)
  have l9 : s9.length = R+1 := by unfold s9; rw [List.length_set,l8]
  have v9 : s9.getD 23 0 = (Z+((j+j)%D)*W) := getD_set_eq_of_lt s8 _ _ (by rw [l8]; omega)
  have g9 (q : ℕ) (h : 23 ≠ q) : s9.getD q 0 = s8.getD q 0 := getD_set_ne_of_ne _ _ _ _ h
  refine ⟨s9,(seq50 e1 (seq50 e2 (seq50 e3 (seq50 e4 (seq50 e5 (seq50 e6 (seq50 e7 (seq50 e8 e9)))))))),l9,r9,?_,?_,?_,?_,?_,?_⟩
  · rw [g9 36 (by decide),g8 36 (by decide),g7 36 (by decide),g6 36 (by decide),g5 36 (by decide),g4 36 (by decide),g3 36 (by decide),g2 36 (by decide),v1]
  · rw [g9 24 (by decide),g8 24 (by decide),g7 24 (by decide),g6 24 (by decide),g5 24 (by decide),g4 24 (by decide),v3]
  · rw [g9 25 (by decide),g8 25 (by decide),g7 25 (by decide),g6 25 (by decide),g5 25 (by decide),v4]
  · rw [v9,hs]
  · rw [g9 29 (by decide),g8 29 (by decide),g7 29 (by decide),v6]; split <;> omega
  · intro q a b c d e
    rw [g9 q (by omega),g8 q (by omega),g7 q (by omega),g6 q (by omega),g5 q (by omega),g4 q (by omega),g3 q (by omega),g2 q (by omega),g1 q (by omega)]

#print axioms addr68_spec
end Erdos78CZ16


end

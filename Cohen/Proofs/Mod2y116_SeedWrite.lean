module

public import Mod2y112_SeedWidth

@[expose] public section

/-! Write the actual outer-extractor seed from the row index in register 14. -/
namespace Erdos78CZ16

/-- One move copies the row index `r` (register 14) into the value register 20
(multiplying by the constant `1` in register 3), then `bits59` writes its low
`S` bits starting at the base address in register 19. -/
def seedwrite116 : RAMProg := .seq (progMul 20 14 3) bits59

/-- `seedwrite116` writes the real GUV seed `rowSeed40 (2^S) r` for
`S := guvSeedBits (fullNMin k) (wy89 k) (fullE k)` into `[a, a+S)`.
It then applies `guvSeed62` to produce the first seed field and the three-part
seed layout.  Registers other than 18, 19, 20, 22 (including 3, 14, 21) and
memory outside `[a, a+S)` (in particular the table prefix `j < a`) are kept. -/
theorem seedwrite116_spec (R B a k : ℕ)
    (r : Fin (size57 k)) (i m : List Bool) (s : List ℕ)
    (hR : 22 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (two : s.getD 21 0 = 2)
    (idx : s.getD 14 0 = r.val)
    (cnt : s.getD 18 0 = guvSeedBits (fullNMin k) (wy89 k) (fullE k))
    (ptr : s.getD 19 0 = a)
    (cap : a + guvSeedBits (fullNMin k) (wy89 k) (fullE k) ≤ B) :
    let S := guvSeedBits (fullNMin k) (wy89 k) (fullE k)
    let e := fullE k
    let kF := guvKF (fullNMin k) (wy89 k) e
    let k0 := guvK0 (wy89 k) e
    let sd := binSeedEquiv kF k0 (rowSeed40 (2 ^ S) r.val)
    ∃ f t u, evalRAMB R B seedwrite116 (7*S+2) i s m = some (f,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      t.getD 14 0 = r.val ∧ t.getD 3 0 = 1 ∧ t.getD 21 0 = 2 ∧
      t.getD 18 0 = 0 ∧ t.getD 19 0 = a + S ∧
      (∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 22 → t.getD j 0 = s.getD j 0) ∧
      Block61 u a S r.val ∧
      (∀ j < S, u.getD (a+j) false = (rowSeed40 (2 ^ S) r.val).val.testBit j) ∧
      (∀ l, l < a ∨ a + S ≤ l → u.getD l false = m.getD l false) ∧
      MemBinField u (a + 6 * 3 ^ k0) kF sd.1 ∧ Triple62 u a k0 sd.2 := by
  intro S e kF k0 sd
  have hrval : r.val ≤ B := by
    have h : s.getD 14 0 ≤ B := hb ⟨14, by omega⟩
    rwa [idx] at h
  have e1 := evalRAMB_mul (d:=20) (a:=14) (b:=3) (f:=7*S+1) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [idx, one, mul_one] at e1
  let s1 := s.set 20 r.val
  have b1 : RegsBound R B s1 := regsBound_set hb 20 r.val hrval
  have l1 : s1.length = R+1 := by simp [s1, hl]
  have g3 : s1.getD 3 0 = 1 := by
    dsimp only [s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide : (20 : ℕ) ≠ 3), one]
  have g18 : s1.getD 18 0 = S := by
    dsimp only [s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide : (20 : ℕ) ≠ 18), cnt]
  have g19 : s1.getD 19 0 = a := by
    dsimp only [s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide : (20 : ℕ) ≠ 19), ptr]
  have g20 : s1.getD 20 0 = r.val := by
    dsimp only [s1]
    rw [getD_set_eq_of_lt s 20 r.val (by omega)]
  have g21 : s1.getD 21 0 = 2 := by
    dsimp only [s1]
    rw [getD_set_ne_of_ne _ _ _ _ (by decide : (20 : ℕ) ≠ 21), two]
  obtain ⟨f,t,u,e2,lt,bt,zero,ended,keep,bits,out⟩ :=
    bits59_spec R B (7*S+1) a S r.val i m s1 hR l1 b1 g3 g18 g19 g20 g21 cap le_rfl
  have keep0 : ∀ j, j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 22 → t.getD j 0 = s.getD j 0 := by
    intro j h18 h19 h20 h22
    refine (keep j h18 h19 h20 h22).trans ?_
    dsimp only [s1]
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm h20)]
  have run : evalRAMB R B seedwrite116 (7*S+2) i s m = some (f,t,u) := by
    simpa [seedwrite116, s1] using evalRAMB_seq e1 e2
  have hblock : Block61 u a S r.val := bits
  obtain ⟨hfld,htr⟩ := guvSeed62 k u a r hblock
  refine ⟨f,t,u,run,lt,bt,?_,?_,?_,zero,ended,keep0,hblock,?_,out,hfld,htr⟩
  · exact (keep0 14 (by decide) (by decide) (by decide) (by decide)).trans idx
  · exact (keep0 3 (by decide) (by decide) (by decide) (by decide)).trans one
  · exact (keep0 21 (by decide) (by decide) (by decide) (by decide)).trans two
  · intro j hj
    rw [rowSeed40_testBit S r.val j hj]
    exact bits j hj

#print axioms seedwrite116_spec
end Erdos78CZ16

end

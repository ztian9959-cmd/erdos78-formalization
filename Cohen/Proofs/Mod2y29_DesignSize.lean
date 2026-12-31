module

public import Mod2y28_ScaledPoint

@[expose] public section

namespace Erdos78CZ16

/-- The first admissible binary design field covers the required block. -/
theorem design_exists (L : ℕ) : ∃ i : ℕ, 2*L ≤ 2^(2*3^i) := by
  refine ⟨L, le_trans (Nat.lt_two_pow_self (n := 2*L)).le ?_⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) L)))

noncomputable def designIndex (L : ℕ) := Nat.find (design_exists L)
noncomputable def designSize (L : ℕ) := 2^(2*3^(designIndex L))
noncomputable def seedWidth (L : ℕ) := 2*L*designSize L

theorem design_lower (L : ℕ) : 2*L ≤ designSize L :=
  Nat.find_spec (design_exists L)

theorem design_upper (L : ℕ) (hl : 1 ≤ L) : designSize L ≤ (2*L)^3 := by
  unfold designSize
  cases hh : designIndex L with
  | zero =>
    have h := Nat.pow_le_pow_left (show 2 ≤ 2*L by omega) 3
    norm_num at h ⊢
    omega
  | succ i =>
    have hn : ¬ 2*L ≤ 2^(2*3^i) :=
      Nat.find_min (design_exists L) (show i < designIndex L by omega)
    rw [pow_succ, ← mul_assoc, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

theorem seed_width_bounds (L : ℕ) (hl : 1 ≤ L) :
    4*L^2 ≤ seedWidth L ∧ seedWidth L ≤ 16*L^4 := by
  unfold seedWidth
  constructor
  · calc
      _ = 2*L*(2*L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (design_lower L)
  · calc
      _ ≤ 2*L*(2*L)^3 := Nat.mul_le_mul_left _ (design_upper L hl)
      _ = _ := by ring

theorem block_capacity (n L m : ℕ) (h : n ≤ L) (hm : m ≤ n^32) :
    m ≤ designSize L ^ (32+1) := by
  have hn : n ≤ designSize L := h.trans (le_trans (by omega) (design_lower L))
  have hp : 0 < designSize L := by unfold designSize; positivity
  exact hm.trans ((Nat.pow_le_pow_left hn 32).trans (Nat.pow_le_pow_right hp (by decide)))

def wideField (k : ℕ) := 2*3^(7*k)

theorem wide_identity (k : ℕ) : 64*wideField k = (outerN k)^7 := by
  unfold wideField outerN
  rw [mul_comm 7, pow_mul, mul_pow]
  ring

theorem wide_ge (k : ℕ) : outerN k ≤ wideField k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem inner_seed_sizes (k : ℕ) :
    let n := outerN k
    let a := seedWidth (wideField k)
    let b := seedWidth n
    a ≤ 16*n^28 ∧ 4*n^2 ≤ b ∧ b ≤ 16*n^4 := by
  intro n a b
  have hn : 1 ≤ n := by change 0 < n; unfold n outerN; positivity
  have hw : wideField k ≤ n^7 := by
    have h : 64*wideField k = n^7 := wide_identity k
    omega
  refine ⟨(seed_width_bounds _ (hn.trans (wide_ge k))).2.trans ?_, seed_width_bounds n hn⟩
  rw [show 28 = 7*4 by decide, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 4)


theorem inner_large (k : ℕ) (hk : 46 ≤ k) : 2^33 ≤ outerN k := by
  unfold outerN
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  exact le_trans (by decide : 2^33 ≤ 2*3^46) (Nat.mul_le_mul_left _ h)

theorem inner_entropy (n m g d : ℕ) (hn : 2^33 ≤ n)
    (hm : m ≤ n^d) (hg : g ≤ n^d) :
    m*2^32 + 5 + 5*g ≤ n^(d+1) := by
  have hp : 1 ≤ n^d := Nat.one_le_pow d n (by omega)
  rw [pow_succ n d]
  nlinarith [Nat.mul_le_mul_left (n^d) hn]

theorem four_entropy (k : ℕ) (hk : 46 ≤ k) :
    let n := outerN k
    let b := seedWidth n
    let g := n/10
    b*2^32+5+5*(g+b*n+2) ≤ n^38 ∧
    b*2^32+5+5*g ≤ n^10 ∧
    n^32*2^32+5+5*g ≤ n^38 := by
  intro n b g
  have hn : 2^33 ≤ n := inner_large k hk
  have hn' : 0 < n := by omega
  have h4 : 16*n^4 ≤ n^5 := by
    rw [show 5=4+1 by decide,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb : b ≤ n^5 := (inner_seed_sizes k).2.2.trans h4
  have hg : g ≤ n := Nat.div_le_self _ _
  have h6 : n ≤ n^6 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn' (by decide))
  have h7 : g+b*n+2 ≤ n^7 := by
    have hbn : b*n ≤ n^6 := by simpa [pow_succ] using Nat.mul_le_mul_right n hb
    rw [show 7=6+1 by decide, pow_succ]
    nlinarith [Nat.mul_le_mul_left (n^6) (show 4 ≤ n by omega)]
  exact ⟨inner_entropy n b _ 37 hn (hb.trans (Nat.pow_le_pow_right hn' (by decide)))
      (h7.trans (Nat.pow_le_pow_right hn' (by decide))),
    inner_entropy n b _ 9 hn (hb.trans (Nat.pow_le_pow_right hn' (by decide)))
      (hg.trans (h6.trans (Nat.pow_le_pow_right hn' (by decide)))),
    inner_entropy n _ _ 37 hn (Nat.pow_le_pow_right hn' (by decide))
      (hg.trans (h6.trans (Nat.pow_le_pow_right hn' (by decide))))⟩

end Erdos78CZ16

end

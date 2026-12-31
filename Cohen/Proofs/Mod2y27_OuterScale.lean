module

public import Mod2y26_Width

@[expose] public section

namespace Erdos78CZ16

def outerDx (k : ℕ) := 3^((k-7)/3)
def outerL (k : ℕ) := 6*outerDx k
def outerN (k : ℕ) := 2*3^k

theorem outer_basic (k : ℕ) (hk : 46 ≤ k) :
    9000000 ≤ outerL k ∧ 16*k+16 ≤ outerDx k ∧
    20*(outerL k)^3 ≤ outerN k := by
  let m := (k-7)/3
  have hm : 13 ≤ m := by unfold m; omega
  have hlin : ∀ i : ℕ, 13 ≤ i → 48*i+160 ≤ 3^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hx : 48*m+160 ≤ outerDx k := hlin m hm
  have hy : 3^13 ≤ outerDx k := Nat.pow_le_pow_right (by decide) hm
  have hk' : k ≤ 3*m+9 := by unfold m; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 7+m*3 ≤ k by unfold m; omega)
  rw [pow_add, pow_mul] at hp
  change 3^7 * (outerDx k)^3 ≤ 3^k at hp
  unfold outerL outerN
  rw [mul_pow]
  norm_num at hp ⊢
  omega

theorem outer_field (k : ℕ) : outerL k = 2*3^((k-7)/3+1) := by
  unfold outerL outerDx
  rw [pow_succ]
  ring

theorem outer_bad_covers (k : ℕ) (hk : 46 ≤ k) :
    (outerN k)^7 / 64 * 2^(outerDx k) ≤ 2^((outerL k-1)/2) := by
  have hl := (outer_basic k hk).2.1
  have hn : outerN k ≤ 2^(k*2+1) := by
    unfold outerN
    rw [pow_succ, mul_comm k, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  calc
    _ ≤ (2^(k*2+1))^7 * 2^(outerDx k) :=
      Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_left hn _))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold outerL
      omega

theorem outer_order (k : ℕ) (hk : 46 ≤ k) :
    let L := outerL k
    (tribeCut L+1)*tribeWidth L ≤ outerN k+1 := by
  intro L
  obtain ⟨hl,_,hn⟩ := outer_basic k hk
  have ht : 16 ≤ L := by unfold L; omega
  calc
    _ ≤ (256*L+1)*(2*L) := Nat.mul_le_mul
      (Nat.succ_le_succ (tribe_cut_bounds L ht).2.2.1) (tribe_width_range L ht).2.1
    _ ≤ 20*L^3 := by
      have he : 9000000 ≤ L := hl
      nlinarith [Nat.mul_le_mul_right (L^2) he]
    _ ≤ _ := hn.trans (Nat.le_succ _)


theorem outer_precision (k : ℕ) (hk : 46 ≤ k) :
    let L := outerL k
    Nat.clog 2 (outerN k + 1) + (2*L+1)*(tribeCut L+1) ≤ outerN k/65536 := by
  intro L
  obtain ⟨hl,hx,hn⟩ := outer_basic k hk
  have hl' : 9000000 ≤ L := hl
  have hlog : Nat.clog 2 (outerN k + 1) ≤ L := by
    apply Nat.clog_le_of_le_pow
    have h : 2*3^k ≤ 2^(2*k+1) := by
      rw [pow_succ, pow_mul, mul_comm 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 2*k+1 < L by unfold L outerL; omega)
    unfold outerN
    omega
  have hs := (tribe_cut_bounds L (by omega)).2.2.1
  rw [Nat.le_div_iff_mul_le (by decide)]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add hlog
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs)))) ?_
  apply le_trans _ hn
  change (L+(2*L+1)*(256*L+1))*65536 ≤ 20*L^3
  nlinarith [Nat.mul_le_mul_right (L^2) hl']

theorem outer_tribes (k : ℕ) (hk : 46 ≤ k) :
    let L := outerL k
    let n := outerN k
    TribesBudget (2^L) (2^L*(2^L/tribeWidth L)) (2^((L-1)/2)) (tribeWidth L)
      (tribeCut L+1) (((n+1:ℕ):ℝ)*(1/2^(n/65536))) := by
  intro L n
  have hl : 16 ≤ L := le_trans (by decide) (outer_basic k hk).1
  apply dynamic_budget L hl
  let a := (2*L+1)*(tribeCut L+1)
  have hn : (n+1)*2^a ≤ 2^(n/65536) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (outer_precision k hk)
    rw [pow_add] at h
    exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (n+1))).trans h
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hn

theorem outer_density (n : ℕ) (ε : ℝ) (he : ε ≤ 1/(2:ℝ)^(n/32768)) :
    ε / (1/(2:ℝ)^(n/65536)) ≤ 1/(2:ℝ)^(n/65536) := by
  rw [div_le_iff₀ (by positivity), div_mul_div_comm, one_mul, ← pow_add]
  exact he.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

end Erdos78CZ16

end

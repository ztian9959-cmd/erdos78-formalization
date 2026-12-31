module

public import Mod2y29_DesignSize

@[expose] public section

namespace Erdos78CZ16

theorem source_fits (k : ℕ) (hk : 46 ≤ k) : (outerN k)^40 ≤ 2^(outerDx k) := by
  have hlin : ∀ i : ℕ, 13 ≤ i → 240*i+760 ≤ 3^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hn : outerN k ≤ 2^(2*k+1) := by
    unfold outerN
    rw [pow_succ,pow_mul,mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  refine (Nat.pow_le_pow_left hn 40).trans ?_
  rw [← pow_mul]
  have hx := hlin ((k-7)/3) (by omega)
  unfold outerDx
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem inner_degree_bits (k : ℕ) (hk : 46 ≤ k) :
    let n := outerN k
    let b := seedWidth n
    let g := n/10
    let dx := outerDx k
    2*dx+5+4*g ≤ n ∧ 2*dx+5+4*(g+b*n+2) ≤ wideField k := by
  intro n b g dx
  have hn : 2^33 ≤ n := inner_large k hk
  have hdx : 8*dx ≤ n := by
    have h0 : 20*(6*dx)^3 ≤ n := (outer_basic k hk).2.2
    have hx : 9000000 ≤ 6*dx := (outer_basic k hk).1
    nlinarith [Nat.mul_le_mul_left dx (show 1 ≤ dx^2 by nlinarith)]
  have hsmall : 2*dx+5+4*g ≤ n := by unfold g; omega
  have hb : b ≤ 16*n^4 := (inner_seed_sizes k).2.2
  have hbig : 64*wideField k = n^7 := wide_identity k
  have h5 : n ≤ n^5 := (pow_one n).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h7 : 8192*n^5 ≤ n^7 := by
    rw [show 7=5+2 by decide,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  exact ⟨hsmall, by nlinarith [Nat.mul_le_mul_right n hb]⟩


theorem degree_envelope (k : ℕ) (hk : 46 ≤ k) :
    max (wideField k * 2^(outerDx k)) ((outerN k)^40) ≤ 2^(2*outerDx k) := by
  have h := source_fits k hk
  have hn : 0 < outerN k := by unfold outerN; positivity
  have hw : wideField k ≤ (outerN k)^7 := by
    have := wide_identity k
    omega
  have hh := hw.trans ((Nat.pow_le_pow_right hn (by decide : 7 ≤ 40)).trans h)
  rw [two_mul,pow_add]
  exact max_le (Nat.mul_le_mul_right _ hh) (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))

def BitsExtBound (i D m K g : ℕ) : Prop :=
  let L := 2*3^i
  ∃ E : (Fin (seedWidth L) → ZMod 2) → (Fin (D+1) → BinField i) → Fin m → Bool,
    IsStrongSeededExt E K (2*(m:ℝ)*(2:ℝ)^(-(g:ℝ)))

theorem bits_ext_of_size (k i D m K g : ℕ)
    (hl : outerN k ≤ 2*3^i)
    (hm : m ≤ (outerN k)^32)
    (hd : D ≤ 2^(2*outerDx k))
    (hc : 2*outerDx k+5+4*g ≤ 2*3^i)
    (he : m*2^32+5+5*g ≤ K) : BitsExtBound i D m K g := by
  have hreal : (D:ℝ) ≤ (2:ℝ)^(((2*3^i:ℕ):ℝ)-5-4*(g:ℝ)) := by
    have h1 : (D:ℝ) ≤ (2:ℝ)^(2*outerDx k) := by exact_mod_cast hd
    have h2 : ((2*outerDx k:ℕ):ℝ)+5+4*(g:ℝ) ≤ ((2*3^i:ℕ):ℝ) := by exact_mod_cast hc
    rw [← Real.rpow_natCast] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact ⟨_,trevisan_bits i D m (designIndex (2*3^i)) 32
    (design_lower _) (block_capacity _ _ _ hl hm) K g (by exact_mod_cast he) hreal⟩

theorem four_native_extractors (k : ℕ) (hk : 46 ≤ k) :
    let n := outerN k
    let r := seedWidth n
    let g := n/10
    ∀ D ≤ 2^(2*outerDx k),
      BitsExtBound (7*k) D r (n^38) (g+r*n+2) ∧
      BitsExtBound k D r (n^38) g ∧
      BitsExtBound k D r (n^10) g ∧
      BitsExtBound k D (n^32) (n^38) g := by
  intro n r g D hd
  obtain ⟨h1,h2,h3⟩ := four_entropy k hk
  obtain ⟨hs,hw⟩ := inner_degree_bits k hk
  have hn : 2^33 ≤ n := inner_large k hk
  have hp : 0 < n := by omega
  have hr : r ≤ n^32 := by
    have h4 : 16*n^4 ≤ n^5 := by
      rw [show 5=4+1 by decide,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (inner_seed_sizes k).2.2.trans (h4.trans (Nat.pow_le_pow_right hp (by decide)))
  exact ⟨bits_ext_of_size k _ _ _ _ _ (wide_ge k) hr hd hw h1,
    bits_ext_of_size k _ _ _ _ _ le_rfl hr hd hs (h2.trans (Nat.pow_le_pow_right hp (by decide))),
    bits_ext_of_size k _ _ _ _ _ le_rfl hr hd hs h2,
    bits_ext_of_size k _ _ _ _ _ le_rfl le_rfl hd hs h3⟩

end Erdos78CZ16

end

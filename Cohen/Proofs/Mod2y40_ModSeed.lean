module

public import Mod2y39_Rectangle

@[expose] public section

/-! Reindex a strong extractor by reducing a uniform row modulo the seed count. -/
namespace Erdos78CZ16

def rowSeed40 (N : ℕ) [NeZero N] (i : ℕ) : Fin N :=
  ⟨i % N, Nat.mod_lt _ (NeZero.pos _)⟩

theorem periodic40 (N : ℕ) [NeZero N] (g : Fin N → ℝ) (q : ℕ) :
    ∑ i ∈ Finset.range (q*N), g (rowSeed40 N i) = (q:ℝ)*∑ j, g j := by
  have h : ∑ i ∈ Finset.range N, g (rowSeed40 N i) = ∑ j, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg g
    apply Fin.ext
    simp [rowSeed40,Nat.add_mod]

theorem seed_average40 {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (N : ℕ) [NeZero N] (μ : FinDist X) (E : Fin N → X → Y) :
    (strongExtDist μ E).tvd FinDist.univUniform =
      (1/(N:ℝ))*∑ j, (μ.map (E j)).tvd FinDist.univUniform := by
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (1/(N:ℝ)),Finset.mul_sum (Finset.univ : Finset Y) _ (1/(N:ℝ))]
  apply congrArg (fun z : ℝ => 1/2*z)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [strongExtDist_prob,Fintype.card_fin]
  have h : (1:ℝ)/N * (1/Fintype.card Y) = 1/((N:ℝ)*Fintype.card Y) := by ring
  simp only [FinDist.univUniform,FinDist.map,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  rw [← h,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 1/(N:ℝ) by positivity)]


theorem reduce_seed40 {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (M N : ℕ) [NeZero M] [NeZero N] (hle : N ≤ M)
    (μ : FinDist X) (E : Fin N → X → Y) (δ : ℝ)
    (h : (strongExtDist μ E).tvd FinDist.univUniform ≤ δ) :
    (strongExtDist μ (fun i : Fin M => E (rowSeed40 N i.val))).tvd
      FinDist.univUniform ≤ 2*δ := by
  have hN : 0 < N := NeZero.pos _
  have hM : 0 < M := NeZero.pos _
  let g := fun j => (μ.map (E j)).tvd FinDist.univUniform
  have hδ := (FinDist.tvd_nonneg _ _).trans h
  rw [seed_average40] at h ⊢
  have hg : ∑ j, g j ≤ δ*N := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_comm] at h
    exact h
  let q := M/N+1
  have hq : M ≤ q*N := by
    unfold q
    rw [Nat.succ_mul,Nat.mul_comm (M/N)]
    have := Nat.mod_add_div M N
    have := Nat.mod_lt M (NeZero.pos N)
    omega
  have hq' : q*N ≤ 2*M := by
    unfold q
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self M N
    omega
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  calc
    _ = ∑ i ∈ Finset.range M, g (rowSeed40 N i) := Fin.sum_univ_eq_sum_range _ _
    _ ≤ ∑ i ∈ Finset.range (q*N), g (rowSeed40 N i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
        (fun _ _ _ => FinDist.tvd_nonneg _ _)
    _ = _ := periodic40 N g q
    _ ≤ q*(δ*N) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := by
      have hc : (q:ℝ)*N ≤ 2*M := by exact_mod_cast hq'
      nlinarith [mul_le_mul_of_nonneg_right hc hδ]


theorem adapt40 {S X Y O : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype O]
    [Nonempty S] [Nonempty Y] [Nonempty O] [DecidableEq S] [DecidableEq Y] [DecidableEq O]
    (M N : ℕ) [NeZero M] [NeZero N] (hle : N ≤ M)
    (e : Fin N ≃ S) (cut : Y → O)
    (hc : (FinDist.univUniform (α := Y)).map cut = FinDist.univUniform)
    (μ : FinDist X) (E : S → X → Y) (δ : ℝ)
    (h : (strongExtDist μ E).tvd FinDist.univUniform ≤ δ) :
    (strongExtDist μ (fun (r : Fin M) x => cut (E (e (rowSeed40 N r.val)) x))).tvd
      FinDist.univUniform ≤ 2*δ := by
  have he : (strongExtDist μ (fun j => E (e j))).tvd FinDist.univUniform ≤ δ := by
    refine le_trans (le_of_eq ?_) h
    unfold FinDist.tvd
    congr 1
    let eqv := Equiv.prodCongr e (Equiv.refl Y)
    refine Fintype.sum_equiv eqv _ _ ?_
    rintro ⟨i,y⟩
    change _ = |(strongExtDist μ E).prob (e i,y) - _|
    rw [strongExtDist_prob,strongExtDist_prob]
    simp only [FinDist.univUniform,Fintype.card_congr eqv,Fintype.card_congr e]
  refine reduce_seed40 M N hle μ (fun j x => cut (E (e j) x)) δ ?_
  rw [seed_average40] at he ⊢
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  have hm := FinDist.tvd_map_le (μ.map (E (e j))) FinDist.univUniform cut
  rw [finDist_map_comp,hc] at hm
  exact hm

theorem flat_rectangle40 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nontrivial Y]
    (i : ℕ) (hi : 46 ≤ i+8)
    (hx : Fintype.card X = 2^(wideField (i+8)*2^(outerDx (i+8))))
    (n : ℕ) (hn : n = outerN (i+8)) (hy : Fintype.card Y = 2^(n^40))
    (p d w s₀ bad K : ℕ) [Fact p.Prime] [NeZero (w*p)]
    (hW : Nat.clog 2 (w*p) ≤ n^40)
    (Ext : Fin (w*p) → Z → Fin (2^(n^40-Nat.clog 2 (w*p))))
    (δ : ℝ) (hExt : ∀ B : Finset Z, ∀ hB : B.Nonempty, 2^K ≤ B.card →
      (strongExtDist (FinDist.uniform B hB) Ext).tvd FinDist.univUniform ≤ δ)
    (hw1 : 1 ≤ w) (hdw : d ≤ w) (hw : w ≤ p)
    (heven : Even s₀) (ht : (s₀+1)*w ≤ n)
    (hcount : ((w*p:ℕ):ℝ)*(2*(1/(2:ℝ)^(n/65536))+δ) < (bad:ℝ)+1)
    (hbad : bad.choose (d+1) < p^d)
    (hlow_num :
      ((p ^ d : ℕ) : ℝ) * (Real.exp (-((p - bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) +
        ((p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) / (((s₀ + 1).factorial : ℕ) : ℝ) +
        (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536))) * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ)) < 1)
    (hhigh_num :
      (((p + (2 ^ d - 1) * bad : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) ^ (s₀ + 1) /
          (((s₀ + 1).factorial : ℕ) : ℝ) +
        (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536))) * ∑ j ∈ Finset.Icc 1 (s₀ + 1), (Nat.choose p j : ℝ) <
      Real.exp (-2 * (p : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ w)) *
        (1 - (bad : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w - d)))) :
    ∃ (row : X → Y → Bool) (eY : Fin (2^(n^40)) ≃ Y),
    let pack := (packNonPow2 (w*p) (n^40) hW).trans eY.toEmbedding
    let color := fun (x : X) (y : Z) => depth3ResilientBool (rsPartIndexed p d w)
      (fun r => row x (pack (r,Ext r y)))
    ∀ A : Finset X, 2^(n^40) ≤ A.card →
      ∀ B : Finset Z, 2^K ≤ B.card → ∀ b : Bool,
      ∃ x ∈ A, ∃ y ∈ B, color x y = b := by
  subst n
  let n := outerN (i+8)
  let eY : Fin (2^(n^40)) ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hy.symm)
  obtain ⟨row,hrow⟩ := inner_rows38 i hi hx hy
  refine ⟨row,eY,?_⟩
  intro pack color A ha B hb
  have hA := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) ha)
  have hB := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hb)
  obtain ⟨Bad,hden,hgood⟩ := hrow _ (flat_entropy39 A hA _ ha)
  refine cz16_rsPart_binary_seed_disperser p d w (n^40) s₀ n bad hW eY
    (1/(2:ℝ)^(n/65536)) δ (((n+1:ℕ):ℝ)*(1/(2:ℝ)^(n/65536)))
    (by positivity) hw1 hdw hw (by positivity) heven ht A hA B hB Ext row Bad
    (hExt B hB hb) hden hcount hbad ?_ hlow_num hhigh_num
  intro y G pack' havoid hinj I hsub hcard
  exact hgood _ (fun r => pack' (r,Ext r y)) G hinj havoid I hsub (Nat.le_succ_of_le hcard)


end Erdos78CZ16

end

module

public import Mod2y114_GUV

@[expose] public section

/-! Zero-copy memory views for `binTowerCardEquiv`, `explicitTowerInputEquiv`,
and `seedStepEquiv` (connecting PV coordinates to level-by-level `TowerInput`
and `Triple62` without copying data). -/
namespace Erdos78CZ16

theorem vec61 (m : List Bool) (a n W : ℕ) (x : Fin (2 ^ (n * W))) :
    Block61 m a (n * W) x.val ↔
      ∀ j : Fin n, Block61 m (a + j.val * W) W (finPow2VecEquiv n W x j).val := by
  constructor
  · intro h j l hl
    rw [finPow2VecEquiv_apply, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hj : j.val * W + l < n * W := by
      have h1 : (j.val + 1) * W ≤ n * W := Nat.mul_le_mul_right W j.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega
    rw [show a + j.val * W + l = a + (l + j.val * W) by omega, h _ (by omega)]
    simp [hl]
  · intro h idx hidx
    have hW : 0 < W := by
      by_contra h0
      have : W = 0 := by omega
      subst this
      simp at hidx
    have hdiv : idx / W < n := (Nat.div_lt_iff_lt_mul hW).mpr hidx
    have hmod : idx % W < W := Nat.mod_lt idx hW
    have e := h ⟨idx / W, hdiv⟩ (idx % W) hmod
    rw [finPow2VecEquiv_apply, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at e
    simp only [hmod, decide_true, Bool.true_and] at e
    have hdecomp : idx % W + idx / W * W = idx := by
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod idx W
    rw [show a + idx / W * W + idx % W = a + idx by omega, hdecomp] at e
    exact e

theorem binFieldVec61 (m : List Bool) (a k d : ℕ) (x : Fin (2 ^ (d * (2 * 3 ^ k)))) :
    Block61 m a (d * (2 * 3 ^ k)) x.val ↔
      ∀ j : Fin d, MemBinField m (a + j.val * (2 * 3 ^ k)) k (finPow2BinFieldVecEquiv k d x j) := by
  rw [vec61]
  refine forall_congr' fun j => ?_
  simpa [finPow2BinFieldVecEquiv] using
    (field61 k (finPow2VecEquiv d (2 * 3 ^ k) x j) m (a + j.val * (2 * 3 ^ k))).symm

theorem binFieldVec61_symm (m : List Bool) (a k d : ℕ) (v : Fin d → BinField k) :
    Block61 m a (d * (2 * 3 ^ k)) ((finPow2BinFieldVecEquiv k d).symm v).val ↔
      ∀ j : Fin d, MemBinField m (a + j.val * (2 * 3 ^ k)) k (v j) := by
  simpa using binFieldVec61 m a k d ((finPow2BinFieldVecEquiv k d).symm v)

/-- Zero-copy memory view of one `TowerBlock k₀ T j` at base address `a`:
`3^(T - j)` contiguous `BinField (k₀ + j)` elements, total width `2 * 3^(k₀ + T)`. -/
def TowerBlockMem118 (m : List Bool) (a k₀ T j : ℕ) (b : TowerBlock k₀ T j) : Prop :=
  ∀ l : Fin (3 ^ (T - j)), MemBinField m (a + l.val * (2 * 3 ^ (k₀ + j))) (k₀ + j) (b l)

/-- Zero-copy memory view of level `j` (18 contiguous blocks of width `2 * 3^(k₀ + T)`). -/
def TowerLevelMem118 (m : List Bool) (a k₀ T j : ℕ) (lvl : Fin 18 → TowerBlock k₀ T j) : Prop :=
  ∀ i : Fin 18, TowerBlockMem118 m (a + i.val * (2 * 3 ^ (k₀ + T))) k₀ T j (lvl i)

/-- Recursive zero-copy memory view of `TowerInput k₀ T t` at base address `a`:
levels `0 .. t` sit in ascending order, level `j` at `a + j * (18 * (2 * 3^(k₀ + T)))`. -/
def TowerInputMem118 (m : List Bool) (a k₀ T : ℕ) : (t : ℕ) → TowerInput k₀ T t → Prop
  | 0, w => TowerLevelMem118 m a k₀ T 0 w
  | t + 1, w =>
      TowerLevelMem118 m (a + (t + 1) * (18 * (2 * 3 ^ (k₀ + T)))) k₀ T (t + 1) w.1 ∧
      TowerInputMem118 m a k₀ T t w.2

theorem towerBlockMem118_iff (m : List Bool) (a k₀ T j : ℕ) (hj : j ≤ T)
    (x : Fin (2 ^ (2 * 3 ^ (k₀ + T)))) :
    TowerBlockMem118 m a k₀ T j (explicitTowerBlockEquiv k₀ T j hj x) ↔
      Block61 m a (2 * 3 ^ (k₀ + T)) x.val := by
  have he : 2 * 3 ^ (k₀ + T) = 3 ^ (T - j) * (2 * 3 ^ (k₀ + j)) := by
    have hpow : 3 ^ (T - j) * 3 ^ (k₀ + j) = 3 ^ (k₀ + T) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * 3 ^ (k₀ + T) = 2 * (3 ^ (T - j) * 3 ^ (k₀ + j)) := by rw [hpow]
      _ = 3 ^ (T - j) * (2 * 3 ^ (k₀ + j)) := by ring
  let y := finPow2Cast he x
  have hy : y.val = x.val := rfl
  have h1 : TowerBlockMem118 m a k₀ T j (explicitTowerBlockEquiv k₀ T j hj x) ↔
      Block61 m a (3 ^ (T - j) * (2 * 3 ^ (k₀ + j))) y.val :=
    (binFieldVec61 m a (k₀ + j) (3 ^ (T - j)) y).symm
  rw [h1, hy, ← he]

theorem towerLevelMem118_iff (m : List Bool) (a k₀ T j : ℕ) (hj : j ≤ T)
    (x : Fin (2 ^ (18 * (2 * 3 ^ (k₀ + T))))) :
    TowerLevelMem118 m a k₀ T j
      (fun i => explicitTowerBlockEquiv k₀ T j hj (finPow2VecEquiv 18 (2 * 3 ^ (k₀ + T)) x i)) ↔
      Block61 m a (18 * (2 * 3 ^ (k₀ + T))) x.val := by
  rw [vec61]
  refine forall_congr' fun i => ?_
  exact towerBlockMem118_iff m (a + i.val * (2 * 3 ^ (k₀ + T))) k₀ T j hj _

theorem towerInputMem118_iff (m : List Bool) (a k₀ T : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ T) (x : Fin (2 ^ (18 * (t + 1) * (2 * 3 ^ (k₀ + T))))),
      TowerInputMem118 m a k₀ T t (explicitTowerInputEquiv k₀ T t ht x) ↔
        Block61 m a (18 * (t + 1) * (2 * 3 ^ (k₀ + T))) x.val
  | 0, h0, x => by
      have he : 18 * (0 + 1) * (2 * 3 ^ (k₀ + T)) = 18 * (2 * 3 ^ (k₀ + T)) := by ring
      let y := finPow2Cast he x
      have hy : y.val = x.val := rfl
      change TowerLevelMem118 m a k₀ T 0
          (fun i => explicitTowerBlockEquiv k₀ T 0 h0 (finPow2VecEquiv 18 (2 * 3 ^ (k₀ + T)) y i)) ↔ _
      rw [towerLevelMem118_iff m a k₀ T 0 h0 y, hy]
  | t + 1, ht, x => by
      let W := 2 * 3 ^ (k₀ + T)
      let H := 18 * W
      let L := 18 * (t + 1) * W
      have he : 18 * (t + 1 + 1) * W = H + L := by dsimp [H, L]; ring
      let y := finPow2Cast he x
      have hy : y.val = x.val := rfl
      let p := finPow2ProdEquiv H L y
      have hL : (t + 1) * (18 * W) = L := by dsimp [L]; ring
      change TowerLevelMem118 m (a + (t + 1) * (18 * W)) k₀ T (t + 1)
          (fun i => explicitTowerBlockEquiv k₀ T (t + 1) ht (finPow2VecEquiv 18 W p.1 i)) ∧
        TowerInputMem118 m a k₀ T t (explicitTowerInputEquiv k₀ T t (Nat.le_of_succ_le ht) p.2) ↔ _
      rw [hL, towerLevelMem118_iff m (a + L) k₀ T (t + 1) ht p.1,
        towerInputMem118_iff m a k₀ T t (Nat.le_of_succ_le ht) p.2,
        ← split61 (m := m) (a := a) (H := H) (L := L) y, hy, ← he]

/-- Main zero-copy theorem: sequential PV coordinates in memory at `a` are ALREADY
the exact level-by-level `TowerInputMem118` view of `binTowerCardEquiv k_F k₀ T hkF v`. -/
theorem binTowerCardEquiv_mem118 (m : List Bool) (a k_F k₀ T : ℕ) (hkF : k_F ≤ k₀ + T)
    (v : Fin (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) → BinField k_F) :
    TowerInputMem118 m a k₀ T T (binTowerCardEquiv k_F k₀ T hkF v) ↔
      ∀ idx : Fin (18 * (T + 1) * 3 ^ (k₀ + T - k_F)),
        MemBinField m (a + idx.val * (2 * 3 ^ k_F)) k_F (v idx) := by
  have he : 18 * (T + 1) * 3 ^ (k₀ + T - k_F) * (2 * 3 ^ k_F) =
      18 * (T + 1) * (2 * 3 ^ (k₀ + T)) := by
    have hpow : 3 ^ (k₀ + T - k_F) * 3 ^ k_F = 3 ^ (k₀ + T) := by
      rw [← pow_add]; congr 1; omega
    calc 18 * (T + 1) * 3 ^ (k₀ + T - k_F) * (2 * 3 ^ k_F)
        = 18 * (T + 1) * (2 * (3 ^ (k₀ + T - k_F) * 3 ^ k_F)) := by ring
      _ = 18 * (T + 1) * (2 * 3 ^ (k₀ + T)) := by rw [hpow]
  let x := (finPow2BinFieldVecEquiv k_F (18 * (T + 1) * 3 ^ (k₀ + T - k_F))).symm v
  let y := finPow2Cast he x
  have hy : y.val = x.val := rfl
  change TowerInputMem118 m a k₀ T T (explicitTowerInputEquiv k₀ T T le_rfl y) ↔ _
  rw [towerInputMem118_iff m a k₀ T T le_rfl y, hy, ← he]
  exact binFieldVec61_symm m a k_F (18 * (T + 1) * 3 ^ (k₀ + T - k_F)) v

/-- Concrete instantiation for `coords114`: if the PV coordinate array sits in memory
at `a`, it is already a valid `TowerInputMem118` for `binTowerCardEquiv ... (coords114 k y r)`. -/
theorem coords114_towerMem118 (k : ℕ) (hk : 210 ≤ k)
    (y : Fin (2 ^ guvInputBits (fullNMin k) (wy89 k) (fullE k)))
    (r : Fin (size57 k)) (m : List Bool) (a : ℕ) :
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let b := guvK0 W e
    let T := guvT W
    let width := guvKF_le_of_slack n W e (full_params_ok k hk).2.1
    TowerInputMem118 m a b T T (binTowerCardEquiv F b T width (coords114 k y r)) ↔
      ∀ idx : Fin (guvM n W e), MemBinField m (a + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx) := by
  intro n W e F b T width
  exact binTowerCardEquiv_mem118 m a F b T width (coords114 k y r)

/-- Zero-copy memory view for one 6-block group forming a `BinField (k + 1)` element. -/
theorem sixBlocksMem118 (m : List Bool) (a k : ℕ) (blk : Fin 6 → Fin (3 ^ k) → ZMod 2)
    (h : ∀ (b : Fin 6) (r : Fin (3 ^ k)),
      m.getD (a + b.val * 3 ^ k + r.val) false = zmod2BoolEquiv (blk b r)) :
    MemBinField m a (k + 1) (bitsToBinFieldEquiv (k + 1) (sixBlocksToBitsEquiv k blk)) := by
  intro idx
  have hpos : 0 < 3 ^ k := by positivity
  have h6 : 2 * 3 ^ (k + 1) = 6 * 3 ^ k := by rw [pow_succ]; ring
  have hdiv : idx.val / 3 ^ k < 6 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hmod : idx.val % 3 ^ k < 3 ^ k := Nat.mod_lt idx.val hpos
  have heq : a + idx.val = a + (idx.val / 3 ^ k) * 3 ^ k + idx.val % 3 ^ k := by
    have := Nat.div_add_mod idx.val (3 ^ k)
    rw [mul_comm] at this
    omega
  rw [heq, h ⟨idx.val / 3 ^ k, hdiv⟩ ⟨idx.val % 3 ^ k, hmod⟩]
  simp [binFieldBit, sixBlocksToBitsEquiv]

/-- Bit offset of block `i : Fin 18` inside `Triple62 m a (k + 1) (seedStepEquiv k v)`:
blocks `0..5` form `.1` (at `a + 2*D`), `6..11` form `.2.1` (at `a + D`), `12..17` form `.2.2` (at `a`). -/
def seedSlot118 (k : ℕ) (i : Fin 18) : ℕ :=
  (2 - i.val / 6) * (2 * 3 ^ (k + 1)) + (i.val % 6) * 3 ^ k

/-- Zero-copy memory view for `seedStepEquiv k v` producing `Triple62 m a (k + 1)`. -/
theorem seedStep118_triple62 (m : List Bool) (a k : ℕ) (v : Fin 18 → Fin (3 ^ k) → ZMod 2)
    (h : ∀ (i : Fin 18) (r : Fin (3 ^ k)),
      m.getD (a + seedSlot118 k i + r.val) false = zmod2BoolEquiv (v i r)) :
    Triple62 m a (k + 1) (seedStepEquiv k v) := by
  let D := 2 * 3 ^ (k + 1)
  refine ⟨sixBlocksMem118 m (a + (D + D)) k _ fun b r => ?_,
          sixBlocksMem118 m (a + D) k _ fun b r => ?_,
          sixBlocksMem118 m a k _ fun b r => ?_⟩
  · have hb : b.val < 6 := b.isLt
    have hs : seedSlot118 k ⟨b.val, by omega⟩ = (D + D) + b.val * 3 ^ k := by
      unfold seedSlot118; dsimp only [D]
      rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]; ring
    simpa [hs, Nat.add_assoc] using h ⟨b.val, by omega⟩ r
  · have hb : b.val < 6 := b.isLt
    have hs : seedSlot118 k ⟨6 + b.val, by omega⟩ = D + b.val * 3 ^ k := by
      unfold seedSlot118; dsimp only [D]
      have hd : (6 + b.val) / 6 = 1 := by omega
      have hm : (6 + b.val) % 6 = b.val := by omega
      rw [hd, hm]; ring
    simpa [hs, Nat.add_assoc] using h ⟨6 + b.val, by omega⟩ r
  · have hb : b.val < 6 := b.isLt
    have hs : seedSlot118 k ⟨12 + b.val, by omega⟩ = b.val * 3 ^ k := by
      unfold seedSlot118; dsimp only [D]
      have hd : (12 + b.val) / 6 = 2 := by omega
      have hm : (12 + b.val) % 6 = b.val := by omega
      rw [hd, hm]; ring
    simpa [hs, Nat.add_assoc] using h ⟨12 + b.val, by omega⟩ r

#print axioms vec61
#print axioms binFieldVec61
#print axioms towerInputMem118_iff
#print axioms binTowerCardEquiv_mem118
#print axioms coords114_towerMem118
#print axioms seedStep118_triple62
end Erdos78CZ16

end

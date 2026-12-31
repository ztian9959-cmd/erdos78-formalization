module

public import Mod2y2_BinFieldDesign

@[expose] public section


/-!
# AG_ExplicitEquiv: 100% Explicit Bit-Slicing Bijections (Zero `Fintype.equivOfCardEq`)

Provides concrete, RAM-friendly bit-slicing equivalences over `Fin (2^W)`, `Fin m → Bool`,
`Fin m → ZMod 2`, and `Fin d → BinField k`:
1. `finPow2Cast`: definitional cast `Fin (2^a) ≃ Fin (2^b)` when `a = b`.
2. `finPow2ProdEquiv`: `Fin (2^(a + b)) ≃ Fin (2^a) × Fin (2^b)` via `(x / 2^b, x % 2^b)`.
3. `finPow2VecEquiv`: `Fin (2^(m * b)) ≃ (Fin m → Fin (2^b))` via base-`2^b` digits.
4. `finPow2BoolEquiv`: `Fin (2^m) ≃ (Fin m → Bool)` via `Nat.testBit`.
5. `finPow2BinFieldVecEquiv`: `Fin (2^(d * (2 * 3^k))) ≃ (Fin d → BinField k)`.
6. `explicitSeedStepEquiv`: `(Fin 18 → Fin (3^k) → ZMod 2) ≃ BinField (k+1) × (BinField (k+1) × BinField (k+1))`.
7. `zmod2BoolEquiv`: `ZMod 2 ≃ Bool`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

/-- Cast `Fin (2^a) ≃ Fin (2^b)` along `a = b` (preserves `.val`). -/
def finPow2Cast {a b : ℕ} (h : a = b) : Fin (2 ^ a) ≃ Fin (2 ^ b) :=
  finCongr (congrArg (2 ^ ·) h)

/-- Explicit bit-splitting equivalence `Fin (2^(a + b)) ≃ Fin (2^a) × Fin (2^b)`.
`toFun x = (x / 2^b, x % 2^b)`, `invFun (hi, lo) = hi * 2^b + lo`. -/
def finPow2ProdEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    (⟨x.val / 2 ^ b, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact x.isLt⟩,
     ⟨x.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
  invFun p :=
    ⟨p.1.val * 2 ^ b + p.2.val, by
      have h1 : p.1.val + 1 ≤ 2 ^ a := p.1.isLt
      calc p.1.val * 2 ^ b + p.2.val
          < p.1.val * 2 ^ b + 2 ^ b := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * 2 ^ b := by ring
        _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (a + b) := (pow_add 2 a b).symm⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    rw [mul_comm]; exact Nat.div_add_mod x.val (2 ^ b)
  right_inv p := by
    rcases p with ⟨hi, lo⟩
    ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lo.isLt, add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lo.isLt]

/-- Explicit base-`2^b` digit equivalence `Fin (2^(m * b)) ≃ (Fin m → Fin (2^b))`.
`toFun x j = (x / 2^(j * b)) % 2^b`. -/
noncomputable def finPow2VecEquiv (m b : ℕ) : Fin (2 ^ (m * b)) ≃ (Fin m → Fin (2 ^ b)) := by
  have hq : 0 < 2 ^ b := by positivity
  let f : Fin (2 ^ (m * b)) → (Fin m → Fin (2 ^ b)) := fun x j =>
    ⟨(x.val / (2 ^ b) ^ j.val) % 2 ^ b, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective f := by
    cases m with
    | zero =>
      intro x y _
      apply Fin.ext
      have hx := x.isLt; have hy := y.isLt
      simp only [zero_mul, pow_zero] at hx hy; omega
    | succ m' =>
      intro x y hxy
      have hpow : 2 ^ ((m' + 1) * b) = (2 ^ b) ^ (m' + 1) := by
        rw [← pow_mul, mul_comm]
      let e := finCongr hpow
      have heq : e x = e y := baseQDigits_injective (2 ^ b) m' hq (by
        funext j
        have hj := congrFun hxy j
        simpa [e, f] using hj)
      exact e.injective heq
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]⟩)

lemma finPow2VecEquiv_apply (m b : ℕ) (x : Fin (2 ^ (m * b))) (j : Fin m) :
    (finPow2VecEquiv m b x j).val = (x.val / 2 ^ (j.val * b)) % 2 ^ b := by
  unfold finPow2VecEquiv
  cases m with
  | zero => exact j.elim0
  | succ m' =>
    simp only [Equiv.ofBijective_apply]
    rw [← pow_mul, mul_comm b j.val]

/-- Explicit `ZMod 2 ≃ Bool` equivalence (`1 ↔ true`, `0 ↔ false`). -/
def zmod2BoolEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> decide

/-- Explicit binary expansion equivalence `Fin (2^m) ≃ (Fin m → Bool)`. -/
noncomputable def finPow2BoolEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  (natToBitsEquiv m).trans (Equiv.arrowCongr (Equiv.refl (Fin m)) zmod2BoolEquiv)

lemma finPow2BoolEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) (j : Fin m) :
    finPow2BoolEquiv m x j = decide ((x.val / 2 ^ j.val) % 2 = 1) := by
  simp only [finPow2BoolEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, natToBitsEquiv, Equiv.ofBijective_apply, zmod2BoolEquiv, Equiv.coe_fn_mk]
  unfold natToBits
  by_cases h : (x.val / 2 ^ j.val) % 2 = 1 <;> simp [h]

/-- Explicit equivalence `Fin (2^(d * (2 * 3^k))) ≃ (Fin d → BinField k)`. -/
noncomputable def finPow2BinFieldVecEquiv (k d : ℕ) :
    Fin (2 ^ (d * (2 * 3 ^ k))) ≃ (Fin d → BinField k) :=
  (finPow2VecEquiv d (2 * 3 ^ k)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin d)) (natToBinFieldEquiv k))

/-- Explicit equivalence `(Fin 6 → Fin (3^k) → ZMod 2) ≃ (Fin (2 * 3^(k+1)) → ZMod 2)`:
concatenates 6 blocks of `3^k` bits into a single `6 * 3^k = 2 * 3^(k+1)` bit-vector. -/
def sixBlocksToBitsEquiv (k : ℕ) :
    (Fin 6 → Fin (3 ^ k) → ZMod 2) ≃ (Fin (2 * 3 ^ (k + 1)) → ZMod 2) where
  toFun blk idx :=
    blk ⟨idx.val / 3 ^ k, by
        have hpos : 0 < 3 ^ k := by positivity
        rw [Nat.div_lt_iff_lt_mul hpos]
        have h6 : 2 * 3 ^ (k + 1) = 6 * 3 ^ k := by rw [pow_succ]; ring
        omega⟩
      ⟨idx.val % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
  invFun v b r :=
    v ⟨b.val * 3 ^ k + r.val, by
      have h6 : 2 * 3 ^ (k + 1) = 6 * 3 ^ k := by rw [pow_succ]; ring
      have hb : b.val + 1 ≤ 6 := b.isLt
      calc b.val * 3 ^ k + r.val
          < b.val * 3 ^ k + 3 ^ k := Nat.add_lt_add_left r.isLt _
        _ = (b.val + 1) * 3 ^ k := by ring
        _ ≤ 6 * 3 ^ k := Nat.mul_le_mul_right _ hb
        _ = 2 * 3 ^ (k + 1) := h6.symm⟩
  left_inv blk := by
    funext b r; dsimp only
    congr 1
    · apply Fin.ext; dsimp only
      rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt r.isLt, add_zero]
    · apply Fin.ext; dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  right_inv v := by
    funext idx; dsimp only
    congr 1; apply Fin.ext; dsimp only
    rw [mul_comm]; exact Nat.div_add_mod idx.val (3 ^ k)

/-- Explicit equivalence `(Fin 18 → Fin (3^k) → ZMod 2) ≃ BinField (k+1) × (BinField (k+1) × BinField (k+1))`:
splits 18 blocks of `3^k` bits into 3 groups of 6 blocks (each `2 * 3^(k+1)` bits = 1 `BinField (k+1)` element). -/
noncomputable def explicitSeedStepEquiv (k : ℕ) :
    (Fin 18 → Fin (3 ^ k) → ZMod 2) ≃
      (BinField (k + 1) × (BinField (k + 1) × BinField (k + 1))) where
  toFun v :=
    let e := (sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))
    (e (fun b => v ⟨b.val, by omega⟩),
     (e (fun b => v ⟨6 + b.val, by omega⟩),
      e (fun b => v ⟨12 + b.val, by omega⟩)))
  invFun s i :=
    let e := (sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))
    if h1 : i.val < 6 then e.symm s.1 ⟨i.val, h1⟩
    else if h2 : i.val < 12 then e.symm s.2.1 ⟨i.val - 6, by omega⟩
    else e.symm s.2.2 ⟨i.val - 12, by omega⟩
  left_inv v := by
    funext i; dsimp only
    split_ifs with h1 h2
    · rw [Equiv.symm_apply_apply]
    · rw [Equiv.symm_apply_apply]; exact congrArg v (Fin.ext (by dsimp only; omega))
    · rw [Equiv.symm_apply_apply]; exact congrArg v (Fin.ext (by dsimp only; omega))
  right_inv s := by
    rcases s with ⟨s0, s1, s2⟩
    dsimp only
    have h0 : (fun b : Fin 6 =>
        if h1 : b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨b.val, h1⟩
        else if h2 : b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 := by
      funext b; simp [b.isLt]
    have h1 : (fun b : Fin 6 =>
        if h1 : 6 + b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨6 + b.val, h1⟩
        else if h2 : 6 + b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨6 + b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨6 + b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 := by
      funext b
      have ha : ¬ (6 + b.val < 6) := by omega
      have hb : 6 + b.val < 12 := by omega
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg _ (Fin.ext (by dsimp only; omega))
    have h2 : (fun b : Fin 6 =>
        if h1 : 12 + b.val < 6 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s0 ⟨12 + b.val, h1⟩
        else if h2 : 12 + b.val < 12 then ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s1 ⟨12 + b.val - 6, by omega⟩
        else ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 ⟨12 + b.val - 12, by omega⟩) =
        ((sixBlocksToBitsEquiv k).trans (bitsToBinFieldEquiv (k + 1))).symm s2 := by
      funext b
      have ha : ¬ (12 + b.val < 6) := by omega
      have hb : ¬ (12 + b.val < 12) := by omega
      simp only [ha, ↓reduceDIte, hb]
      exact congrArg _ (Fin.ext (by dsimp only; omega))
    rw [h0, h1, h2]
    simp

/-- Explicit `Fin (2^(6 * 3^k)) ≃ BinField k × (BinField k × BinField k)`. -/
noncomputable def explicitBinFieldSeedEquiv (k : ℕ) :
    Fin (2 ^ (6 * 3 ^ k)) ≃ (BinField k × (BinField k × BinField k)) :=
  (finPow2Cast (show 6 * 3 ^ k = 2 * 3 ^ k + (2 * 3 ^ k + 2 * 3 ^ k) by ring)).trans
    ((finPow2ProdEquiv (2 * 3 ^ k) (2 * 3 ^ k + 2 * 3 ^ k)).trans
      (Equiv.prodCongr (natToBinFieldEquiv k)
        ((finPow2ProdEquiv (2 * 3 ^ k) (2 * 3 ^ k)).trans
          (Equiv.prodCongr (natToBinFieldEquiv k) (natToBinFieldEquiv k)))))

end Erdos78CZ16

end

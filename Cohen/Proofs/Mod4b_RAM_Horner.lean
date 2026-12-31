module

public import Mod4a_RAM_Primitives

@[expose] public section


/-!
# Module 4b: Verified RAM Horner Polynomial Evaluation Matching `ZMod p` `evalCoeff`

Implements and verifies an exact 6-instruction-per-step Horner loop in `RAMProg` (`InRAM`)
reading bits directly from the read-only input tape `i[off .. off + w - 1]`:
- `hornerStepNat` / `hornerEvalNat`: pure functional specification of Horner's method mod `p`.
- `hornerEvalNat_cast_zmod`: proves `((hornerEvalNat i off p r w : ℕ) : ZMod p) = ∑ k : Fin w, bit(off+k) * r^k`.
- `progHornerBody` / `progHornerLoop`: 6-instruction body + `whileNZ` loop using `ramPW_bounded_loop`.
- `progHornerLoop_spec`: terminates in `≤ 8 * w + 1` fuel with exact `hornerEvalNat i off p r w`
  in `r_acc`, giving an `InRAM`-certified `O(w)`-fuel implementation of `Mod2f`'s polynomial hash!
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section HornerMath

/-- Bit read as `0` or `1` in `ℕ`. -/
def inputBitNat (i : List Bool) (idx : ℕ) : ℕ :=
  if i.getD idx false then 1 else 0

/-- Functional Horner evaluation of `i[off + n .. off + w - 1]` mod `p` (from high index down to `n`). -/
def hornerFrom (i : List Bool) (off p r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      hornerFrom i off p r k ((acc * r + inputBitNat i (off + k)) % p)

/-- Cast of `hornerFrom` into `ZMod p` equals the explicit polynomial sum. -/
lemma hornerFrom_cast_zmod (i : List Bool) (off p r : ℕ) :
    ∀ (k acc : ℕ),
      ((hornerFrom i off p r k acc : ℕ) : ZMod p) =
        (acc : ZMod p) * (r : ZMod p) ^ k +
          ∑ j : Fin k, (inputBitNat i (off + j.val) : ZMod p) * (r : ZMod p) ^ j.val
  | 0, acc => by simp [hornerFrom]
  | k + 1, acc => by
    unfold hornerFrom
    rw [hornerFrom_cast_zmod i off p r k ((acc * r + inputBitNat i (off + k)) % p)]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    ring

/-- Starting from `acc = 0`, `hornerFrom i off p r w 0` equals the polynomial evaluation in `ZMod p`. -/
theorem hornerFrom_zero_zmod (i : List Bool) (off p r w : ℕ) :
    ((hornerFrom i off p r w 0 : ℕ) : ZMod p) =
      ∑ j : Fin w, (inputBitNat i (off + j.val) : ZMod p) * (r : ZMod p) ^ j.val := by
  rw [hornerFrom_cast_zmod]
  simp

end HornerMath

section RAMHorner

/-- 6-instruction Horner loop body:
1. `r_ptr := r_ptr - r_one`
2. `r_tmp := i.getD r_ptr false`
3. `r_acc := r_acc * r_r`
4. `r_acc := r_acc + r_tmp`
5. `r_acc := r_acc % r_p`
6. `r_cnt := r_cnt - r_one` -/
def progHornerBody (r_acc r_cnt r_ptr r_r r_p r_one r_tmp : ℕ) : RAMProg :=
  .seq (progSub r_ptr r_ptr r_one)
    (.seq (progReadIn r_tmp r_ptr)
      (.seq (progMul r_acc r_acc r_r)
        (.seq (progAdd r_acc r_acc r_tmp)
          (.seq (progMod r_acc r_acc r_p)
            (progSub r_cnt r_cnt r_one)))))

/-- Full Horner loop: `while (r_cnt ≠ 0) do progHornerBody`. -/
def progHornerLoop (r_acc r_cnt r_ptr r_r r_p r_one r_tmp : ℕ) : RAMProg :=
  .whileNZ r_cnt (progHornerBody r_acc r_cnt r_ptr r_r r_p r_one r_tmp)

/-- Single-step exact specification of `progHornerBody` (consumes exactly 6 fuel). -/
lemma progHornerBody_spec
    (R r_acc r_cnt r_ptr r_r r_p r_one r_tmp : ℕ)
    (h_acc : r_acc < R + 1) (h_cnt : r_cnt < R + 1) (h_ptr : r_ptr < R + 1)
    (h_r : r_r < R + 1) (h_p : r_p < R + 1) (h_one : r_one < R + 1) (h_tmp : r_tmp < R + 1)
    -- Pairwise distinctness of modified registers vs read registers
    (h_ptr_one : r_ptr ≠ r_one) (h_ptr_acc : r_ptr ≠ r_acc) (h_ptr_r : r_ptr ≠ r_r)
    (h_ptr_p : r_ptr ≠ r_p) (h_ptr_cnt : r_ptr ≠ r_cnt) (h_ptr_tmp : r_ptr ≠ r_tmp)
    (h_tmp_acc : r_tmp ≠ r_acc) (h_tmp_r : r_tmp ≠ r_r) (h_tmp_p : r_tmp ≠ r_p)
    (h_tmp_cnt : r_tmp ≠ r_cnt) (h_tmp_one : r_tmp ≠ r_one)
    (h_acc_r : r_acc ≠ r_r) (h_acc_p : r_acc ≠ r_p) (h_acc_cnt : r_acc ≠ r_cnt)
    (h_acc_one : r_acc ≠ r_one) (h_cnt_one : r_cnt ≠ r_one)
    (h_cnt_r : r_cnt ≠ r_r) (h_cnt_p : r_cnt ≠ r_p)
    (c f : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1)
    (hf : 6 ≤ f)
    (hone_val : rs.getD r_one 0 = 1)
    (hcap_ptr : rs.getD r_ptr 0 - 1 ≤ c)
    (hcap_1 : 1 ≤ c)
    (hcap_mul : rs.getD r_acc 0 * rs.getD r_r 0 + 1 ≤ c)
    (hcap_cnt : rs.getD r_cnt 0 - 1 ≤ c) :
    let acc := rs.getD r_acc 0
    let cnt := rs.getD r_cnt 0
    let ptr := rs.getD r_ptr 0
    let r := rs.getD r_r 0
    let p := rs.getD r_p 0
    ∃ rs' : List ℕ,
      evalRAM R (progHornerBody r_acc r_cnt r_ptr r_r r_p r_one r_tmp) c f i rs m =
        some (f - 6, rs', m) ∧
      rs'.length = R + 1 ∧
      rs'.getD r_ptr 0 = ptr - 1 ∧
      rs'.getD r_acc 0 = (acc * r + inputBitNat i (ptr - 1)) % p ∧
      rs'.getD r_cnt 0 = cnt - 1 ∧
      rs'.getD r_r 0 = r ∧
      rs'.getD r_p 0 = p ∧
      rs'.getD r_one 0 = 1 := by
  intro acc cnt ptr r p
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 6 := ⟨f - 6, by omega⟩
  have hm_acc : r_acc % (R + 1) = r_acc := Nat.mod_eq_of_lt h_acc
  have hm_cnt : r_cnt % (R + 1) = r_cnt := Nat.mod_eq_of_lt h_cnt
  have hm_ptr : r_ptr % (R + 1) = r_ptr := Nat.mod_eq_of_lt h_ptr
  have hm_r : r_r % (R + 1) = r_r := Nat.mod_eq_of_lt h_r
  have hm_p : r_p % (R + 1) = r_p := Nat.mod_eq_of_lt h_p
  have hm_one : r_one % (R + 1) = r_one := Nat.mod_eq_of_lt h_one
  have hm_tmp : r_tmp % (R + 1) = r_tmp := Nat.mod_eq_of_lt h_tmp
  set bval := inputBitNat i (ptr - 1)
  have hbval_le1 : bval ≤ 1 := by unfold bval inputBitNat; split_ifs <;> omega
  have hcap_ar : acc * r + 1 ≤ c := hcap_mul
  have hcap_arb : acc * r + bval ≤ c := by omega
  -- Step 1: ptr := ptr - 1
  let rs1 := rs.set r_ptr (ptr - 1)
  have hlen1 : rs1.length = R + 1 := by simp [rs1, hlen]
  have hs1 : evalRAM R (progSub r_ptr r_ptr r_one) c (f' + 6) i rs m = some (f' + 5, rs1, m) := by
    simp only [evalRAM, progSub, ramPA, hm_ptr, hm_one]
    change some (f' + 5, rs.set r_ptr (min (ptr - rs.getD r_one 0) c), m) = some (f' + 5, rs1, m)
    rw [hone_val, min_eq_left hcap_ptr]
  -- Step 2: tmp := i.getD (ptr - 1) false
  let rs2 := rs1.set r_tmp bval
  have hlen2 : rs2.length = R + 1 := by simp [rs2, hlen1]
  have hr1_ptr : rs1.getD r_ptr 0 = ptr - 1 := getD_set_eq rs r_ptr (ptr - 1) (by omega)
  have hs2 : evalRAM R (progReadIn r_tmp r_ptr) c (f' + 5) i rs1 m = some (f' + 4, rs2, m) := by
    simp only [evalRAM, progReadIn, ramPA, hm_tmp, hm_ptr]
    rw [hr1_ptr]
    have hcap_b : min bval c = bval := min_eq_left (hbval_le1.trans hcap_1)
    change some (f' + 4, rs1.set r_tmp (min bval c), m) = some (f' + 4, rs2, m)
    rw [hcap_b]
  -- Step 3: acc := acc * r
  let rs3 := rs2.set r_acc (acc * r)
  have hlen3 : rs3.length = R + 1 := by simp [rs3, hlen2]
  have hr2_acc : rs2.getD r_acc 0 = acc := by
    rw [getD_set_ne rs1 r_tmp r_acc _ h_tmp_acc, getD_set_ne rs r_ptr r_acc _ h_ptr_acc]
  have hr2_r : rs2.getD r_r 0 = r := by
    rw [getD_set_ne rs1 r_tmp r_r _ h_tmp_r, getD_set_ne rs r_ptr r_r _ h_ptr_r]
  have hs3 : evalRAM R (progMul r_acc r_acc r_r) c (f' + 4) i rs2 m = some (f' + 3, rs3, m) := by
    simp only [evalRAM, progMul, ramPA, hm_acc, hm_r]
    rw [hr2_acc, hr2_r, min_eq_left (by omega : acc * r ≤ c)]
  -- Step 4: acc := acc + bval
  let rs4 := rs3.set r_acc (acc * r + bval)
  have hlen4 : rs4.length = R + 1 := by simp [rs4, hlen3]
  have hr3_acc : rs3.getD r_acc 0 = acc * r := getD_set_eq rs2 r_acc (acc * r) (by omega)
  have hr3_tmp : rs3.getD r_tmp 0 = bval := by
    rw [getD_set_ne rs2 r_acc r_tmp _ h_tmp_acc.symm, getD_set_eq rs1 r_tmp bval (by omega)]
  have hs4 : evalRAM R (progAdd r_acc r_acc r_tmp) c (f' + 3) i rs3 m = some (f' + 2, rs4, m) := by
    simp only [evalRAM, progAdd, ramPA, hm_acc, hm_tmp]
    rw [hr3_acc, hr3_tmp, min_eq_left hcap_arb]
  -- Step 5: acc := (acc * r + bval) % p
  let rs5 := rs4.set r_acc ((acc * r + bval) % p)
  have hlen5 : rs5.length = R + 1 := by simp [rs5, hlen4]
  have hr4_acc : rs4.getD r_acc 0 = acc * r + bval := getD_set_eq rs3 r_acc _ (by omega)
  have hr4_p : rs4.getD r_p 0 = p := by
    rw [getD_set_ne rs3 r_acc r_p _ h_acc_p, getD_set_ne rs2 r_acc r_p _ h_acc_p,
      getD_set_ne rs1 r_tmp r_p _ h_tmp_p, getD_set_ne rs r_ptr r_p _ h_ptr_p]
  have hs5 : evalRAM R (progMod r_acc r_acc r_p) c (f' + 2) i rs4 m = some (f' + 1, rs5, m) := by
    simp only [evalRAM, progMod, ramPA, hm_acc, hm_p]
    rw [hr4_acc, hr4_p, min_eq_left ((Nat.mod_le _ p).trans hcap_arb)]
  -- Step 6: cnt := cnt - 1
  let rs6 := rs5.set r_cnt (cnt - 1)
  have hlen6 : rs6.length = R + 1 := by simp [rs6, hlen5]
  have hr5_cnt : rs5.getD r_cnt 0 = cnt := by
    rw [getD_set_ne rs4 r_acc r_cnt _ h_acc_cnt, getD_set_ne rs3 r_acc r_cnt _ h_acc_cnt,
      getD_set_ne rs2 r_acc r_cnt _ h_acc_cnt, getD_set_ne rs1 r_tmp r_cnt _ h_tmp_cnt,
      getD_set_ne rs r_ptr r_cnt _ h_ptr_cnt]
  have hr5_one : rs5.getD r_one 0 = 1 := by
    rw [getD_set_ne rs4 r_acc r_one _ h_acc_one, getD_set_ne rs3 r_acc r_one _ h_acc_one,
      getD_set_ne rs2 r_acc r_one _ h_acc_one, getD_set_ne rs1 r_tmp r_one _ h_tmp_one,
      getD_set_ne rs r_ptr r_one _ h_ptr_one, hone_val]
  have hs6 : evalRAM R (progSub r_cnt r_cnt r_one) c (f' + 1) i rs5 m = some (f', rs6, m) := by
    simp only [evalRAM, progSub, ramPA, hm_cnt, hm_one]
    rw [hr5_cnt, hr5_one, min_eq_left hcap_cnt]
  refine ⟨rs6, ?_, hlen6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold progHornerBody
    rw [evalRAM_seq R _ _ _ _ _ _ _ hs1, evalRAM_seq R _ _ _ _ _ _ _ hs2,
      evalRAM_seq R _ _ _ _ _ _ _ hs3, evalRAM_seq R _ _ _ _ _ _ _ hs4,
      evalRAM_seq R _ _ _ _ _ _ _ hs5, hs6]
    simp
  · rw [getD_set_ne rs5 r_cnt r_ptr _ h_ptr_cnt.symm,
      getD_set_ne rs4 r_acc r_ptr _ h_ptr_acc.symm, getD_set_ne rs3 r_acc r_ptr _ h_ptr_acc.symm,
      getD_set_ne rs2 r_acc r_ptr _ h_ptr_acc.symm, getD_set_ne rs1 r_tmp r_ptr _ h_ptr_tmp.symm,
      hr1_ptr]
  · rw [getD_set_ne rs5 r_cnt r_acc _ h_acc_cnt.symm, getD_set_eq rs4 r_acc _ (by omega)]
  · exact getD_set_eq rs5 r_cnt _ (by omega)
  · rw [getD_set_ne rs5 r_cnt r_r _ h_cnt_r, getD_set_ne rs4 r_acc r_r _ h_acc_r,
      getD_set_ne rs3 r_acc r_r _ h_acc_r, getD_set_ne rs2 r_acc r_r _ h_acc_r, hr2_r]
  · rw [getD_set_ne rs5 r_cnt r_p _ h_cnt_p, getD_set_ne rs4 r_acc r_p _ h_acc_p, hr4_p]
  · rw [getD_set_ne rs5 r_cnt r_one _ h_cnt_one, hr5_one]

/-- **Full Verified RAM Horner Polynomial Evaluation Theorem**:
Using fixed registers `0..6` (`r_acc=0, r_cnt=1, r_ptr=2, r_r=3, r_p=4, r_one=5, r_tmp=6`) with
`6 < R + 1`, starting from `rs[0] = 0, rs[1] = w, rs[2] = off + w, rs[3] = r, rs[4] = p, rs[5] = 1`
with `0 < p`, fuel `f ≥ 8 * w + 1`, and cap `c ≥ max (p * r + 1) (off + w)`:
`progHornerLoop 0 1 2 3 4 5 6` terminates cleanly and leaves exact `hornerFrom i off p r w 0`
in register `0`! -/
theorem progHornerLoop_spec (R c f w off r p : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 6 < R + 1) (hlen : rs.length = R + 1)
    (hp : 0 < p) (hf : 8 * w + 1 ≤ f)
    (hcap_mul : p * r + 1 ≤ c) (hcap_ptr : off + w ≤ c)
    (h0 : rs.getD 0 0 = 0) (h1 : rs.getD 1 0 = w) (h2 : rs.getD 2 0 = off + w)
    (h3 : rs.getD 3 0 = r) (h4 : rs.getD 4 0 = p) (h5 : rs.getD 5 0 = 1) :
    ∃ k_fin r_fin m_fin,
      evalRAM R (progHornerLoop 0 1 2 3 4 5 6) c f i rs m = some (k_fin, r_fin, m_fin) ∧
      r_fin.getD 0 0 = hornerFrom i off p r w 0 := by
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun n fl regs _ =>
    regs.length = R + 1 ∧
    8 * n + 1 ≤ fl ∧
    n ≤ w ∧
    regs.getD 1 0 = n ∧
    regs.getD 2 0 = off + n ∧
    regs.getD 3 0 = r ∧
    regs.getD 4 0 = p ∧
    regs.getD 5 0 = 1 ∧
    (regs.getD 0 0 < p ∨ n = w ∧ regs.getD 0 0 = 0) ∧
    hornerFrom i off p r n (regs.getD 0 0) = hornerFrom i off p r w 0
  have hmod1 : 1 % (R + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hloop := ramPW_bounded_loop R 1 c (evalRAM R (progHornerBody 0 1 2 3 4 5 6)) i Inv
    (fun fl regs mem hinv => by
      rcases hinv with ⟨_, hfl, _, hc1, _, _, _, _, _, _⟩
      rw [hmod1]
      exact ⟨hc1, by omega⟩)
    (fun n fl regs mem hinv => by
      rcases hinv with ⟨hl, hfl, hnw, hc1, hc2, hc3, hc4, hc5, hacc_lt, hhor⟩
      rw [hmod1, hc1]
      refine ⟨by omega, by omega, ?_⟩
      have hacc_le_p : regs.getD 0 0 ≤ p := by
        rcases hacc_lt with hlt | ⟨_, h0'⟩ <;> omega
      have hbody := progHornerBody_spec R 0 1 2 3 4 5 6
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        c (fl - 1) i regs mem hl (by omega) hc5
        (by rw [hc2]; omega) (by omega)
        (by rw [hc3]; exact (Nat.add_le_add_right (Nat.mul_le_mul_right r hacc_le_p) 1).trans hcap_mul)
        (by rw [hc1]; omega)
      obtain ⟨rs', hbeval, hblen, hbptr, hbacc, hbcnt, hbr, hbp, hbone⟩ := hbody
      refine ⟨fl - 8, rs', mem, ?_, by omega, ?_⟩
      · have heq_f : fl - 1 - 6 = (fl - 8) + 1 := by omega
        rw [heq_f] at hbeval
        exact hbeval
      · refine ⟨hblen, by omega, by omega, by rw [hbcnt, hc1]; omega,
          by rw [hbptr, hc2]; omega, by rw [hbr, hc3], by rw [hbp, hc4], hbone, ?_, ?_⟩
        · left; rw [hbacc, hc4]; exact Nat.mod_lt _ hp
        · rw [hbacc, hc2, hc3, hc4]
          have hsub : off + (n + 1) - 1 = off + n := by omega
          rw [hsub]
          rw [← hhor]
          rfl)
    w f rs m
    ⟨hlen, hf, le_rfl, h1, h2, h3, h4, h5, Or.inr ⟨rfl, h0⟩, by rw [h0]⟩
  obtain ⟨k_fin, r_fin, m_fin, heval, hinv0⟩ := hloop
  refine ⟨k_fin, r_fin, m_fin, heval, ?_⟩
  rcases hinv0 with ⟨_, _, _, _, _, _, _, _, _, hhor0⟩
  simpa [hornerFrom] using hhor0

end RAMHorner

end Erdos78CZ16

end

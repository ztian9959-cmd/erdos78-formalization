module

public import Mod4e_RAM_Depth3Full

@[expose] public section


/-!
# AG_VarDegRAM: Single Fixed Variable-Degree `rsPart` Depth-3 RAM Evaluator (`InRAM 17`)

Upgrades `Mod4e.progDepth3Full d` (which hardcoded the degree `d` as a Lean parameter) to a
**single fixed `RAMProg`** `progDepth3Var` (0 Lean parameters, 18 registers `0..17`) that reads
the variable degree `d` from register `15` and evaluates the 3-layer `rsPart` resilient function
for ANY `(d, p, w)` in explicit fuel `O(d * w * p^(d + 1))`:
1. `progEvalCodeVar`: `whileNZ` loop (`ramPW` on register `16`) wrapping `Mod4d.progEvalCodeStep`,
   proved via `Mod4a.ramPW_bounded_loop` (`10 * k + 1` fuel) to compute `evalCodeRec p x k code acc xpow`.
2. `progClauseBitVar`: single clause-bit evaluator (`10 * d + 8` fuel, 0 parameters).
3. `progDepth3Var`: single fixed 3-layer evaluator (`InRAM 17`), proved via
   `Mod4e.progForAll_var_spec` and `Mod4e.progExists_var_spec` to agree identically with
   `∀ code < p^d, ∃ b < p, ∀ x < w, m[x * p + evalCodeRec p x d code (b%p) (x%p)] = true`.
-/

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section VarDegRAM

/-- Single fixed `whileNZ` loop (0 Lean parameters!) computing `evalCodeRec` for `r_dcnt = 16` steps.
Uses registers: `10` (`code`), `11` (`acc`), `12` (`xpow`), `7` (`x`), `1` (`p`), `13` (`dig`),
`3` (`one`), `16` (`dcnt`). -/
def progEvalCodeVar : RAMProg :=
  .whileNZ 16 (.seq (progEvalCodeStep 10 11 12 7 1 13) (progSub 16 16 3))

/-- Exact fuel & correctness specification of `progEvalCodeVar` (`10 * k + 1` fuel). -/
lemma progEvalCodeVar_spec (c p : ℕ) (hp : 0 < p) (i : List Bool) (m : List Bool)
    (hcap_p2 : p + p * p ≤ c)
    (k f : ℕ) (rs : List ℕ)
    (hlen : rs.length = 18)
    (hr1 : rs.getD 1 0 = p)
    (hr3 : rs.getD 3 0 = 1)
    (hr16 : rs.getD 16 0 = k)
    (hcap10 : rs.getD 10 0 ≤ c)
    (hr11 : rs.getD 11 0 < p)
    (hr12 : rs.getD 12 0 < p)
    (hr7 : rs.getD 7 0 < p)
    (hcapk : k ≤ c)
    (hf : 10 * k + 1 ≤ f) :
    ∃ rs' : List ℕ,
      evalRAM 17 progEvalCodeVar c f i rs m = some (f - (10 * k + 1), rs', m) ∧
      rs'.length = 18 ∧
      rs'.getD 11 0 = evalCodeRec p (rs.getD 7 0) k (rs.getD 10 0) (rs.getD 11 0) (rs.getD 12 0) ∧
      ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → rs'.getD j 0 = rs.getD j 0 := by
  let x := rs.getD 7 0
  let target := evalCodeRec p x k (rs.getD 10 0) (rs.getD 11 0) (rs.getD 12 0)
  let Inv : ℕ → ℕ → List ℕ → List Bool → Prop := fun n f_cur r_cur m_cur =>
    m_cur = m ∧
    f_cur = f - 10 * (k - n) ∧
    n ≤ k ∧
    r_cur.length = 18 ∧
    r_cur.getD 1 0 = p ∧
    r_cur.getD 3 0 = 1 ∧
    r_cur.getD 7 0 = x ∧
    r_cur.getD 16 0 = n ∧
    r_cur.getD 10 0 ≤ c ∧
    r_cur.getD 11 0 < p ∧
    r_cur.getD 12 0 < p ∧
    evalCodeRec p x n (r_cur.getD 10 0) (r_cur.getD 11 0) (r_cur.getD 12 0) = target ∧
    ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → r_cur.getD j 0 = rs.getD j 0
  have hloop := ramPW_bounded_loop 17 16 c
    (evalRAM 17 (.seq (progEvalCodeStep 10 11 12 7 1 13) (progSub 16 16 3))) i Inv
    (fun f_cur r_cur m_cur ⟨_, hf_cur, _, _, _, _, _, hr16_cur, _, _, _, _, _⟩ =>
      ⟨by simpa using hr16_cur, by omega⟩)
    (fun n f_cur r_cur m_cur
      ⟨hm_cur, hf_cur, hn_le, hlen_c, hr1_c, hr3_c, hr7_c, hr16_c, hcap10_c, hr11_c, hr12_c, hrec_c, hpres_c⟩ => by
      cases hm_cur
      have hne : r_cur.getD (16 % (17 + 1)) 0 ≠ 0 := by
        rw [show 16 % (17 + 1) = 16 by decide, hr16_c]; omega
      have hf_ge : 10 ≤ f_cur := by omega
      have hcap_mul1 : r_cur.getD 11 0 + (r_cur.getD 10 0 % r_cur.getD 1 0) * r_cur.getD 12 0 ≤ c := by
        rw [hr1_c]
        have hmod : r_cur.getD 10 0 % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp)
        have hmul : (r_cur.getD 10 0 % p) * r_cur.getD 12 0 ≤ p * p :=
          Nat.mul_le_mul hmod (Nat.le_of_lt hr12_c)
        omega
      have hcap_mul2 : r_cur.getD 12 0 * r_cur.getD 7 0 ≤ c := by
        rw [hr7_c]
        have hmul : r_cur.getD 12 0 * x ≤ p * p :=
          Nat.mul_le_mul (Nat.le_of_lt hr12_c) (Nat.le_of_lt hr7)
        omega
      obtain ⟨r1, hr1_eval, hr1_len, hr1_10, hr1_11, hr1_12, hr1_pres⟩ :=
        progEvalCodeStep_spec 17 10 11 12 7 1 13
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          c (f_cur - 1) i r_cur m hlen_c (by omega) hcap10_c hcap_mul1 hcap_mul2
      have hr1_16 : r1.getD 16 0 = n + 1 := by
        rw [hr1_pres 16 (by decide) (by decide) (by decide) (by decide), hr16_c]
      have hr1_3 : r1.getD 3 0 = 1 := by
        rw [hr1_pres 3 (by decide) (by decide) (by decide) (by decide), hr3_c]
      have hr1_1 : r1.getD 1 0 = p := by
        rw [hr1_pres 1 (by decide) (by decide) (by decide) (by decide), hr1_c]
      have hr1_7 : r1.getD 7 0 = x := by
        rw [hr1_pres 7 (by decide) (by decide) (by decide) (by decide), hr7_c]
      obtain ⟨f2, hf2⟩ : ∃ f2, f_cur - 1 - 7 = f2 + 2 := ⟨f_cur - 10, by omega⟩
      have hsub_eval : evalRAM 17 (progSub 16 16 3) c (f_cur - 1 - 7) i r1 m =
          some (f2 + 1, r1.set 16 n, m) := by
        rw [hf2]; unfold evalRAM progSub ramPA; dsimp only
        rw [hr1_16, hr1_3]
        have hmin : min (n + 1 - 1) c = n := by omega
        rw [hmin]; rfl
      let r2 := r1.set 16 n
      refine ⟨hne, by omega, f2, r2, m, ?_, by omega, rfl, by omega, by omega,
        by simp [r2, hr1_len],
        by rw [getD_set_ne r1 16 1 n (by decide), hr1_1],
        by rw [getD_set_ne r1 16 3 n (by decide), hr1_3],
        by rw [getD_set_ne r1 16 7 n (by decide), hr1_7],
        getD_set_eq r1 16 n (by omega),
        by rw [getD_set_ne r1 16 10 n (by decide), hr1_10, hr1_c]; exact (Nat.div_le_self _ _).trans hcap10_c,
        by rw [getD_set_ne r1 16 11 n (by decide), hr1_11, hr1_c]; exact Nat.mod_lt _ hp,
        by rw [getD_set_ne r1 16 12 n (by decide), hr1_12, hr1_c]; exact Nat.mod_lt _ hp,
        ?_, ?_⟩
      · rw [evalRAM_seq _ _ _ _ _ _ _ _ hr1_eval]; exact hsub_eval
      · rw [getD_set_ne r1 16 10 n (by decide), hr1_10, hr1_c,
          getD_set_ne r1 16 11 n (by decide), hr1_11, hr1_c,
          getD_set_ne r1 16 12 n (by decide), hr1_12, hr1_c, hr7_c]
        exact hrec_c
      · intro j hj10 hj11 hj12 hj13 hj16
        rw [getD_set_ne r1 16 j n hj16.symm, hr1_pres j hj10 hj11 hj12 hj13,
          hpres_c j hj10 hj11 hj12 hj13 hj16])
    k f rs m ⟨rfl, by simp, le_refl k, hlen, hr1, hr3, rfl, hr16, hcap10, hr11, hr12, rfl,
      fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨k_fin, r_fin, m_fin, heval, hm_fin, hf_fin, _, hlen_fin, _, _, _, _, _, _, _, hrec_fin, hpres_fin⟩ := hloop
  subst hm_fin
  have hkfin_eq : k_fin = f - (10 * k + 1) := by omega
  rw [hkfin_eq] at heval
  exact ⟨r_fin, heval, hlen_fin, hrec_fin, hpres_fin⟩

/-- Single fixed clause-bit evaluator (0 Lean parameters!) reading `d` from register `15`.
Consumes exact `10 * d + 8` fuel. -/
def progClauseBitVar : RAMProg :=
  .seq (progAdd 10 4 14)
    (.seq (progMod 11 5 1)
      (.seq (progMod 12 7 1)
        (.seq (progAdd 16 15 14)
          (.seq progEvalCodeVar
            (.seq (progMul 13 7 1)
              (.seq (progAdd 13 13 11)
                (progReadMem 9 13)))))))

/-- Exact fuel & correctness specification of `progClauseBitVar` (`10 * d + 8` fuel). -/
lemma progClauseBitVar_spec (d c f p w : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hp : 0 < p) (hw_le_p : w ≤ p) (hlen : rs.length = 18)
    (hr1 : rs.getD 1 0 = p) (hr3 : rs.getD 3 0 = 1)
    (hr14 : rs.getD 14 0 = 0) (hr15 : rs.getD 15 0 = d)
    (hx_lt : rs.getD 7 0 < w)
    (hcap_1 : 1 ≤ c) (hcap_code : rs.getD 4 0 ≤ c) (hcap_d : d ≤ c)
    (hcap_p2 : p + p * p ≤ c) (hcap_wp : w * p + p ≤ c)
    (hf : 10 * d + 8 ≤ f) :
    let code := rs.getD 4 0
    let b := rs.getD 5 0
    let x := rs.getD 7 0
    ∃ rs' : List ℕ,
      evalRAM 17 progClauseBitVar c f i rs m = some (f - (10 * d + 8), rs', m) ∧
      rs'.length = 18 ∧
      rs'.getD 9 0 = (if m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true then 1 else 0) ∧
      ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 → rs'.getD j 0 = rs.getD j 0 := by
  intro code b x
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + (10 * d + 8) := ⟨f - (10 * d + 8), by omega⟩
  have h1 : evalRAM 17 (progAdd 10 4 14) c (f' + (10 * d + 8)) i rs m =
      some (f' + (10 * d + 7), rs.set 10 code, m) := by
    have heq : f' + (10 * d + 8) = (f' + (10 * d + 7)) + 1 := by omega
    rw [heq]; unfold evalRAM progAdd ramPA; dsimp only
    rw [hr14, add_zero, Nat.min_eq_left hcap_code]; rfl
  let r1 := rs.set 10 code
  have hr1_len : r1.length = 18 := by simp [r1, hlen]
  have h2 : evalRAM 17 (progMod 11 5 1) c (f' + (10 * d + 7)) i r1 m =
      some (f' + (10 * d + 6), r1.set 11 (b % p), m) := by
    have heq : f' + (10 * d + 7) = (f' + (10 * d + 6)) + 1 := by omega
    rw [heq]; unfold evalRAM progMod ramPA; dsimp only
    rw [getD_set_ne rs 10 5 code (by decide), getD_set_ne rs 10 1 code (by decide), hr1]
    have hmin : min (b % p) c = b % p := by
      have : b % p < p := Nat.mod_lt _ hp
      omega
    rw [hmin]; rfl
  let r2 := r1.set 11 (b % p)
  have hr2_len : r2.length = 18 := by simp [r2, hr1_len]
  have h3 : evalRAM 17 (progMod 12 7 1) c (f' + (10 * d + 6)) i r2 m =
      some (f' + (10 * d + 5), r2.set 12 (x % p), m) := by
    have heq : f' + (10 * d + 6) = (f' + (10 * d + 5)) + 1 := by omega
    rw [heq]; unfold evalRAM progMod ramPA; dsimp only
    rw [getD_set_ne r1 11 7 _ (by decide), getD_set_ne rs 10 7 _ (by decide),
      getD_set_ne r1 11 1 _ (by decide), getD_set_ne rs 10 1 _ (by decide), hr1]
    have hmin : min (x % p) c = x % p := by
      have : x % p < p := Nat.mod_lt _ hp
      omega
    rw [hmin]; rfl
  let r3 := r2.set 12 (x % p)
  have hr3_len : r3.length = 18 := by simp [r3, hr2_len]
  have h4 : evalRAM 17 (progAdd 16 15 14) c (f' + (10 * d + 5)) i r3 m =
      some (f' + (10 * d + 4), r3.set 16 d, m) := by
    have heq : f' + (10 * d + 5) = (f' + (10 * d + 4)) + 1 := by omega
    rw [heq]; unfold evalRAM progAdd ramPA; dsimp only
    rw [getD_set_ne r2 12 15 _ (by decide), getD_set_ne r1 11 15 _ (by decide),
      getD_set_ne rs 10 15 _ (by decide), hr15,
      getD_set_ne r2 12 14 _ (by decide), getD_set_ne r1 11 14 _ (by decide),
      getD_set_ne rs 10 14 _ (by decide), hr14, add_zero, Nat.min_eq_left hcap_d]; rfl
  let r4 := r3.set 16 d
  have hr4_len : r4.length = 18 := by simp [r4, hr3_len]
  have hr4_1 : r4.getD 1 0 = p := by
    rw [getD_set_ne r3 16 1 _ (by decide), getD_set_ne r2 12 1 _ (by decide),
      getD_set_ne r1 11 1 _ (by decide), getD_set_ne rs 10 1 _ (by decide), hr1]
  have hr4_3 : r4.getD 3 0 = 1 := by
    rw [getD_set_ne r3 16 3 _ (by decide), getD_set_ne r2 12 3 _ (by decide),
      getD_set_ne r1 11 3 _ (by decide), getD_set_ne rs 10 3 _ (by decide), hr3]
  have hr4_7 : r4.getD 7 0 = x := by
    rw [getD_set_ne r3 16 7 _ (by decide), getD_set_ne r2 12 7 _ (by decide),
      getD_set_ne r1 11 7 _ (by decide), getD_set_ne rs 10 7 _ (by decide)]
  have hr4_10 : r4.getD 10 0 = code := by
    rw [getD_set_ne r3 16 10 _ (by decide), getD_set_ne r2 12 10 _ (by decide),
      getD_set_ne r1 11 10 _ (by decide), getD_set_eq rs 10 _ (by omega)]
  have hr4_11 : r4.getD 11 0 = b % p := by
    rw [getD_set_ne r3 16 11 _ (by decide), getD_set_ne r2 12 11 _ (by decide),
      getD_set_eq r1 11 _ (by omega)]
  have hr4_12 : r4.getD 12 0 = x % p := by
    rw [getD_set_ne r3 16 12 _ (by decide), getD_set_eq r2 12 _ (by omega)]
  have hr4_16 : r4.getD 16 0 = d := getD_set_eq r3 16 _ (by omega)
  obtain ⟨r5, h5, hr5_len, hr5_11, hr5_pres⟩ :=
    progEvalCodeVar_spec c p hp i m hcap_p2 d (f' + (10 * d + 4)) r4 hr4_len hr4_1 hr4_3 hr4_16
      (by rw [hr4_10]; exact hcap_code) (by rw [hr4_11]; exact Nat.mod_lt _ hp)
      (by rw [hr4_12]; exact Nat.mod_lt _ hp) (by rw [hr4_7]; exact lt_of_lt_of_le hx_lt hw_le_p)
      hcap_d (by omega)
  have hf5 : f' + (10 * d + 4) - (10 * d + 1) = f' + 3 := by omega
  rw [hf5] at h5
  rw [hr4_7, hr4_10, hr4_11, hr4_12] at hr5_11
  let val := evalCodeRec p x d code (b % p) (x % p)
  have hval_lt : val < p := by
    have hrec : ∀ k co ac xp, ac < p → evalCodeRec p x k co ac xp < p := by
      intro k; induction k with
      | zero => intro _ _ _ hac; exact hac
      | succ j ih => intro co ac xp _; exact ih _ _ _ (Nat.mod_lt _ hp)
    exact hrec d code (b % p) (x % p) (Nat.mod_lt _ hp)
  have hr5_7 : r5.getD 7 0 = x := by
    rw [hr5_pres 7 (by decide) (by decide) (by decide) (by decide) (by decide), hr4_7]
  have hr5_1 : r5.getD 1 0 = p := by
    rw [hr5_pres 1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4_1]
  have h6 : evalRAM 17 (progMul 13 7 1) c (f' + 3) i r5 m =
      some (f' + 2, r5.set 13 (x * p), m) := by
    unfold evalRAM progMul ramPA; dsimp only
    rw [hr5_7, hr5_1]
    have hxp : x * p ≤ c := by
      have : x * p ≤ w * p := Nat.mul_le_mul_right p (Nat.le_of_lt hx_lt)
      omega
    rw [Nat.min_eq_left hxp]; rfl
  let r6 := r5.set 13 (x * p)
  have hr6_len : r6.length = 18 := by simp [r6, hr5_len]
  have h7 : evalRAM 17 (progAdd 13 13 11) c (f' + 2) i r6 m =
      some (f' + 1, r6.set 13 (x * p + val), m) := by
    unfold evalRAM progAdd ramPA; dsimp only
    rw [getD_set_eq r5 13 _ (by omega), getD_set_ne r5 13 11 _ (by decide), hr5_11]
    have haddr : x * p + val ≤ c := by
      have : x * p ≤ w * p := Nat.mul_le_mul_right p (Nat.le_of_lt hx_lt)
      omega
    rw [Nat.min_eq_left haddr]; rfl
  let r7 := r6.set 13 (x * p + val)
  have hr7_len : r7.length = 18 := by simp [r7, hr6_len]
  have h8 : evalRAM 17 (progReadMem 9 13) c (f' + 1) i r7 m =
      some (f', r7.set 9 (if m.getD (x * p + val) false = true then 1 else 0), m) := by
    unfold evalRAM progReadMem ramPA; dsimp only
    rw [getD_set_eq r6 13 _ (by omega)]
    have hmin : min (if m.getD (x * p + val) false = true then 1 else 0) c =
        if m.getD (x * p + val) false = true then 1 else 0 := by
      split_ifs <;> omega
    rw [hmin]; rfl
  let r8 := r7.set 9 (if m.getD (x * p + val) false = true then 1 else 0)
  refine ⟨r8, ?_, by simp [r8, hr7_len], getD_set_eq r7 9 _ (by omega), ?_⟩
  · have hsub : f' + (10 * d + 8) - (10 * d + 8) = f' := by omega
    rw [hsub]
    unfold progClauseBitVar
    rw [evalRAM_seq _ _ _ _ _ _ _ _ h1,
      evalRAM_seq _ _ _ _ _ _ _ _ h2,
      evalRAM_seq _ _ _ _ _ _ _ _ h3,
      evalRAM_seq _ _ _ _ _ _ _ _ h4,
      evalRAM_seq _ _ _ _ _ _ _ _ h5,
      evalRAM_seq _ _ _ _ _ _ _ _ h6,
      evalRAM_seq _ _ _ _ _ _ _ _ h7]
    exact h8
  · intro j hj9 hj10 hj11 hj12 hj13 hj16
    rw [getD_set_ne r7 9 j _ hj9.symm,
      getD_set_ne r6 13 j _ hj13.symm,
      getD_set_ne r5 13 j _ hj13.symm,
      hr5_pres j hj10 hj11 hj12 hj13 hj16,
      getD_set_ne r3 16 j _ hj16.symm,
      getD_set_ne r2 12 j _ hj12.symm,
      getD_set_ne r1 11 j _ hj11.symm,
      getD_set_ne rs 10 j _ hj10.symm]

/-- **Single Fixed Variable-Degree Depth-3 `rsPart` RAM Program (0 Lean Parameters!)**:
Reads `p` from reg `1`, `w` from reg `2`, `1` from reg `3`, `p^d` from reg `4`, `0` from reg `14`,
`d` from reg `15`, and outputs the depth-3 resilient evaluation in register `0`! -/
def progDepth3Var : RAMProg :=
  progForAll 4 0 6 3
    (.seq (progAdd 5 1 14)
      (progExists 5 6 8 3
        (.seq (progAdd 7 2 14)
          (progForAll 7 8 9 3 progClauseBitVar))))

/-- **Variable-Degree Depth-3 Resilient Function RAM Theorem**:
A SINGLE FIXED `RAMProg` (`progDepth3Var`, certified `InRAM 17` via `evalRAM_inRAM 17 progDepth3Var`)
evaluates `∀ code < p^d, ∃ b < p, ∀ x < w, m[x * p + evalCodeRec p x d code (b%p) (x%p)] = true`
for ALL `(d, p, w)` in explicit polynomial fuel! -/
theorem progDepth3Var_spec (d c f p w : ℕ) (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hp : 0 < p) (hw_le_p : w ≤ p) (hlen : rs.length = 18)
    (hr1 : rs.getD 1 0 = p) (hr2 : rs.getD 2 0 = w)
    (hr3 : rs.getD 3 0 = 1) (hr4 : rs.getD 4 0 = p ^ d)
    (hr14 : rs.getD 14 0 = 0) (hr15 : rs.getD 15 0 = d)
    (hcap_1 : 1 ≤ c) (hcap_pd : p ^ d ≤ c) (hcap_d : d ≤ c)
    (hcap_p2 : p + p * p ≤ c) (hcap_wp : w * p + p ≤ c) (hcap_w : w ≤ c) (hcap_p : p ≤ c)
    (hf : (((((10 * d + 8) + 4) * w + 3) + 6) * p + 3 + 4) * p ^ d + 2 ≤ f) :
    ∃ (rem : ℕ) (rs' : List ℕ),
      evalRAM 17 progDepth3Var c f i rs m = some (rem, rs', m) ∧
      rs'.length = 18 ∧
      rs'.getD 0 0 =
        (if ∀ code < p ^ d, ∃ b < p, ∀ x < w,
          m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true
         then 1 else 0) := by
  let Bx : ℕ := 10 * d + 8
  let Bb : ℕ := (Bx + 4) * w + 3
  let Bc : ℕ := (Bb + 6) * p + 3
  have houter := progForAll_var_spec 17 4 0 6 3
    (.seq (progAdd 5 1 14) (progExists 5 6 8 3 (.seq (progAdd 7 2 14) (progForAll 7 8 9 3 progClauseBitVar))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c f (p ^ d) Bc i rs m
    (fun code => ∃ b < p, ∀ x < w, m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
    (fun rs_x => rs_x.getD 1 0 = p ∧ rs_x.getD 2 0 = w ∧ rs_x.getD 14 0 = 0 ∧ rs_x.getD 15 0 = d)
    (fun rs_x v ⟨h1, h2, h14, h15⟩ => ⟨by rw [getD_set_ne rs_x 4 1 v (by decide), h1],
      by rw [getD_set_ne rs_x 4 2 v (by decide), h2],
      by rw [getD_set_ne rs_x 4 14 v (by decide), h14],
      by rw [getD_set_ne rs_x 4 15 v (by decide), h15]⟩)
    (fun rs_x v ⟨h1, h2, h14, h15⟩ => ⟨by rw [getD_set_ne rs_x 0 1 v (by decide), h1],
      by rw [getD_set_ne rs_x 0 2 v (by decide), h2],
      by rw [getD_set_ne rs_x 0 14 v (by decide), h14],
      by rw [getD_set_ne rs_x 0 15 v (by decide), h15]⟩)
    hlen hr4 hr3 ⟨hr1, hr2, hr14, hr15⟩ hcap_1 hcap_pd hf
    (fun code f_c rs_c hcode hfc hlen_c hcnt_c hone_c _ ⟨h1_c, h2_c, h14_c, h15_c⟩ => by
      obtain ⟨f_c1, hfc1⟩ : ∃ f_c1, f_c = f_c1 + 1 := ⟨f_c - 1, by omega⟩
      have hset5 : evalRAM 17 (progAdd 5 1 14) c f_c i rs_c m =
          some (f_c1, rs_c.set 5 p, m) := by
        rw [hfc1]; unfold evalRAM progAdd ramPA; dsimp only
        rw [h1_c, h14_c, add_zero, Nat.min_eq_left hcap_p]; rfl
      let rs_c1 := rs_c.set 5 p
      have hmid := progExists_var_spec 17 5 6 8 3
        (.seq (progAdd 7 2 14) (progForAll 7 8 9 3 progClauseBitVar))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        c f_c1 p Bb i rs_c1 m
        (fun b => ∀ x < w, m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
        (fun rs_y => rs_y.getD 0 0 = rs_c.getD 0 0 ∧ rs_y.getD 1 0 = p ∧ rs_y.getD 2 0 = w ∧
          rs_y.getD 4 0 = code ∧ rs_y.getD 14 0 = 0 ∧ rs_y.getD 15 0 = d)
        (fun rs_y v ⟨h0, h1, h2, h4, h14, h15⟩ =>
          ⟨by rw [getD_set_ne rs_y 5 0 v (by decide), h0],
           by rw [getD_set_ne rs_y 5 1 v (by decide), h1],
           by rw [getD_set_ne rs_y 5 2 v (by decide), h2],
           by rw [getD_set_ne rs_y 5 4 v (by decide), h4],
           by rw [getD_set_ne rs_y 5 14 v (by decide), h14],
           by rw [getD_set_ne rs_y 5 15 v (by decide), h15]⟩)
        (fun rs_y v ⟨h0, h1, h2, h4, h14, h15⟩ =>
          ⟨by rw [getD_set_ne rs_y 6 0 v (by decide), h0],
           by rw [getD_set_ne rs_y 6 1 v (by decide), h1],
           by rw [getD_set_ne rs_y 6 2 v (by decide), h2],
           by rw [getD_set_ne rs_y 6 4 v (by decide), h4],
           by rw [getD_set_ne rs_y 6 14 v (by decide), h14],
           by rw [getD_set_ne rs_y 6 15 v (by decide), h15]⟩)
        (by simp [rs_c1, hlen_c]) (getD_set_eq rs_c 5 p (by omega))
        (by rw [getD_set_ne rs_c 5 3 p (by decide), hone_c])
        ⟨by rw [getD_set_ne rs_c 5 0 p (by decide)],
         by rw [getD_set_ne rs_c 5 1 p (by decide), h1_c],
         by rw [getD_set_ne rs_c 5 2 p (by decide), h2_c],
         by rw [getD_set_ne rs_c 5 4 p (by decide), hcnt_c],
         by rw [getD_set_ne rs_c 5 14 p (by decide), h14_c],
         by rw [getD_set_ne rs_c 5 15 p (by decide), h15_c]⟩
        hcap_1 hcap_p (by dsimp only [Bc] at hfc; omega)
        (fun b f_b rs_b hb hfb hlen_b hcnt_b hone_b _ ⟨h0_b, h1_b, h2_b, h4_b, h14_b, h15_b⟩ => by
          obtain ⟨f_b1, hfb1⟩ : ∃ f_b1, f_b = f_b1 + 1 := ⟨f_b - 1, by omega⟩
          have hset7 : evalRAM 17 (progAdd 7 2 14) c f_b i rs_b m =
              some (f_b1, rs_b.set 7 w, m) := by
            rw [hfb1]; unfold evalRAM progAdd ramPA; dsimp only
            rw [h2_b, h14_b, add_zero, Nat.min_eq_left hcap_w]; rfl
          let rs_b1 := rs_b.set 7 w
          have hinner := progForAll_var_spec 17 7 8 9 3 progClauseBitVar
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            c f_b1 w Bx i rs_b1 m
            (fun x => m.getD (x * p + evalCodeRec p x d code (b % p) (x % p)) false = true)
            (fun rs_z => rs_z.getD 0 0 = rs_c.getD 0 0 ∧ rs_z.getD 1 0 = p ∧ rs_z.getD 2 0 = w ∧
              rs_z.getD 4 0 = code ∧ rs_z.getD 5 0 = b ∧ rs_z.getD 6 0 = rs_b.getD 6 0 ∧
              rs_z.getD 14 0 = 0 ∧ rs_z.getD 15 0 = d)
            (fun rs_z v ⟨h0, h1, h2, h4, h5, h6, h14, h15⟩ =>
              ⟨by rw [getD_set_ne rs_z 7 0 v (by decide), h0],
               by rw [getD_set_ne rs_z 7 1 v (by decide), h1],
               by rw [getD_set_ne rs_z 7 2 v (by decide), h2],
               by rw [getD_set_ne rs_z 7 4 v (by decide), h4],
               by rw [getD_set_ne rs_z 7 5 v (by decide), h5],
               by rw [getD_set_ne rs_z 7 6 v (by decide), h6],
               by rw [getD_set_ne rs_z 7 14 v (by decide), h14],
               by rw [getD_set_ne rs_z 7 15 v (by decide), h15]⟩)
            (fun rs_z v ⟨h0, h1, h2, h4, h5, h6, h14, h15⟩ =>
              ⟨by rw [getD_set_ne rs_z 8 0 v (by decide), h0],
               by rw [getD_set_ne rs_z 8 1 v (by decide), h1],
               by rw [getD_set_ne rs_z 8 2 v (by decide), h2],
               by rw [getD_set_ne rs_z 8 4 v (by decide), h4],
               by rw [getD_set_ne rs_z 8 5 v (by decide), h5],
               by rw [getD_set_ne rs_z 8 6 v (by decide), h6],
               by rw [getD_set_ne rs_z 8 14 v (by decide), h14],
               by rw [getD_set_ne rs_z 8 15 v (by decide), h15]⟩)
            (by simp [rs_b1, hlen_b]) (getD_set_eq rs_b 7 w (by omega))
            (by rw [getD_set_ne rs_b 7 3 w (by decide), hone_b])
            ⟨by rw [getD_set_ne rs_b 7 0 w (by decide), h0_b],
             by rw [getD_set_ne rs_b 7 1 w (by decide), h1_b],
             by rw [getD_set_ne rs_b 7 2 w (by decide), h2_b],
             by rw [getD_set_ne rs_b 7 4 w (by decide), h4_b],
             by rw [getD_set_ne rs_b 7 5 w (by decide), hcnt_b],
             by rw [getD_set_ne rs_b 7 6 w (by decide)],
             by rw [getD_set_ne rs_b 7 14 w (by decide), h14_b],
             by rw [getD_set_ne rs_b 7 15 w (by decide), h15_b]⟩
            hcap_1 hcap_w (by dsimp only [Bb] at hfb; omega)
            (fun x f_x rs_x hx hfx hlen_x hcnt_x hone_x _ ⟨h0_x, h1_x, h2_x, h4_x, h5_x, h6_x, h14_x, h15_x⟩ => by
              obtain ⟨rs_x', hbit, hlen_x', h9_x', hpres_x'⟩ :=
                progClauseBitVar_spec d c f_x p w i rs_x m hp hw_le_p hlen_x h1_x hone_x h14_x h15_x
                  (by rw [hcnt_x]; exact hx) hcap_1
                  (by rw [h4_x]; exact (Nat.le_of_lt hcode).trans hcap_pd)
                  hcap_d hcap_p2 hcap_wp hfx
              rw [h4_x, h5_x, hcnt_x] at h9_x'
              refine ⟨f_x - Bx, rs_x', hbit, le_rfl, Nat.sub_le _ _, hlen_x',
                by rw [hpres_x' 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcnt_x],
                by rw [hpres_x' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone_x],
                by rw [hpres_x' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
                h9_x',
                ⟨by rw [hpres_x' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0_x],
                 by rw [hpres_x' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_x],
                 by rw [hpres_x' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2_x],
                 by rw [hpres_x' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4_x],
                 by rw [hpres_x' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5_x],
                 by rw [hpres_x' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6_x],
                 by rw [hpres_x' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14_x],
                 by rw [hpres_x' 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15_x]⟩⟩)
          obtain ⟨rem_x, rs_x', hinner_eval, hrx_lo, hrx_hi, hlen_x', _, hone_x', hres_x',
            ⟨h0', h1', h2', h4', h5', h6', h14', h15'⟩⟩ := hinner
          refine ⟨rem_x, rs_x', ?_, by omega, by omega, hlen_x', h5', hone_x',
            h6', hres_x', ⟨h0', h1', h2', h4', h14', h15'⟩⟩
          rw [evalRAM_seq _ _ _ _ _ _ _ _ hset7]; exact hinner_eval)
      obtain ⟨rem_b, rs_b', hmid_eval, hrb_lo, hrb_hi, hlen_b', _, hone_b', hres_b',
        ⟨h0', h1', h2', h4', h14', h15'⟩⟩ := hmid
      refine ⟨rem_b, rs_b', ?_, by omega, by omega, hlen_b', h4', hone_b', h0', hres_b',
        ⟨h1', h2', h14', h15'⟩⟩
      rw [evalRAM_seq _ _ _ _ _ _ _ _ hset5]; exact hmid_eval)
  obtain ⟨rem, rs', heval, _, _, hlen', _, _, hres', _⟩ := houter
  exact ⟨rem, rs', heval, hlen', hres'⟩

end VarDegRAM

end Erdos78CZ16

end

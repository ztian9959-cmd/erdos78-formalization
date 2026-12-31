module

public import AG_RAMOpTM2

@[expose] public section


/-!
# AG_RAMOpSpec: Unified Correctness & `O(B^2)` Step Bound for All 10 `RAMProg` Opcodes

Proves `compileOp_spec`: for EVERY `o : ℕ` (`const`, `add`, `sub`, `mul`, `div`, `mod`, `le`,
`readMem`, `writeMem`, `readIn`), `compileOp R o d a b emb ret` transforms
`ramState R i rs m` into `ramState R i' (evalOpExt R o d a b i rs m).1 m'` (preserving all
`getD` observations on `i` and `m`) in at most `6 * B^2 + 20 * B + 20` `TM2` steps!
-/

open Turing Function

namespace Erdos78CZ16

section CompileOpSpec

private lemma kA_ne_kB (R : ℕ) : kA R ≠ kB R := Fin.ne_of_val_ne (by simp [kA, kB])
private lemma kA_ne_kC (R : ℕ) : kA R ≠ kC R := Fin.ne_of_val_ne (by simp [kA, kC])
private lemma kA_ne_kD (R : ℕ) : kA R ≠ kD R := Fin.ne_of_val_ne (by simp [kA, kD])
private lemma kB_ne_kC (R : ℕ) : kB R ≠ kC R := Fin.ne_of_val_ne (by simp [kB, kC])
private lemma kB_ne_kD (R : ℕ) : kB R ≠ kD R := Fin.ne_of_val_ne (by simp [kB, kD])
private lemma kC_ne_kD (R : ℕ) : kC R ≠ kD R := Fin.ne_of_val_ne (by simp [kC, kD])
private lemma kA_ne_kMemL (R : ℕ) : kA R ≠ kMemL R := Fin.ne_of_val_ne (by simp [kA, kMemL])
private lemma kA_ne_kMemR (R : ℕ) : kA R ≠ kMemR R := Fin.ne_of_val_ne (by simp [kA, kMemR])
private lemma kMemL_ne_kMemR (R : ℕ) : kMemL R ≠ kMemR R := Fin.ne_of_val_ne (by simp [kMemL, kMemR])
private lemma kC_ne_kMemL (R : ℕ) : kC R ≠ kMemL R := Fin.ne_of_val_ne (by simp [kC, kMemL])
private lemma kC_ne_kMemR (R : ℕ) : kC R ≠ kMemR R := Fin.ne_of_val_ne (by simp [kC, kMemR])
private lemma kA_ne_kInL (R : ℕ) : kA R ≠ kInL R := Fin.ne_of_val_ne (by simp [kA, kInL])
private lemma kA_ne_kIn (R : ℕ) : kA R ≠ kIn R := Fin.ne_of_val_ne (by simp [kA, kIn])
private lemma kInL_ne_kIn (R : ℕ) : kInL R ≠ kIn R := Fin.ne_of_val_ne (by simp [kInL, kIn])
private lemma kC_ne_kInL (R : ℕ) : kC R ≠ kInL R := Fin.ne_of_val_ne (by simp [kC, kInL])
private lemma kC_ne_kIn (R : ℕ) : kC R ≠ kIn R := Fin.ne_of_val_ne (by simp [kC, kIn])

set_option linter.unusedSimpArgs false in
/-- Unified correctness & polynomial step bound for ALL 10 opcodes of `compileOp`. -/
theorem compileOp_spec {Λ : Type*} (R : ℕ) (M : Λ → BStmt (RAMStk R) Λ)
    (o d a b : ℕ) (emb : OpLabel → Λ) (ret : Λ)
    (hM : ∀ l : OpLabel, M (emb l) = compileOp R o d a b emb ret l)
    (i m : List Bool) (rs : List ℕ) (hlen : rs.length = R + 1)
    (v : Bool) (B : ℕ) (hB : ∀ r, rs.getD r 0 ≤ B) :
    let res := evalOpExt R o d a b i rs m
    ∃ (i' m' : List Bool) (v' : Bool) (t : ℕ),
      (∀ j, i'.getD j false = i.getD j false) ∧
      (∀ j, m'.getD j false = res.2.getD j false) ∧
      i'.length ≤ max i.length (B + 1) ∧
      m'.length ≤ max m.length (B + 1) ∧
      t ≤ 6 * B ^ 2 + 20 * B + 20 ∧
      StepTo (TM2.step M) ⟨some (emb 0), v, ramState R i rs m⟩
        ⟨some ret, v', ramState R i' res.1 m'⟩ t := by
  let S0 := ramState R i rs m
  let x := rs.getD (a % (R + 1)) 0
  let y := rs.getD (b % (R + 1)) 0
  let v_d := rs.getD (d % (R + 1)) 0
  have hxB : x ≤ B := hB _
  have hyB : y ≤ B := hB _
  have hdB : v_d ≤ B := hB _
  have hAB := kA_ne_kB R
  have hAC := kA_ne_kC R
  have hAD := kA_ne_kD R
  have hBC := kB_ne_kC R
  have hBD := kB_ne_kD R
  have hCD := kC_ne_kD R
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · -- o = 0: const a
    have hs1 := stmtClear_steps M (kReg R d) (emb 0) (emb 1) (hM 0) (List.replicate v_d true) v S0
      (ramState_kReg R d i rs m)
    let S1 := update S0 (kReg R d) []
    have hs2 : StepTo (TM2.step M) ⟨some (emb 1), false, S1⟩
        ⟨some ret, false, update S1 (kReg R d) (List.replicate a true ++ S1 (kReg R d))⟩ 1 := by
      apply StepTo.single
      rw [TM2.step, hM 1]
      change some (TM2.stepAux (stmtPushN (kReg R d) a (TM2.Stmt.goto fun _ => ret)) false S1) = _
      simp only [stepAux_stmtPushN, TM2.stepAux]
    have hupd : update S1 (kReg R d) (List.replicate a true ++ S1 (kReg R d)) =
        ramState R i (rs.set (d % (R + 1)) a) m := by
      rw [← ramState_update_reg R d a i rs m hlen]
      funext k; by_cases hk : k = kReg R d
      · subst hk; simp [S1]
      · simp [S1, S0, hk]
    rw [hupd] at hs2
    refine ⟨i, m, false, (List.replicate v_d true).length + 1 + 1,
      fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_, hs1.trans hs2⟩
    simp only [List.length_replicate]; omega
  · -- o = 1: add a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hs1 := stepCopyUnary M (kReg R b) (kB R) (kD R) (kReg_ne_kB R b) (kReg_ne_kD R b) hBD
      (emb 2) (emb 3) (emb 4) (hM 2) (hM 3) y false S1
      (by simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]) (by simp [S1, S0, hAD.symm, ramState_kD])
    let S2 := update S1 (kB R) (List.replicate y true ++ S1 (kB R))
    have hs2 := stmtPour_steps M (kA R) (kC R) hAC (emb 4) (emb 5) (hM 4) (List.replicate x true) false S2
      (by simp [S2, hAB, hS1_A])
    let S3 := update (update S2 (kA R) []) (kC R) ((List.replicate x true).reverse ++ S2 (kC R))
    have hs3 := stmtPour_steps M (kB R) (kC R) hBC (emb 5) (emb 6) (hM 5) (List.replicate y true) false S3
      (by simp [S3, S2, S1, S0, hBC, hAB.symm, ramState_kB])
    let S4 := update (update S3 (kB R) []) (kC R) ((List.replicate y true).reverse ++ S3 (kC R))
    have hS4_C : S4 (kC R) = List.replicate (y + x) true := by
      simp [S4, S3, S2, S1, S0, hAC.symm, hBC.symm, ramState_kC]
    have hs4 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 6) (emb 7) ret
      (hM 6) (hM 7) (y + x) false S4 hS4_C
    have hupd : update (update S4 (kC R) []) (kReg R d) (List.replicate (y + x) true) =
        ramState R i (rs.set (d % (R + 1)) (x + y)) m := by
      rw [Nat.add_comm y x, ← ramState_update_reg R d (x + y) i rs m hlen]
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkC : k = kC R
        · subst hkC; simp [S0, ramState_kC, hkd]
        · by_cases hkB : k = kB R
          · subst hkB; simp [S4, S0, ramState_kB, hkd, hkC]
          · by_cases hkA : k = kA R
            · subst hkA; simp [S4, S3, S0, ramState_kA, hkd, hkC, hkB]
            · simp [S4, S3, S2, S1, S0, hkd, hkC, hkB, hkA]
    rw [hupd] at hs4
    have hS4_rd : (S4 (kReg R d)).length = v_d := by
      simp [S4, S3, S2, S1, S0, kReg_ne_kC R d, kReg_ne_kB R d, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
    refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
      (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
    rw [hS4_rd]; simp only [List.length_replicate]; omega
  · -- o = 2: sub a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hs1 := stepCopyUnary M (kReg R b) (kB R) (kD R) (kReg_ne_kB R b) (kReg_ne_kD R b) hBD
      (emb 2) (emb 3) (emb 4) (hM 2) (hM 3) y false S1
      (by simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]) (by simp [S1, S0, hAD.symm, ramState_kD])
    let S2 := update S1 (kB R) (List.replicate y true ++ S1 (kB R))
    have hs2 := stmtSubLoop_steps M (kA R) (kB R) hAB (emb 4) (emb 5) (emb 5) (hM 4) x y false S2
      (by simp [S2, hAB, hS1_A]) (by simp [S2, S1, S0, hAB.symm, ramState_kB])
    simp only [ite_self] at hs2
    let S3 := update (update S2 (kA R) (List.replicate (x - y) true)) (kB R) (List.replicate (y - x) true)
    have hs3 := stmtClear_steps M (kB R) (emb 5) (emb 6) (hM 5) (List.replicate (y - x) true) false S3
      (by simp [S3])
    let S4 := update S3 (kB R) []
    have hs4 := stepClearPourUnary M (kA R) (kReg R d) (kReg_ne_kA R d).symm (emb 6) (emb 7) ret
      (hM 6) (hM 7) (x - y) false S4 (by simp [S4, S3, hAB])
    have hupd : update (update S4 (kA R) []) (kReg R d) (List.replicate (x - y) true) =
        ramState R i (rs.set (d % (R + 1)) (x - y)) m := by
      rw [← ramState_update_reg R d (x - y) i rs m hlen]
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkA : k = kA R
        · subst hkA; simp [S0, ramState_kA, hkd]
        · by_cases hkB : k = kB R
          · subst hkB; simp [S4, S0, ramState_kB, hkd, hkA]
          · simp [S4, S3, S2, S1, S0, hkd, hkA, hkB]
    rw [hupd] at hs4
    have hS4_rd : (S4 (kReg R d)).length = v_d := by
      simp [S4, S3, S2, S1, S0, kReg_ne_kB R d, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
    refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
      (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
    rw [hS4_rd]; simp only [List.length_replicate]; omega
  · -- o = 3: mul a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hs1 := stepCopyUnary M (kReg R b) (kB R) (kD R) (kReg_ne_kB R b) (kReg_ne_kD R b) hBD
      (emb 2) (emb 3) (emb 4) (hM 2) (hM 3) y false S1
      (by simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]) (by simp [S1, S0, hAD.symm, ramState_kD])
    let S2 := update S1 (kB R) (List.replicate y true ++ S1 (kB R))
    have hs2 := stepMulLoop M (kA R) (kB R) (kC R) (kD R) hAB hAC hAD hBC hBD hCD
      (emb 4) (emb 5) (emb 6) (emb 7) (hM 4) (hM 5) (hM 6) x y 0 false S2
      (by simp [S2, hAB, hS1_A]) (by simp [S2, S1, S0, hAB.symm, ramState_kB])
      (by simp [S2, S1, S0, hBC.symm, hAC.symm, ramState_kC])
      (by simp [S2, S1, S0, hBD.symm, hAD.symm, ramState_kD])
    let S3 := update (update S2 (kA R) []) (kC R) (List.replicate (x * y + 0) true)
    have hs3 := stmtClear_steps M (kB R) (emb 7) (emb 8) (hM 7) (List.replicate y true) false S3
      (by simp [S3, S2, S1, S0, hBC, hAB.symm, ramState_kB])
    let S4 := update S3 (kB R) []
    have hs4 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 8) (emb 9) ret
      (hM 8) (hM 9) (x * y) false S4 (by simp [S4, S3, hBC.symm])
    have hupd : update (update S4 (kC R) []) (kReg R d) (List.replicate (x * y) true) =
        ramState R i (rs.set (d % (R + 1)) (x * y)) m := by
      rw [← ramState_update_reg R d (x * y) i rs m hlen]
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkC : k = kC R
        · subst hkC; simp [S0, ramState_kC, hkd]
        · by_cases hkB : k = kB R
          · subst hkB; simp [S4, S0, ramState_kB, hkd, hkC]
          · by_cases hkA : k = kA R
            · subst hkA; simp [S4, S3, S0, ramState_kA, hkd, hkC, hkB]
            · simp [S4, S3, S2, S1, S0, hkd, hkC, hkB, hkA]
    rw [hupd] at hs4
    have hS4_rd : (S4 (kReg R d)).length = v_d := by
      simp [S4, S3, S2, S1, S0, kReg_ne_kB R d, kReg_ne_kC R d, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
    refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
      (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
    rw [hS4_rd]; simp only [List.length_replicate]
    have hxy : x * y ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hxB hyB
    nlinarith
  · -- o = 4: div a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hS1_rb : S1 (kReg R b) = List.replicate y true := by
      simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]
    by_cases hy0 : y = 0
    · have hs1 : StepTo (TM2.step M) ⟨some (emb 2), false, S1⟩ ⟨some (emb 8), false, S1⟩ 1 := by
        apply StepTo.single
        rw [TM2.step, hM 2]
        change some (TM2.stepAux (TM2.Stmt.peek (kReg R b) (fun _ o => o.isSome)
          (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => emb 3) (TM2.Stmt.goto fun _ => emb 8)))
          false S1) = _
        simp only [TM2.stepAux, hS1_rb, hy0, List.replicate_zero, List.head?_nil,
          Option.isSome_none, id_eq, Bool.cond_false]
      have hs2 := stmtClear_steps M (kA R) (emb 8) (emb 9) (hM 8) (List.replicate x true) false S1 hS1_A
      let S2 := update S1 (kA R) []
      have hs3 := stmtClear_steps M (kB R) (emb 9) (emb 10) (hM 9) [] false S2
        (by simp [S2, S1, S0, hAB.symm, ramState_kB])
      let S3 := update S2 (kB R) []
      have hs4 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 10) (emb 11) ret
        (hM 10) (hM 11) 0 false S3 (by simp [S3, S2, S1, S0, hBC.symm, hAC.symm, ramState_kC])
      have hupd : update (update S3 (kC R) []) (kReg R d) (List.replicate 0 true) =
          ramState R i (rs.set (d % (R + 1)) (x / y)) m := by
        rw [hy0, Nat.div_zero, ← ramState_update_reg R d 0 i rs m hlen]
        funext k; by_cases hkd : k = kReg R d
        · subst hkd; simp
        · by_cases hkC : k = kC R
          · subst hkC; simp [S0, ramState_kC, hkd]
          · by_cases hkB : k = kB R
            · subst hkB; simp [S3, S0, ramState_kB, hkd, hkC]
            · by_cases hkA : k = kA R
              · subst hkA; simp [S3, S2, S0, ramState_kA, hkd, hkC, hkB]
              · simp [S3, S2, S1, S0, hkd, hkC, hkB, hkA]
      rw [hupd] at hs4
      have hS3_rd : (S3 (kReg R d)).length = v_d := by
        simp [S3, S2, S1, S0, kReg_ne_kB R d, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
      refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
        (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
      rw [hS3_rd]; simp only [List.length_replicate, List.length_nil]; omega
    · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
      have hs1 : StepTo (TM2.step M) ⟨some (emb 2), false, S1⟩ ⟨some (emb 3), true, S1⟩ 1 := by
        apply StepTo.single
        rw [TM2.step, hM 2]
        change some (TM2.stepAux (TM2.Stmt.peek (kReg R b) (fun _ o => o.isSome)
          (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => emb 3) (TM2.Stmt.goto fun _ => emb 8)))
          false S1) = _
        have hrep : List.replicate y true = true :: List.replicate (y - 1) true := by
          conv_lhs => rw [← Nat.sub_add_cancel hy_pos, List.replicate_succ]
        simp only [TM2.stepAux, hS1_rb, hrep, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true]
      obtain ⟨a', b', v', t_loop, ha', hb', ht_loop, hs2⟩ :=
        stepDivLoop M (kReg R b) (kA R) (kB R) (kC R) (kD R) (kReg_ne_kA R b) (kReg_ne_kB R b)
          (kReg_ne_kC R b) (kReg_ne_kD R b) hAB hAC hAD hBC hBD hCD
          (emb 3) (emb 4) (emb 5) (emb 6) (emb 7) (emb 8)
          (hM 3) (hM 4) (hM 5) (hM 6) (hM 7) y hy_pos x 0 true S1 hS1_rb hS1_A
          (by simp [S1, S0, hAB.symm, ramState_kB])
          (by simp [S1, S0, hAC.symm, ramState_kC])
          (by simp [S1, S0, hAD.symm, ramState_kD])
      let S2 := update (update (update S1 (kA R) (List.replicate a' true)) (kB R)
        (List.replicate b' true)) (kC R) (List.replicate (x / y + 0) true)
      have hs3 := stmtClear_steps M (kA R) (emb 8) (emb 9) (hM 8) (List.replicate a' true) v' S2
        (by simp [S2, hAC, hAB])
      let S3 := update S2 (kA R) []
      have hs4 := stmtClear_steps M (kB R) (emb 9) (emb 10) (hM 9) (List.replicate b' true) false S3
        (by simp [S3, S2, hAB.symm, hBC])
      let S4 := update S3 (kB R) []
      have hs5 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 10) (emb 11) ret
        (hM 10) (hM 11) (x / y) false S4 (by simp [S4, S3, S2, hBC.symm, hAC.symm])
      have hupd : update (update S4 (kC R) []) (kReg R d) (List.replicate (x / y) true) =
          ramState R i (rs.set (d % (R + 1)) (x / y)) m := by
        rw [← ramState_update_reg R d (x / y) i rs m hlen]
        funext k; by_cases hkd : k = kReg R d
        · subst hkd; simp
        · by_cases hkC : k = kC R
          · subst hkC; simp [S0, ramState_kC, hkd]
          · by_cases hkB : k = kB R
            · subst hkB; simp [S4, S0, ramState_kB, hkd, hkC]
            · by_cases hkA : k = kA R
              · subst hkA; simp [S4, S3, S0, ramState_kA, hkd, hkC, hkB]
              · simp [S4, S3, S2, S1, S0, hkd, hkC, hkB, hkA]
      rw [hupd] at hs5
      have hS4_rd : (S4 (kReg R d)).length = v_d := by
        simp [S4, S3, S2, S1, S0, kReg_ne_kB R d, kReg_ne_kA R d, kReg_ne_kC R d, ramState_kReg, x, y, v_d]
      refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
        ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5⟩
      rw [hS4_rd]; simp only [List.length_replicate]
      have hdiv_le : x / y ≤ B := (Nat.div_le_self x y).trans hxB
      have hmul_le : (x / y + 1) * (3 * y + 4) ≤ 3 * B ^ 2 + 7 * B + 4 := by
        have h1 : (x / y) * y ≤ x := Nat.div_mul_le_self x y
        have : (x / y + 1) * (3 * y + 4) = 3 * ((x / y) * y) + 4 * (x / y) + 3 * y + 4 := by ring
        have hB2 : 0 ≤ B ^ 2 := Nat.zero_le _
        nlinarith
      omega
  · -- o = 5: mod a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hS1_rb : S1 (kReg R b) = List.replicate y true := by
      simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]
    by_cases hy0 : y = 0
    · have hs1 : StepTo (TM2.step M) ⟨some (emb 2), false, S1⟩ ⟨some (emb 11), false, S1⟩ 1 := by
        apply StepTo.single
        rw [TM2.step, hM 2]
        change some (TM2.stepAux (TM2.Stmt.peek (kReg R b) (fun _ o => o.isSome)
          (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => emb 3) (TM2.Stmt.goto fun _ => emb 11)))
          false S1) = _
        simp only [TM2.stepAux, hS1_rb, hy0, List.replicate_zero, List.head?_nil,
          Option.isSome_none, id_eq, Bool.cond_false]
      have hs2 := stepClearPourUnary M (kA R) (kReg R d) (kReg_ne_kA R d).symm (emb 11) (emb 12) ret
        (hM 11) (hM 12) x false S1 hS1_A
      have hupd : update (update S1 (kA R) []) (kReg R d) (List.replicate x true) =
          ramState R i (rs.set (d % (R + 1)) (x % y)) m := by
        rw [hy0, Nat.mod_zero, ← ramState_update_reg R d x i rs m hlen]
        funext k; by_cases hkd : k = kReg R d
        · subst hkd; simp
        · by_cases hkA : k = kA R
          · subst hkA; simp [S0, ramState_kA, hkd]
          · simp [S1, S0, hkd, hkA]
      rw [hupd] at hs2
      have hS1_rd : (S1 (kReg R d)).length = v_d := by
        simp [S1, S0, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
      refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
        (hs0.trans hs1).trans hs2⟩
      rw [hS1_rd]; omega
    · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
      have hs1 : StepTo (TM2.step M) ⟨some (emb 2), false, S1⟩ ⟨some (emb 3), true, S1⟩ 1 := by
        apply StepTo.single
        rw [TM2.step, hM 2]
        change some (TM2.stepAux (TM2.Stmt.peek (kReg R b) (fun _ o => o.isSome)
          (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => emb 3) (TM2.Stmt.goto fun _ => emb 11)))
          false S1) = _
        have hrep : List.replicate y true = true :: List.replicate (y - 1) true := by
          conv_lhs => rw [← Nat.sub_add_cancel hy_pos, List.replicate_succ]
        simp only [TM2.stepAux, hS1_rb, hrep, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true]
      obtain ⟨v', t_loop, ht_loop, hs2⟩ :=
        stepModLoop M (kReg R b) (kA R) (kB R) (kD R) (kReg_ne_kA R b) (kReg_ne_kB R b)
          (kReg_ne_kD R b) hAB hAD hBD (emb 3) (emb 4) (emb 5) (emb 6) (emb 7) (emb 8) (emb 9)
          (emb 10) (emb 11) (hM 3) (hM 4) (hM 5) (hM 6) (hM 7) (hM 8) (hM 9) (hM 10) y hy_pos x
          true S1 hS1_rb hS1_A (by simp [S1, S0, hAB.symm, ramState_kB])
          (by simp [S1, S0, hAD.symm, ramState_kD])
      let S2 := update S1 (kA R) (List.replicate (x % y) true)
      have hs3 := stepClearPourUnary M (kA R) (kReg R d) (kReg_ne_kA R d).symm (emb 11) (emb 12) ret
        (hM 11) (hM 12) (x % y) v' S2 (by simp [S2])
      have hupd : update (update S2 (kA R) []) (kReg R d) (List.replicate (x % y) true) =
          ramState R i (rs.set (d % (R + 1)) (x % y)) m := by
        rw [← ramState_update_reg R d (x % y) i rs m hlen]
        funext k; by_cases hkd : k = kReg R d
        · subst hkd; simp
        · by_cases hkA : k = kA R
          · subst hkA; simp [S0, ramState_kA, hkd]
          · simp [S2, S1, S0, hkd, hkA]
      rw [hupd] at hs3
      have hS2_rd : (S2 (kReg R d)).length = v_d := by
        simp [S2, S1, S0, kReg_ne_kA R d, ramState_kReg, x, y, v_d]
      refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
        ((hs0.trans hs1).trans hs2).trans hs3⟩
      rw [hS2_rd]
      have hmod_le : x % y ≤ B := (Nat.mod_le x y).trans hxB
      have hmul_le : (x / y + 1) * (3 * y + 3) + 3 * y + 6 ≤ 3 * B ^ 2 + 12 * B + 9 := by
        have h1 : (x / y) * y ≤ x := Nat.div_mul_le_self x y
        have hdiv : x / y ≤ B := (Nat.div_le_self x y).trans hxB
        have : (x / y + 1) * (3 * y + 3) + 3 * y + 6 =
            3 * ((x / y) * y) + 3 * (x / y) + 6 * y + 9 := by ring
        have hB2 : 0 ≤ B ^ 2 := Nat.zero_le _
        nlinarith
      omega
  · -- o = 6: le a b
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hs1 := stepCopyUnary M (kReg R b) (kB R) (kD R) (kReg_ne_kB R b) (kReg_ne_kD R b) hBD
      (emb 2) (emb 3) (emb 4) (hM 2) (hM 3) y false S1
      (by simp [S1, S0, kReg_ne_kA R b, ramState_kReg, x, y, v_d]) (by simp [S1, S0, hAD.symm, ramState_kD])
    let S2 := update S1 (kB R) (List.replicate y true ++ S1 (kB R))
    have hs2 := stmtSubLoop_steps M (kA R) (kB R) hAB (emb 4) (emb 5) (emb 6) (hM 4) x y false S2
      (by simp [S2, hAB, hS1_A]) (by simp [S2, S1, S0, hAB.symm, ramState_kB])
    let S3 := update (update S2 (kA R) (List.replicate (x - y) true)) (kB R) (List.replicate (y - x) true)
    let res_val := if x ≤ y then 1 else 0
    have hs3 : ∃ t3 ≤ 1, StepTo (TM2.step M)
        ⟨some (if x ≤ y then emb 5 else emb 6), false, S3⟩
        ⟨some (emb 6), false, update S3 (kC R) (List.replicate res_val true)⟩ t3 := by
      by_cases hxy : x ≤ y
      · rw [if_pos hxy]
        refine ⟨1, le_rfl, StepTo.single ?_⟩
        rw [TM2.step, hM 5]
        change some (TM2.stepAux (TM2.Stmt.push (kC R) (fun _ => true)
          (TM2.Stmt.goto fun _ => emb 6)) false S3) = _
        simp only [TM2.stepAux, res_val, if_pos hxy]
        congr 2
      · rw [if_neg hxy]
        refine ⟨0, Nat.zero_le _, ?_⟩
        have hupd : update S3 (kC R) (List.replicate res_val true) = S3 := by
          simp only [res_val, if_neg hxy, List.replicate_zero]
          funext k; by_cases hkC : k = kC R
          · subst hkC; simp [S3, S2, S1, S0, hBC.symm, hAC.symm, ramState_kC]
          · simp [hkC]
        rw [hupd]; exact StepTo.refl _
    obtain ⟨t3, ht3, hs3⟩ := hs3
    let S4 := update S3 (kC R) (List.replicate res_val true)
    have hs4 := stmtClear_steps M (kA R) (emb 6) (emb 7) (hM 6) (List.replicate (x - y) true) false S4
      (by simp [S4, S3, hAC, hAB])
    let S5 := update S4 (kA R) []
    have hs5 := stmtClear_steps M (kB R) (emb 7) (emb 8) (hM 7) (List.replicate (y - x) true) false S5
      (by simp [S5, S4, S3, hAB.symm, hBC])
    let S6 := update S5 (kB R) []
    have hs6 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 8) (emb 9) ret
      (hM 8) (hM 9) res_val false S6 (by simp [S6, S5, S4, hBC.symm, hAC.symm])
    have hupd : update (update S6 (kC R) []) (kReg R d) (List.replicate res_val true) =
        ramState R i (rs.set (d % (R + 1)) res_val) m := by
      rw [← ramState_update_reg R d res_val i rs m hlen]
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkC : k = kC R
        · subst hkC; simp [S0, ramState_kC, hkd]
        · by_cases hkB : k = kB R
          · subst hkB; simp [S6, S0, ramState_kB, hkd, hkC]
          · by_cases hkA : k = kA R
            · subst hkA; simp [S6, S5, S0, ramState_kA, hkd, hkC, hkB]
            · simp [S6, S5, S4, S3, S2, S1, S0, hkd, hkC, hkB, hkA]
    rw [hupd] at hs6
    have hS6_rd : (S6 (kReg R d)).length = v_d := by
      simp [S6, S5, S4, S3, S2, S1, S0, kReg_ne_kB R d, kReg_ne_kA R d, kReg_ne_kC R d, ramState_kReg, x, y, v_d]
    refine ⟨i, m, false, _, fun _ => rfl, fun _ => rfl, le_max_left _ _, le_max_left _ _, ?_,
      (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6⟩
    rw [hS6_rd]; simp only [List.length_replicate]
    have hres_le : res_val ≤ 1 := by dsimp only [res_val]; split_ifs <;> omega
    omega
  · -- o = 7: readMem a
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hAmL := kA_ne_kMemL R
    have hAmR := kA_ne_kMemR R
    have hmLR := kMemL_ne_kMemR R
    have hCmL := kC_ne_kMemL R
    have hCmR := kC_ne_kMemR R
    obtain ⟨l', r', hl'_len, hr'_len, hget, hhead, hs1⟩ :=
      stmtZipFwd_steps M (kA R) (kMemL R) (kMemR R) hAmL hAmR hmLR (emb 2) (emb 3) (hM 2) x false S1 hS1_A
    have hS1_mL : S1 (kMemL R) = [] := by simp [S1, S0, hAmL.symm, ramState_kMemL]
    have hS1_mR : S1 (kMemR R) = m := by simp [S1, S0, hAmR.symm, ramState_kMemR]
    rw [hS1_mL, List.length_nil, zero_add] at hl'_len
    rw [hS1_mR] at hr'_len
    rw [hS1_mL, hS1_mR, List.reverse_nil, List.nil_append] at hget
    rw [hS1_mL, hS1_mR, List.length_nil, zero_add, List.reverse_nil, List.nil_append] at hhead
    let S2 := update (update (update S1 (kA R) []) (kMemR R) r') (kMemL R) l'
    let bval := m.getD x false
    let res_val := if bval then 1 else 0
    have hs2 : StepTo (TM2.step M) ⟨some (emb 3), false, S2⟩
        ⟨some (emb 4), bval, update S2 (kC R) (List.replicate res_val true)⟩ 1 := by
      apply StepTo.single
      rw [TM2.step, hM 3]
      change some (TM2.stepAux (TM2.Stmt.peek (kMemR R) (fun _ o => o.getD false)
        (TM2.Stmt.branch id (TM2.Stmt.push (kC R) (fun _ => true) (TM2.Stmt.goto fun _ => emb 4))
          (TM2.Stmt.goto fun _ => emb 4))) false S2) = _
      have hmR_eq : S2 (kMemR R) = r' := by simp [S2, hmLR.symm]
      have hC_eq : S2 (kC R) = [] := by
        simp [S2, S1, S0, hCmL, hCmR, hAC.symm, ramState_kC]
      simp only [TM2.stepAux, hmR_eq, hhead, id_eq]
      cases hb : bval
      · have hb' : m.getD x false = false := hb
        simp only [res_val, hb, hb', Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
          List.replicate_zero]
        congr 2; funext k; by_cases hkC : k = kC R
        · subst hkC; simp [hC_eq]
        · simp [hkC]
      · have hb' : m.getD x false = true := hb
        simp only [res_val, hb, hb', ↓reduceIte, Bool.cond_true]
        congr 2
    let S3 := update S2 (kC R) (List.replicate res_val true)
    have hs3 := stmtPour_steps M (kMemL R) (kMemR R) hmLR (emb 4) (emb 5) (hM 4) l' bval S3
      (by simp [S3, S2, hCmL.symm])
    let S4 := update (update S3 (kMemL R) []) (kMemR R) (l'.reverse ++ S3 (kMemR R))
    have hs4 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 5) (emb 6) ret
      (hM 5) (hM 6) res_val false S4 (by simp [S4, S3, hCmR, hCmL])
    let m' := l'.reverse ++ r'
    have hm'_eq : l'.reverse ++ S3 (kMemR R) = m' := by simp [S3, S2, hCmR.symm, hmLR.symm, m']
    have hupd : update (update S4 (kC R) []) (kReg R d) (List.replicate res_val true) =
        ramState R i (rs.set (d % (R + 1)) res_val) m' := by
      rw [← ramState_update_reg R d res_val i rs m' hlen, ← ramState_update_kMemR R i rs m m']
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkC : k = kC R
        · subst hkC; simp [S0, hCmR, ramState_kC, hkd]
        · by_cases hkmR : k = kMemR R
          · subst hkmR; simp [S4, hm'_eq, hkd, hkC]
          · by_cases hkmL : k = kMemL R
            · subst hkmL; simp [S4, S0, hmLR, ramState_kMemL, hkd, hkC, hkmR]
            · by_cases hkA : k = kA R
              · subst hkA; simp [S4, S3, S2, S0, hAmR, ramState_kA, hkd, hkC, hkmR, hkmL]
              · simp [S4, S3, S2, S1, S0, hkd, hkC, hkmR, hkmL, hkA]
    rw [hupd] at hs4
    have hS4_rd : (S4 (kReg R d)).length = v_d := by
      simp [S4, S3, S2, S1, S0, kReg_ne_kMemR R d, kReg_ne_kMemL R d, kReg_ne_kC R d,
        kReg_ne_kA R d, ramState_kReg, x, y, v_d]
    have hm'_len : m'.length ≤ max m.length (B + 1) := by
      simp only [m', List.length_append, List.length_reverse, hl'_len, hr'_len]; omega
    have hres_le : res_val ≤ 1 := by dsimp only [res_val]; split_ifs <;> omega
    refine ⟨i, m', false, _, fun _ => rfl, hget, le_max_left _ _, hm'_len, ?_,
      (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
    rw [hS4_rd, hl'_len]; omega
  · -- o = 8: writeMem d a
    have hs0 := stepCopyUnary M (kReg R d) (kA R) (kD R) (kReg_ne_kA R d) (kReg_ne_kD R d) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) v_d v S0 (ramState_kReg R d i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate v_d true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate v_d true := by simp [S1, S0, ramState_kA]
    have hAmL := kA_ne_kMemL R
    have hAmR := kA_ne_kMemR R
    have hmLR := kMemL_ne_kMemR R
    obtain ⟨l', r', hl'_len, hr'_len, hget, _, hs1⟩ :=
      stmtZipFwd_steps M (kA R) (kMemL R) (kMemR R) hAmL hAmR hmLR (emb 2) (emb 3) (hM 2) v_d false S1 hS1_A
    have hS1_mL : S1 (kMemL R) = [] := by simp [S1, S0, hAmL.symm, ramState_kMemL]
    have hS1_mR : S1 (kMemR R) = m := by simp [S1, S0, hAmR.symm, ramState_kMemR]
    rw [hS1_mL, List.length_nil, zero_add] at hl'_len
    rw [hS1_mR] at hr'_len
    rw [hS1_mL, hS1_mR, List.reverse_nil, List.nil_append] at hget
    let S2 := update (update (update S1 (kA R) []) (kMemR R) r') (kMemL R) l'
    let wbit : Bool := decide (x ≠ 0)
    have hS2_ra : S2 (kReg R a) = List.replicate x true := by
      simp [S2, S1, S0, kReg_ne_kMemL R a, kReg_ne_kMemR R a, kReg_ne_kA R a, ramState_kReg, x, y, v_d]
    have hra_isSome : (S2 (kReg R a)).head?.isSome = wbit := by
      rw [hS2_ra]; cases hx : x <;> simp [wbit, hx]
    have hs2 : StepTo (TM2.step M) ⟨some (emb 3), false, S2⟩
        ⟨some (emb 4), wbit, update S2 (kMemR R) (wbit :: r'.tail)⟩ 1 := by
      apply StepTo.single
      rw [TM2.step, hM 3]
      change some (TM2.stepAux (TM2.Stmt.pop (kMemR R) (fun v _ => v)
        (TM2.Stmt.peek (kReg R a) (fun _ o => o.isSome)
          (TM2.Stmt.push (kMemR R) id (TM2.Stmt.goto fun _ => emb 4)))) false S2) = _
      have hmR_eq : S2 (kMemR R) = r' := by simp [S2, hmLR.symm]
      have hra_upd : update S2 (kMemR R) r'.tail (kReg R a) = S2 (kReg R a) :=
        update_of_ne (kReg_ne_kMemR R a) _ _
      simp only [TM2.stepAux, hmR_eq, hra_upd, hra_isSome, id_eq]
      congr 2; funext k; by_cases hkmR : k = kMemR R
      · subst hkmR; simp
      · simp [hkmR]
    let S3 := update S2 (kMemR R) (wbit :: r'.tail)
    have hs3 := stmtPour_steps M (kMemL R) (kMemR R) hmLR (emb 4) ret (hM 4) l' wbit S3
      (by simp [S3, S2, hmLR])
    let m' := l'.reverse ++ (wbit :: r'.tail)
    have hm'_eq : l'.reverse ++ S3 (kMemR R) = m' := by simp [S3, m']
    have hupd : update (update S3 (kMemL R) []) (kMemR R) (l'.reverse ++ S3 (kMemR R)) =
        ramState R i rs m' := by
      rw [← ramState_update_kMemR R i rs m m']
      funext k; by_cases hkmR : k = kMemR R
      · subst hkmR; simp [hm'_eq]
      · by_cases hkmL : k = kMemL R
        · subst hkmL; simp [S0, hmLR, ramState_kMemL, hkmR]
        · by_cases hkA : k = kA R
          · subst hkA; simp [S3, S2, S0, hAmR, ramState_kA, hkmR, hkmL]
          · simp [S3, S2, S1, S0, hkmR, hkmL, hkA]
    rw [hupd] at hs3
    have hm'_getD : ∀ j, m'.getD j false = (memWrite m v_d (x ≠ 0)).getD j false := by
      intro j
      rw [memWrite_getD]
      have hlrev : l'.reverse.length = v_d := by rw [List.length_reverse, hl'_len]
      by_cases hj : j = v_d
      · subst hj
        rw [if_pos rfl, List.getD_eq_getElem?_getD]
        simp only [m', List.getElem?_append_right (by omega : l'.reverse.length ≤ v_d), hlrev,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, wbit]
      · rw [if_neg hj, ← hget j]
        by_cases hlt : j < v_d
        · simp [m', List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : j < l'.reverse.length)]
        · have hgt : v_d < j := by omega
          have hsub : j - l'.reverse.length = (j - v_d - 1) + 1 := by omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          simp only [m', List.getElem?_append_right (by omega : l'.reverse.length ≤ j), hsub,
            List.getElem?_cons_succ]
          cases r' with
          | nil => simp
          | cons hd tl => simp
    have hm'_len : m'.length ≤ max m.length (B + 1) := by
      simp only [m', List.length_append, List.length_reverse, List.length_cons, List.length_tail,
        hl'_len, hr'_len]; omega
    refine ⟨i, m', false, _, fun _ => rfl, hm'_getD, le_max_left _ _, hm'_len, ?_,
      ((hs0.trans hs1).trans hs2).trans hs3⟩
    rw [hl'_len]; omega
  · -- o ≥ 9: readIn a
    have hs0 := stepCopyUnary M (kReg R a) (kA R) (kD R) (kReg_ne_kA R a) (kReg_ne_kD R a) hAD
      (emb 0) (emb 1) (emb 2) (hM 0) (hM 1) x v S0 (ramState_kReg R a i rs m) (ramState_kD R i rs m)
    let S1 := update S0 (kA R) (List.replicate x true ++ S0 (kA R))
    have hS1_A : S1 (kA R) = List.replicate x true := by simp [S1, S0, ramState_kA]
    have hAinL := kA_ne_kInL R
    have hAinR := kA_ne_kIn R
    have hinLR := kInL_ne_kIn R
    have hCinL := kC_ne_kInL R
    have hCinR := kC_ne_kIn R
    obtain ⟨l', r', hl'_len, hr'_len, hget, hhead, hs1⟩ :=
      stmtZipFwd_steps M (kA R) (kInL R) (kIn R) hAinL hAinR hinLR (emb 2) (emb 3) (hM 2) x false S1 hS1_A
    have hS1_inL : S1 (kInL R) = [] := by simp [S1, S0, hAinL.symm, ramState_kInL]
    have hS1_inR : S1 (kIn R) = i := by simp [S1, S0, hAinR.symm, ramState_kIn]
    rw [hS1_inL, List.length_nil, zero_add] at hl'_len
    rw [hS1_inR] at hr'_len
    rw [hS1_inL, hS1_inR, List.reverse_nil, List.nil_append] at hget
    rw [hS1_inL, hS1_inR, List.length_nil, zero_add, List.reverse_nil, List.nil_append] at hhead
    let S2 := update (update (update S1 (kA R) []) (kIn R) r') (kInL R) l'
    let bval := i.getD x false
    let res_val := if bval then 1 else 0
    have hs2 : StepTo (TM2.step M) ⟨some (emb 3), false, S2⟩
        ⟨some (emb 4), bval, update S2 (kC R) (List.replicate res_val true)⟩ 1 := by
      apply StepTo.single
      rw [TM2.step, hM 3]
      change some (TM2.stepAux (TM2.Stmt.peek (kIn R) (fun _ o => o.getD false)
        (TM2.Stmt.branch id (TM2.Stmt.push (kC R) (fun _ => true) (TM2.Stmt.goto fun _ => emb 4))
          (TM2.Stmt.goto fun _ => emb 4))) false S2) = _
      have hinR_eq : S2 (kIn R) = r' := by simp [S2, hinLR.symm]
      have hC_eq : S2 (kC R) = [] := by simp [S2, S1, S0, hCinL, hCinR, hAC.symm, ramState_kC]
      simp only [TM2.stepAux, hinR_eq, hhead, id_eq]
      cases hb : bval
      · have hb' : i.getD x false = false := hb
        simp only [res_val, hb, hb', Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
          List.replicate_zero]
        congr 2; funext k; by_cases hkC : k = kC R
        · subst hkC; simp [hC_eq]
        · simp [hkC]
      · have hb' : i.getD x false = true := hb
        simp only [res_val, hb, hb', ↓reduceIte, Bool.cond_true]
        congr 2
    let S3 := update S2 (kC R) (List.replicate res_val true)
    have hs3 := stmtPour_steps M (kInL R) (kIn R) hinLR (emb 4) (emb 5) (hM 4) l' bval S3
      (by simp [S3, S2, hCinL.symm])
    let S4 := update (update S3 (kInL R) []) (kIn R) (l'.reverse ++ S3 (kIn R))
    have hs4 := stepClearPourUnary M (kC R) (kReg R d) (kReg_ne_kC R d).symm (emb 5) (emb 6) ret
      (hM 5) (hM 6) res_val false S4 (by simp [S4, S3, hCinR, hCinL])
    let i' := l'.reverse ++ r'
    have hi'_eq : l'.reverse ++ S3 (kIn R) = i' := by simp [S3, S2, hCinR.symm, hinLR.symm, i']
    have hupd : update (update S4 (kC R) []) (kReg R d) (List.replicate res_val true) =
        ramState R i' (rs.set (d % (R + 1)) res_val) m := by
      rw [← ramState_update_reg R d res_val i' rs m hlen, ← ramState_update_kIn R i i' rs m]
      funext k; by_cases hkd : k = kReg R d
      · subst hkd; simp
      · by_cases hkC : k = kC R
        · subst hkC; simp [S0, hCinR, ramState_kC, hkd]
        · by_cases hkinR : k = kIn R
          · subst hkinR; simp [S4, hi'_eq, hkd, hkC]
          · by_cases hkinL : k = kInL R
            · subst hkinL; simp [S4, S0, hinLR, ramState_kInL, hkd, hkC, hkinR]
            · by_cases hkA : k = kA R
              · subst hkA; simp [S4, S3, S2, S0, hAinR, ramState_kA, hkd, hkC, hkinR, hkinL]
              · simp [S4, S3, S2, S1, S0, hkd, hkC, hkinR, hkinL, hkA]
    rw [hupd] at hs4
    have hS4_rd : (S4 (kReg R d)).length = v_d := by
      simp [S4, S3, S2, S1, S0, kReg_ne_kIn R d, kReg_ne_kInL R d, kReg_ne_kC R d,
        kReg_ne_kA R d, ramState_kReg, x, y, v_d]
    have hi'_len : i'.length ≤ max i.length (B + 1) := by
      simp only [i', List.length_append, List.length_reverse, hl'_len, hr'_len]; omega
    have hres_le : res_val ≤ 1 := by dsimp only [res_val]; split_ifs <;> omega
    refine ⟨i', m, false, _, hget, fun _ => rfl, hi'_len, le_max_left _ _, ?_,
      (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
    rw [hS4_rd, hl'_len]; omega

end CompileOpSpec

end Erdos78CZ16

end

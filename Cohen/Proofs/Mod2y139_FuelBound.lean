module

public import Mod2y138_Exponent140

@[expose] public section

/-! Explicit sixth-degree clock for the 138 program and a uniform `8L` space bound. -/
namespace Erdos78CZ16
open Filter Real ComplexityTheory Computability BitstringEncoding Polynomial

noncomputable def clock139 : Polynomial ℕ :=
  105 + 1332*X + 1770*X^2 + 11072*X^3 + 65033*X^4 + 115920*X^5 + 57456*X^6

theorem clock139_eq :
    clock139 = time125 (cost128 (6 + pipelineTime117 (time136 (64*X + 250)))) := by
  simp only [clock139, time125, time136, cost128, space108, bootTime124, pipelineTime117,
    time115, time111, time108, time104, clock100, rowPoly99]
  ring

theorem clock139_bound (L : ℕ) : clock139.eval L ≤ 252688 * (L+1)^6 := by
  have h : clock139.eval L = 105 * L^0 + 1332 * L^1 + 1770 * L^2 + 11072 * L^3
      + 65033 * L^4 + 115920 * L^5 + 57456 * L^6 := by
    simp only [clock139, eval_add, eval_mul, eval_ofNat, eval_X, eval_pow]
    ring
  have hpow : ∀ i ≤ 6, L^i ≤ (L+1)^6 := by
    intro i hi
    exact (Nat.pow_le_pow_left (Nat.le_succ L) i).trans (Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le L)) hi)
  rw [h]
  linarith [hpow 0 (by decide), hpow 1 (by decide), hpow 2 (by decide), hpow 3 (by decide),
    hpow 4 (by decide), hpow 5 (by decide), hpow 6 (by decide)]

theorem fuel139 {R : ℕ} {init : RAMProg} (hr : 242 ≤ R)
    (params : params136 R init (64*X + 250)) :
    ∀ a : List Bool × ℕ × ℕ,
      let L := (bitEncode a).length
      ∃ k rs' m', evalRAMB R (8*L)
        (front128 (program129 (.seq init finish136))) (clock139.eval L) (bitEncode a)
        (List.replicate (R+1) 0) [] = some (k, rs', m') ∧
        (∀ j, rs'.getD j 0 ≤ 8*L) := by
  have core : core128 R (program129 (.seq init finish136))
      (6 + pipelineTime117 (time136 (64*X + 250))) :=
    core129 (R := R) (prep := .seq init finish136) (P := time136 (64*X + 250)) hr
      (prepare136 hr params)
  intro a
  rcases a with ⟨xs, u, v⟩
  dsimp only
  obtain ⟨f, t, m, e, b, _⟩ :=
    front128_spec (R := R) (p := program129 (.seq init finish136))
      (P := 6 + pipelineTime117 (time136 (64*X + 250))) (by omega : 22 ≤ R) core xs u v
  refine ⟨f, t, m, ?_, ?_⟩
  · simp only [run49, space108, eval_mul, eval_ofNat, eval_X] at e
    rw [clock139_eq]
    exact e
  · simpa [space108, eval_mul, eval_ofNat, eval_X] using b

#print axioms clock139_eq
#print axioms clock139_bound
#print axioms fuel139
end Erdos78CZ16

end

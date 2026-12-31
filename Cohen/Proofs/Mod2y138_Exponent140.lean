module

public import Mod2y136_FinishPrep

@[expose] public section

/-! Explicit `C = 140` statement with a concrete adjacency program. -/
namespace Erdos78CZ16
open Filter Real ComplexityTheory Computability BitstringEncoding

noncomputable def adj140 (R : ℕ) (init : RAMProg) (P : Polynomial ℕ) :
    List Bool × ℕ × ℕ → Bool :=
  out49 R (front128 (program129 (.seq init finish136)))
    (time125 (cost128 (6 + pipelineTime117 (time136 P)))) space108

theorem exponent140 {R : ℕ} {init : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (params : params136 R init P) :
    IsPolyTime (adj140 R init P) ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          adj140 R init P (List.replicate N true, x.val, y.val) = true
        let m := ⌈(2 : ℝ) ^ (Real.log (Real.log (N : ℝ))) ^ (140 : ℝ)⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m := by
  have core : core128 R (program129 (.seq init finish136))
      (6 + pipelineTime117 (time136 P)) :=
    core129 (R := R) (prep := .seq init finish136) (P := time136 P) hr (prepare136 hr params)
  have spec : ∀ a : List Bool × ℕ × ℕ,
      let inp := bitEncode a
      let L := inp.length
      ∃ k rs' m',
        evalRAMB R (space108.eval L)
          (front128 (program129 (.seq init finish136)))
          ((time125 (cost128 (6 + pipelineTime117 (time136 P)))).eval L) inp
          (List.replicate (R + 1) 0) [] = some (k, rs', m') ∧
        (∀ r, rs'.getD r 0 ≤ space108.eval L) ∧
        decide (rs'.getD 0 0 ≠ 0) = adj140 R init P a := by
    rintro ⟨xs, u, v⟩
    obtain ⟨f, t, m, e, b, _⟩ :=
      front128_spec (R := R) (p := program129 (.seq init finish136))
        (P := 6 + pipelineTime117 (time136 P)) (by omega : 22 ≤ R) core xs u v
    refine ⟨f, t, m, e, b, ?_⟩
    simp only [adj140, out49, e]
  refine ⟨?_, ?_⟩
  · exact ramProg_to_isPolyTime (adj140 R init P) R _ _ space108 spec
  · have correct : ∀ᶠ N : ℕ in atTop, ∀ x y : Fin N, x ≠ y →
        adj140 R init P (List.replicate N true, x.val, y.val) =
          if x < y then explicitAdjCore N x.val y.val else false := by
      filter_upwards [eventually_scaleM_ge_68] with N hm x y _
      obtain ⟨_, _, _, e, _, ans⟩ :=
        front128_spec (R := R) (p := program129 (.seq init finish136))
          (P := 6 + pipelineTime117 (time136 P)) (by omega : 22 ≤ R) core
          (List.replicate N true) x.val y.val
      rw [adj140, out49, e]
      have hy := y.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) N)
      simp only [List.length_replicate, Nat.mod_eq_of_lt hy, if_pos hm, y.isLt, and_true] at ans
      exact ans
    filter_upwards [explicitAdj_instances, correct] with N hi he
    obtain ⟨I⟩ := hi
    classical
    have symm (x y : Fin N) : explicitAdjCore N x.val y.val = explicitAdjCore N y.val x.val := by
      have cap := Nat.le_pow_clog (by decide : 1 < 2) N
      simp only [explicitAdjCore, Nat.mod_eq_of_lt (x.isLt.trans_le cap), Nat.mod_eq_of_lt (y.isLt.trans_le cap)]
      split <;> split
      · simp only [min_comm y.val x.val, max_comm y.val x.val]
      · omega
      · omega
      · rfl
    have eq : (SimpleGraph.fromRel fun x y : Fin N =>
        adj140 R init P (List.replicate N true, x.val, y.val) = true) =
        (SimpleGraph.fromRel fun x y : Fin N =>
        explicitAdj (List.replicate N true, x.val, y.val) = true) := by
      ext x y
      by_cases h : x = y
      · subst y; simp
      rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, he x y h, he y x (Ne.symm h)]
      simp only [explicitAdj, List.length_replicate, symm y x]
      rcases lt_or_gt_of_ne h with l | l
      · simp [l, not_lt_of_ge l.le]
      · simp [l, not_lt_of_ge l.le]
    dsimp only
    rw [eq]
    exact rectangle_to_graph I.left I.right I.color I.size I.disperses _ I.computes

#print axioms exponent140
end Erdos78CZ16

end

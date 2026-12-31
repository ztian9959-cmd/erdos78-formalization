module

public import AG_ExplicitColor
public import AG_RAMToTM2

@[expose] public section

/-! Use the actual bounded machine output, with a separate graph-domain specification. -/
namespace Erdos78CZ16
open Filter Real ComplexityTheory Computability
variable (R : ℕ) (prog : RAMProg) (pF pB : Polynomial ℕ)

def run49 (a : List Bool × ℕ × ℕ) :=
  let inp := BitstringEncoding.bitEncode a
  evalRAMB R (pB.eval inp.length) prog (pF.eval inp.length) inp (List.replicate (R+1) 0) []

def out49 (a : List Bool × ℕ × ℕ) : Bool :=
  match run49 R prog pF pB a with
  | none => false
  | some (_,rs,_) => decide (rs.getD 0 0 ≠ 0)

theorem cohen49
    (total : ∀ a, ∃ k rs m, run49 R prog pF pB a = some (k,rs,m) ∧
      ∀ r, rs.getD r 0 ≤ pB.eval (BitstringEncoding.bitEncode a).length)
    (correct : ∀ᶠ N in atTop, ∀ x y : Fin N, x ≠ y →
      out49 R prog pF pB (List.replicate N true,x.val,y.val) =
        if x < y then explicitAdjCore N x.val y.val else false) :
    ∃ C > (0:ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          adj (List.replicate N true,x.val,y.val) = true
        let m := ⌈(2:ℝ)^(log (log N))^C⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m := by

  let adj := out49 R prog pF pB
  refine ⟨140,by norm_num,adj,ramProg_to_isPolyTime adj R prog pF pB ?_,?_⟩
  · intro a
    obtain ⟨k,rs,m,h,b⟩ := total a
    exact ⟨k,rs,m,h,b,by simp [adj,out49,h]⟩
  filter_upwards [explicitAdj_instances,correct] with N hi he
  obtain ⟨I⟩ := hi
  classical
  have symm (x y : Fin N) : explicitAdjCore N x.val y.val = explicitAdjCore N y.val x.val := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) N
    simp only [explicitAdjCore, Nat.mod_eq_of_lt (x.isLt.trans_le cap), Nat.mod_eq_of_lt (y.isLt.trans_le cap)]
    split <;> split
    · simp only [min_comm y.val x.val,max_comm y.val x.val]
    · omega
    · omega
    · rfl
  have eq : (SimpleGraph.fromRel fun x y : Fin N =>
      adj (List.replicate N true,x.val,y.val) = true) =
      (SimpleGraph.fromRel fun x y : Fin N =>
      explicitAdj (List.replicate N true,x.val,y.val) = true) := by
    ext x y
    by_cases h : x = y
    · subst y; simp
    unfold adj
    rw [SimpleGraph.fromRel_adj,SimpleGraph.fromRel_adj,he x y h,he y x (Ne.symm h)]
    simp only [explicitAdj,
      List.length_replicate,symm y x]
    rcases lt_or_gt_of_ne h with l|l
    · simp [l,not_lt_of_ge l.le]
    · simp [l,not_lt_of_ge l.le]
  dsimp only
  rw [eq]
  exact rectangle_to_graph I.left I.right I.color I.size I.disperses _ I.computes

#print axioms explicitAdj_instances
#print axioms cohen49
end Erdos78CZ16

end

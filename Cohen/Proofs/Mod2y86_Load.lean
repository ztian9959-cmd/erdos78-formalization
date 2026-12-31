module

public import Mod2y85_View

@[expose] public section

/-! Reload Trevisan parameters from persistent registers, preserving CGL control. -/
namespace Erdos78CZ16

def load86 (base : ℕ) : List ℕ → RAMProg
  | [] => .skip
  | d::ds => .seq (progAdd d (base+d) 28) (load86 base ds)

def args86 : List ℕ := [18,19,20,22,23,24,25,26,27,40,41,42,43,44]

theorem load86_spec (R B base : ℕ) (i m : List Bool) (s : List ℕ)
    (hb : 63 ≤ base) (hR : base+44 ≤ R)
    (hl : s.length = R+1) (hr : RegsBound R B s) (hz : s.getD 28 0 = 0)
    (ds : List ℕ) (hd : ∀ d ∈ ds, d ≤ 44 ∧ d ≠ 28) :
    ∃ t, evalRAMB R B (load86 base ds) ds.length i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ d ∈ ds, t.getD d 0 = s.getD (base+d) 0) ∧
      (∀ d ∉ ds, t.getD d 0 = s.getD d 0) := by
  induction ds generalizing s with
  | nil => exact ⟨s,rfl,hl,hr,by simp,fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨h,ne⟩ := hd d (by simp)
    have e := evalRAMB_add (d:=d) (a:=base+d) (b:=28) (i:=i) (m:=m) (f:=0)
      (by omega) (by omega) (by omega) hr
    rw [hz,Nat.add_zero] at e
    have b := regsBound_set hr d (s.getD (base+d) 0) (hr ⟨base+d,by omega⟩)
    obtain ⟨t,run,l,bt,read,keep⟩ := ih _ (by simp [hl]) b
      (by rw [getD_set_ne_of_ne _ _ _ _ ne,hz]) (fun j hj => hd j (by simp [hj]))
    have ev := seq50 e run
    rw [Nat.add_comm 1] at ev
    refine ⟨t,ev,l,bt,?_,?_⟩
    · intro j hj
      by_cases hmem : j ∈ ds
      · rw [read j hmem,getD_set_ne_of_ne _ _ _ _ (by omega)]
      · rw [keep j hmem]
        have : j = d := (List.mem_cons.mp hj).resolve_right hmem
        subst j
        exact getD_set_eq_of_lt _ _ _ (by omega)
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [keep j hj.2,getD_set_ne_of_ne _ _ _ _ (Ne.symm hj.1)]

def call86 (base : ℕ) : RAMProg := .seq (load86 base args86) progTrevisanBitExt

#print axioms load86_spec
end Erdos78CZ16


end

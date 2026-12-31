module

public import Mod2y82_RowAdvice
public import Mod2y50_Fuel

@[expose] public section

/-! Prepare the advice table and initialize the ascending CGL traversal. -/
namespace Erdos78CZ16

def start83 : RAMProg := .seq progPointAdvice (.seq (progAdd 60 39 28) (progAdd 61 44 28))

theorem start83_spec
    (R B i_idx f : ℕ)
    (hR : 62 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (x_base y_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_ax : adv_base + outerN (i_idx + 8) / 256 ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ adv_base)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (hdisj_wx : scr + 8 * 3 ^ (i_idx + 1) ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ scr)
    (hdisj_wy : scr + 8 * 3 ^ (i_idx + 1) ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ B ∧
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = x_base ∧ rs.getD 19 0 = y_base ∧
      rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_x : MemBits m x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hf : pointAdviceFuel (3 ^ i_idx) (3 ^ (i_idx + 1))
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)))
      ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ f) :
    let k := i_idx + 8
    let n := outerN k
    ∃ g t u, evalRAMB R B start83 (f+2) inp rs m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 3 0 = 1 ∧
      t.getD 60 0 = adv_base ∧ t.getD 61 0 = n/256 ∧
      (∀ j, j < 20 ∨ j = 21 ∨ j = 28 ∨ (38 ≤ j ∧ j ≠ 60 ∧ j ≠ 61) →
        t.getD j 0 = rs.getD j 0) ∧
      (∀ j : Fin (n/256), u.getD (adv_base+j.val) false = advice82 i_idx x y j) ∧
      (∀ addr, (addr < adv_base ∨ adv_base+n/256 ≤ addr) →
        (addr < scr ∨ scr+8*3^(i_idx+1) ≤ addr) → u.getD addr false = m.getD addr false) := by
  intro k n
  obtain ⟨g,v,u,e,_,l,b,keep,bits,out⟩ :=
    progPointAdvice_spec R B i_idx f (by omega) x y x_base y_base adv_base scr
      hdisj_aw hdisj_ax hdisj_ay hdisj_wx hdisj_wy inp rs m hlen hB hB_all hr_in hm_x hm_y hf
  rcases hr_in with ⟨one,_,zero,_,_,_,ptr,_,_,_,_,cnt⟩
  have e1 := evalRAMB_add (d:=60) (a:=39) (b:=28) (i:=inp) (m:=u) (f:=0)
    (by omega) (by omega) (by omega) b
  rw [keep 39 (by omega),keep 28 (by omega),ptr,zero,Nat.add_zero] at e1
  have bp : adv_base ≤ B := by omega
  have bn : n/256 ≤ B := by unfold n k; omega
  have b1 := regsBound_set b 60 adv_base bp
  have e2 := evalRAMB_add (d:=61) (a:=44) (b:=28) (i:=inp) (m:=u) (f:=0)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),
    keep 44 (by omega),keep 28 (by omega),cnt,zero,Nat.add_zero] at e2
  refine ⟨_,_,u,seq50 e (seq50 e1 e2),by simp [l],regsBound_set b1 _ _ bn,?_,?_,?_,?_,bits,out⟩
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),keep 3 (by omega),one]
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by omega)]
  · exact getD_set_eq_of_lt _ _ _ (by simp [l]; omega)
  · intro j hj
    rw [getD_set_ne_of_ne _ _ _ _ (by omega),getD_set_ne_of_ne _ _ _ _ (by omega),keep j (by omega)]

#print axioms start83_spec
end Erdos78CZ16


end

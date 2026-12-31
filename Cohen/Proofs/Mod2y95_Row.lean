module

public import Mod2y94_Core

@[expose] public section

/-! Compute one explicit row bit from the two input blocks, including advice generation. -/
namespace Erdos78CZ16

def row95 : RAMProg := .seq start83 core94

theorem row95_spec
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
      ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ f)
    (hk : 46 ≤ i_idx+8) {Z J K A : ℕ}
    (lay : Layout89 R B (i_idx+8) x_base y_base Z J K A rs)
    (wc : Fits88 R B rs 192 (7*(i_idx+8)) (wx89 (i_idx+8)) (ws89 (i_idx+8)) y_base x_base J A)
    (ha : adv_base + outerN (i_idx+8)/256 ≤ Z) :
    ∃ g t u, evalRAMB R B row95 ((f+2)+cost94 (i_idx+8) (outerN (i_idx+8)/256))
      inp rs m = some (g,t,u) ∧ t.length = R+1 ∧ RegsBound R B t ∧
      u.getD J false = explicitRow i_idx hk x y := by
  obtain ⟨_,s,v,e,l,b,o,ptr,cnt,keep,bits,out⟩ :=
    start83_spec R B i_idx f hR x y x_base y_base adv_base scr hdisj_aw hdisj_ax hdisj_ay
      hdisj_wx hdisj_wy inp rs m hlen hB hB_all hr_in hm_x hm_y hf
  have high : ∀ j, 62 < j → s.getD j 0 = rs.getD j 0 := fun j hj => keep j (by omega)
  have st : Stable88 R B s s :=
    ⟨l,b,o,(keep 21 (by decide)).trans hr_in.2.1,(keep 28 (by decide)).trans hr_in.2.2.1,fun _ _ => rfl⟩
  have mx : MemBits v x_base (wx89 (i_idx+8)) x.val := by
    intro j hj
    unfold wx89 at hj
    rw [out _ (by omega) (by omega),hm_x j hj]
  have my : MemBits v y_base (wy89 (i_idx+8)) y.val := by
    intro j hj
    unfold wy89 at hj
    rw [out _ (by omega) (by omega),hm_y j hj]
  obtain ⟨_,t,u,e2,len,bd,w,_⟩ :=
    core94_spec (i_idx+8) hk (advice82 i_idx x y) s inp v x y (lay.rebase91 high)
      st (wc.rebase91 high) mx my ha hB_all.2.2.1 ptr cnt bits
  refine ⟨_,t,u,seq50 e e2,len,bd,?_⟩
  have pos : 0 < ws89 (i_idx+8) := by
    unfold ws89 seedWidth designSize outerN
    positivity
  exact (w 0 pos).trans (row82 i_idx hk x y).symm

#print axioms row95_spec
end Erdos78CZ16

end

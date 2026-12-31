module

public import Mod2y97_Config
public import Mod2y98_Capacity
public import Mod2y99_Fuel

@[expose] public section

/-! Packed input, shared scratch at Z, and a single polynomial clock for setup and row. -/
namespace Erdos78CZ16
open Polynomial

def run100 : RAMProg := .seq (scatter97 table97) row95
noncomputable def clock100 : Polynomial ℕ := 70 + rowPoly99

theorem run100_spec (R B i_idx : ℕ) (hR : 236 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (X Y D Z J K A : ℕ) (hk : 46 ≤ i_idx+8)
    (xy : X+wx89 (i_idx+8) ≤ Y) (yd : Y+wy89 (i_idx+8) ≤ D)
    (dz : D+outerN (i_idx+8)/256 ≤ Z)
    (hj : Z+wq89 (i_idx+8) = J) (ht : J+ws89 (i_idx+8) = K) (ha : K+ws89 (i_idx+8) = A)
    (cap : A + 84*(2*wideField (i_idx+8))^3 ≤ B)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R+1) (hB : RegsBound R B rs)
    (p : params97 rs (i_idx+8) X Y Z J K A)
    (hx : wx89 (i_idx+8) ≤ inp.length) (hy : wy89 (i_idx+8) ≤ inp.length)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = X ∧ rs.getD 19 0 = Y ∧
      rs.getD 38 0 = Z ∧ rs.getD 39 0 = D ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_x : MemBits m X (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m Y ((outerN (i_idx + 8)) ^ 40) y.val)
    : ∃ g t u, evalRAMB R B run100 (clock100.eval inp.length) inp rs m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ u.getD J false = explicitRow i_idx hk x y := by
  obtain ⟨s,e,l,b,keep,w,q,v,g,i⟩ := config97 rs inp m hR hlen hB hr_in.2.2.1 p
  obtain ⟨room,size⟩ := capacity98 _ _ _ cap
  obtain ⟨lay,wc⟩ := layout96 hk s hR (by omega) (by omega) hj ht ha room size w q v g i
  have hs : 8*3^(i_idx+1) ≤ wq89 (i_idx+8) := by
    apply le_trans _ (Nat.le_self_pow (by decide : 32 ≠ 0) (outerN (i_idx+8)))
    unfold outerN
    rw [pow_add,pow_add]
    omega
  have bz : 66 ≤ B := (le_max_left _ _).trans size
  have budget := rowFuel99 i_idx inp.length hk hx hy
  obtain ⟨_,t,u,ev,len,bd,out⟩ := row95_spec R B i_idx _ (by omega) x y X Y D Z
    (.inl dz) (.inr (by unfold wx89 wy89 at *; omega)) (.inr yd)
    (.inr (by unfold wx89 wy89 at *; omega)) (.inr (by unfold wy89 at *; omega))
    inp s m l b (by unfold wx89 wy89 at *; omega)
    (by
      rw [keep 3 (by decide),keep 21 (by decide),keep 28 (by decide),
        keep 18 (by decide),keep 19 (by decide),keep 38 (by decide),keep 39 (by decide),
        keep 40 (by decide),keep 41 (by decide),keep 42 (by decide),keep 43 (by decide),
        keep 44 (by decide)]
      exact hr_in) hm_x hm_y le_rfl hk lay wc dz
  refine ⟨_,t,u,seqBudget50 e ev ?_,len,bd,out⟩
  rw [clock100,eval_add,eval_ofNat]
  exact Nat.add_le_add_left budget 70

#print axioms run100_spec
end Erdos78CZ16

end

module

public import Mod2y95_Row

@[expose] public section

/-! Discharge all five buffer separation obligations with one packed workspace. -/
namespace Erdos78CZ16

theorem layout96 {k R B X Y Z J K A : ℕ} (hk : 46 ≤ k) (r : List ℕ)
    (hr : 236 ≤ R) (hx : X+wx89 k ≤ Z) (hy : Y+wy89 k ≤ Z)
    (hj : Z+wq89 k = J) (ht : J+ws89 k = K) (ha : K+ws89 k = A)
    (cap : A + max (scratch87 k) (scratch87 (7*k)) ≤ B)
    (size : max 66 (max (designSize (outerN k)) (designSize (wideField k))) ≤ B)
    (w : config87 r 64 (7*k) (wx89 k) (ws89 k)
      (Z+(wq89 k-seedWidth (wideField k))) X J A)
    (q : config87 r 96 k (wq89 k) (ws89 k) J Z K A)
    (v : config87 r 128 k (wx89 k) (ws89 k) K X J A)
    (g : config87 r 160 k (wy89 k) (wq89 k) J Y Z A)
    (i : config87 r 192 (7*k) (wx89 k) (ws89 k) Y X J A) :
    Layout89 R B k X Y Z J K A r ∧
    Fits88 R B r 192 (7*k) (wx89 k) (ws89 k) Y X J A := by
  have hs : seedWidth (wideField k) ≤ wq89 k := (inner_spaces k hk).1
  have hq : wq89 k ≤ wy89 k :=
    Nat.pow_le_pow_right (by unfold outerN; positivity) (by decide : 32 ≤ 40)
  refine ⟨⟨hx,hy,hj.le,ht.le,ha.le,?_,?_,?_,?_⟩,?_⟩
  all_goals
    unfold Fits88
    try rw [show 2*3^(7*k) = wideField k from rfl]
    try rw [show 2*3^k = outerN k from rfl]
    unfold ws89 at *
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by assumption⟩
    all_goals omega

#print axioms layout96
end Erdos78CZ16

end

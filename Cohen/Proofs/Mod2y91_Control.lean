module

public import Mod2y90_Full

@[expose] public section

/-! The loop may change control registers without invalidating the four call configurations. -/
namespace Erdos78CZ16

theorem Fits88.rebase91 {R B b k w o S X Z A : ℕ} {s t : List ℕ}
    (h : Fits88 R B s b k w o S X Z A)
    (eq : ∀ j, 62 < j → t.getD j 0 = s.getD j 0) :
    Fits88 R B t b k w o S X Z A := by
  obtain ⟨hb,a,c,d,e,f,g,i,j,cfg⟩ := h
  refine ⟨hb,a,c,d,e,f,g,i,j,?_⟩
  have same (n : ℕ) : t.getD (b+n) 0 = s.getD (b+n) 0 := eq _ (by omega)
  simp only [config87, same]
  exact cfg

theorem Layout89.rebase91 {R B k X Y Z J K A : ℕ} {s t : List ℕ}
    (h : Layout89 R B k X Y Z J K A s)
    (eq : ∀ j, 62 < j → t.getD j 0 = s.getD j 0) :
    Layout89 R B k X Y Z J K A t :=
  ⟨h.x,h.y,h.z,h.j,h.a,h.wCall.rebase91 eq,h.qCall.rebase91 eq,
    h.vCall.rebase91 eq,h.gCall.rebase91 eq⟩

#print axioms Layout89.rebase91
end Erdos78CZ16

end

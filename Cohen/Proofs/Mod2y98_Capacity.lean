module

public import Mod2y96_Layout

@[expose] public section

/-! Bound both scratch areas and design sizes by one cubic in the wider field. -/
namespace Erdos78CZ16

theorem scratch98 (k : ℕ) :
    scratch87 k ≤ 84 * designSize (outerN k) := by
  have h := design_lower (outerN k)
  have hd : 2*3^designIndex (outerN k) < designSize (outerN k) :=
    Nat.lt_two_pow_self
  simp only [scratch87]
  unfold outerN at *
  omega

theorem capacity98 (k A B : ℕ) (h : A + 84*(2*wideField k)^3 ≤ B) :
    A + max (scratch87 k) (scratch87 (7*k)) ≤ B ∧
    max 66 (max (designSize (outerN k)) (designSize (wideField k))) ≤ B := by
  have hn : 1 ≤ outerN k := by change 0 < outerN k; unfold outerN; positivity
  have hw : outerN k ≤ wideField k := wide_ge k
  have dn : designSize (outerN k) ≤ (2*wideField k)^3 :=
    (design_upper _ hn).trans (Nat.pow_le_pow_left (by omega) _)
  have dw := design_upper _ (hn.trans hw)
  have sn := scratch98 k
  have sw : scratch87 (7*k) ≤ 84 * designSize (wideField k) := scratch98 (7*k)
  have dl := design_lower (outerN k)
  omega

#print axioms capacity98
end Erdos78CZ16

end

module

public import Mod2y104_Packed

@[expose] public section

/-! Concrete scale parameters for the actual encoded query. -/
namespace Erdos78CZ16
open BitstringEncoding

/-- With `a := scaleK N - 8` and `68 ≤ scaleM N`, the packed-row hypotheses hold:
`46 ≤ a + 8`, `a + 8 = scaleK N`, and both block widths are bounded by the
length of the actual query `bitEncode (List.replicate N true, x, y)`. -/
theorem scale106 (N : ℕ) (hm : 68 ≤ scaleM N) :
    let a := scaleK N - 8
    46 ≤ a + 8 ∧ a + 8 = scaleK N ∧
      ∀ x y : ℕ,
        wx89 (a + 8) ≤ (bitEncode (List.replicate N true, x, y)).length ∧
        wy89 (a + 8) ≤ (bitEncode (List.replicate N true, x, y)).length := by
  have hk210 := scaleK_ge_210 hm
  have hka : scaleK N - 8 + 8 = scaleK N := Nat.sub_add_cancel (by omega)
  have hsp := scale_params_lt_N hm
  dsimp only at hsp ⊢
  obtain ⟨_, hwf, hn40, _⟩ := hsp
  rw [hka]
  refine ⟨by omega, rfl, ?_⟩
  intro x y
  have hle : N ≤ (bitEncode (List.replicate N true, x, y)).length := by
    change N ≤ (delimit (bitEncode (List.replicate N true)) ++ bitEncode (x, y)).length
    rw [List.length_append, length_delimit, bitEncode_listBool_length, List.length_replicate]
    omega
  constructor
  · unfold wx89
    exact le_of_lt (lt_of_lt_of_le hwf hle)
  · unfold wy89
    exact le_of_lt (lt_of_lt_of_le hn40 hle)

#print axioms scale106
end Erdos78CZ16

end

module

public import Mod2w2_TrevisanNW
public import Mod2y2_BinFieldDesign

@[expose] public section


namespace Erdos78CZ16

/-- The binary-field design supplies the NW overlap hypothesis for every source. -/
theorem trevisanBinField_strong (k d m kd t : ℕ)
    (hb : 2 * (2 * 3 ^ k) ≤ 2 ^ (2 * 3 ^ kd))
    (hm : m ≤ (2 ^ (2 * 3 ^ kd)) ^ (t + 1))
    (K γ : ℝ) (hg : 0 < γ)
    (hd : (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k) ≤ γ ^ 4 / 32) :
    IsStrongSeededExt
      (trevisanExt k d m _ (trevisanDesignBinField kd t m _ hb hm)) K
      ((m : ℝ) * (γ + (2 : ℝ) ^ (-K) * (2 : ℝ) ^ (m * 2 ^ t) * (32 / γ ^ 4))) := by
  intro μ hμ
  exact trevisanExt_strongExt k d m _ t (trevisanDesignBinField kd t m _ hb hm)
    (fun i j h => trevisanDesignBinField_inter_le kd t m _ hb hm j i
      (ne_of_lt (show j < i from h))) μ K γ hμ hg hd

end Erdos78CZ16

end

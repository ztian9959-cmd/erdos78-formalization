module

public import Mod2y83_Start
public import AG_RAMTrevisan3

@[expose] public section

/-! One RAM calling convention for all four explicit row extractors. -/
namespace Erdos78CZ16

def Runs84 (i_f w_bits m_out : ℕ) (s : Fin (2 ^ seedWidth (2 * 3 ^ i_f)))
    (x : Fin (2^w_bits)) (result : Fin (2^m_out)) : Prop :=
  ∀ (R B f : ℕ) (_hR : 46 ≤ R),
    ∀ (s_base x_base out_base rsh_base coeff_base scr let_scrLen : ℕ)
    (_hscr_len : max (8 * 3 ^ designIndex (2 * 3 ^ i_f)) (6 * 3 ^ i_f) ≤ let_scrLen)
    -- Disjointness: the 4 written regions {out_base, rsh_base, coeff_base, scr} are pairwise disjoint
    -- and disjoint from the 2 read regions {s_base, x_base}
    (_hdisj_or : out_base + m_out ≤ rsh_base ∨ rsh_base + 4 * 3 ^ i_f ≤ out_base)
    (_hdisj_oc : out_base + m_out ≤ coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ out_base)
    (_hdisj_ow : out_base + m_out ≤ scr ∨ scr + let_scrLen ≤ out_base)
    (_hdisj_rc : rsh_base + 4 * 3 ^ i_f ≤ coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ rsh_base)
    (_hdisj_rw : rsh_base + 4 * 3 ^ i_f ≤ scr ∨ scr + let_scrLen ≤ rsh_base)
    (_hdisj_cw : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ scr ∨ scr + let_scrLen ≤ coeff_base)
    (_hdisj_os : out_base + m_out ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ out_base)
    (_hdisj_rs : rsh_base + 4 * 3 ^ i_f ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ rsh_base)
    (_hdisj_cs : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ coeff_base)
    (_hdisj_ws : scr + let_scrLen ≤ s_base ∨ s_base + seedWidth (2 * 3 ^ i_f) ≤ scr)
    (_hdisj_ox : out_base + m_out ≤ x_base ∨ x_base + w_bits ≤ out_base)
    (_hdisj_rx : rsh_base + 4 * 3 ^ i_f ≤ x_base ∨ x_base + w_bits ≤ rsh_base)
    (_hdisj_cx : coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ x_base ∨ x_base + w_bits ≤ coeff_base)
    (_hdisj_wx : scr + let_scrLen ≤ x_base ∨ x_base + w_bits ≤ scr)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (_hlen : rs.length = R + 1) (_hB : RegsBound R B rs)
    (_hB_all : s_base + seedWidth (2 * 3 ^ i_f) ≤ B ∧
      x_base + w_bits ≤ B ∧
      out_base + m_out ≤ B ∧
      rsh_base + 4 * 3 ^ i_f ≤ B ∧
      coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ B ∧
      scr + let_scrLen ≤ B ∧
      max 66 (designSize (2 * 3 ^ i_f)) ≤ B)
    (_hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = s_base ∧ rs.getD 19 0 = rsh_base ∧ rs.getD 20 0 = coeff_base ∧
      rs.getD 22 0 = scr ∧ rs.getD 23 0 = scr + 2 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 24 0 = scr + 4 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 25 0 = scr + 6 * 3 ^ designIndex (2 * 3 ^ i_f) ∧
      rs.getD 26 0 = 3 ^ designIndex (2 * 3 ^ i_f) ∧ rs.getD 27 0 = designSize (2 * 3 ^ i_f) ∧
      rs.getD 40 0 = x_base ∧ rs.getD 41 0 = out_base ∧
      rs.getD 42 0 = 3 ^ i_f ∧ rs.getD 43 0 = w_bits / (2 * 3 ^ i_f) ∧
      rs.getD 44 0 = m_out)
    (_hm_s : MemBits m s_base (seedWidth (2 * 3 ^ i_f)) s.val)
    (_hm_x : MemBits m x_base w_bits x.val)
    (_hf : m_out * trevStepFuel (3 ^ i_f) (3 ^ designIndex (2 * 3 ^ i_f)) (w_bits / (2 * 3 ^ i_f)) + 1 ≤ f),
    ∃ rem rs' m',
      evalRAMB R B progTrevisanBitExt f i rs m = some (rem, rs', m') ∧
      f - (m_out * trevStepFuel (3 ^ i_f) (3 ^ designIndex (2 * 3 ^ i_f)) (w_bits / (2 * 3 ^ i_f)) + 1) ≤ rem ∧
      rs'.length = R + 1 ∧
      RegsBound R B rs' ∧
      (∀ j, j < 29 ∨ (40 ≤ j ∧ j ≤ 43) ∨ 47 ≤ j → rs'.getD j 0 = rs.getD j 0) ∧
      MemBits m' out_base m_out result.val ∧
      (∀ addr, (addr < out_base ∨ out_base + m_out ≤ addr) →
               (addr < rsh_base ∨ rsh_base + 4 * 3 ^ i_f ≤ addr) →
               (addr < coeff_base ∨ coeff_base + 66 * 3 ^ designIndex (2 * 3 ^ i_f) ≤ addr) →
               (addr < scr ∨ scr + let_scrLen ≤ addr) →
               m'.getD addr false = m.getD addr false)

theorem extract84 (k w o : ℕ) (hw : 0 < w) (hd : 2*3^k ∣ w)
    (hm : o ≤ (2^(2*3^designIndex (2*3^k)))^(32+1))
    (s : Fin (2^seedWidth (2*3^k))) (x : Fin (2^w)) :
    Runs84 k w o s x (explicitTrevisanBitExt k w o hw hd hm s x) :=
  fun R B f hR => progTrevisanBitExt_spec R B k w o f hR hw hd hm s x

variable (k : ℕ) (hk : 46 ≤ k)

theorem W84 (s : Fin (2^seedWidth (wideField k)))
    (x : Fin (2^(wideField k * 2^outerDx k))) :
    Runs84 (7*k) _ _ s x (explicitW k hk s x) := by
  unfold explicitW
  apply extract84

theorem V84 (s : Fin (2^seedWidth (outerN k)))
    (x : Fin (2^(wideField k * 2^outerDx k))) :
    Runs84 k _ _ s x (explicitV k hk s x) := by
  unfold explicitV
  apply extract84

theorem Q84 (s : Fin (2^seedWidth (outerN k)))
    (q : Fin (2^seedWidth (wideField k)) × Fin (2^((outerN k)^32-seedWidth (wideField k)))) :
    Runs84 k _ _ s (explicitPDEquiv k hk q) (explicitQ k hk s q) := by
  unfold explicitQ
  apply extract84

theorem G84 (s : Fin (2^seedWidth (outerN k))) (y : Fin (2^((outerN k)^40))) :
    Runs84 k _ _ s y (explicitPDEquiv k hk (explicitG k hk s y)) := by
  unfold explicitG
  rw [Equiv.apply_symm_apply]
  apply extract84

#print axioms W84
#print axioms V84
#print axioms Q84
#print axioms G84
end Erdos78CZ16


end

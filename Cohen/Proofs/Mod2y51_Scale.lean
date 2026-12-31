module

public import AG_ExplicitColor
public import AG_RAMBridge

@[expose] public section

/-! Bound the concrete code enumeration by the unary graph input size. -/
namespace Erdos78CZ16

lemma growth51 (m : ℕ) (hm : 68 ≤ m) : 6*m+40 < 3^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m+1-1 = (m-1)+1 by omega,pow_succ]
    omega

theorem codes51 (N : ℕ) (hm : 68 ≤ scaleM N) :
    explicitPrime (fullP (scaleK N)) ^ fullD (scaleK N) ≤ N := by
  let m := scaleM N
  let L := Nat.clog 2 (Nat.clog 2 N)
  have hL : 3^(m-1) < L := by
    by_contra! h
    have : m ≤ m-1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr h
    change 68 ≤ m at hm
    omega
  have hg := growth51 m hm
  have hb : 2^(6*m+40) < Nat.clog 2 N := by
    by_contra! h
    have : L ≤ 6*m+40 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  let k := scaleK N
  let z := 2^(2*m)
  have hz : 3^m ≤ z := by
    unfold z
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hk : k ≤ 4*z := by
    have : m < 3^m := Nat.lt_pow_self (by decide : 1 < 3)
    change 68 ≤ m at hm
    change 3*m+7 ≤ 4*z
    omega
  have hx : outerDx k ≤ z := by
    unfold outerDx
    rw [show (k-7)/3 = m by unfold k scaleK m; omega]
    exact hz
  have hP : fullP k + 1 ≤ 800001*z^2 := by
    have ha : 1 ≤ z := Nat.one_le_pow _ 2 (by decide)
    have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 200000 hk) hx
    unfold fullP
    nlinarith
  have hd : fullD k ≤ 160000*z := by unfold fullD; omega
  have he : (fullP k + 1)*fullD k ≤ 2^(6*m+40) := by
    refine (Nat.mul_le_mul hP hd).trans ?_
    rw [pow_add,show 6*m = 2*m*3 by omega,pow_mul]
    change 800001*z^2*(160000*z) ≤ z^3*2^40
    nlinarith [Nat.zero_le (z^3)]
  have hp := (explicitPrime_spec (fullP k)).2.2
  rw [mul_comm,← pow_succ] at hp
  refine (Nat.pow_le_pow_left hp (fullD k)).trans ?_
  rw [← pow_mul]
  by_contra! h
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.le
  omega


theorem resources51 (N w : ℕ) (hm : 68 ≤ scaleM N)
    (hw : w ≤ explicitPrime (fullP (scaleK N))) :
    let p := explicitPrime (fullP (scaleK N))
    let d := fullD (scaleK N)
    p + p*p ≤ N + N*N ∧ w*p + p ≤ N + N*N ∧
    (((((10*d+8)+4)*w+3)+6)*p+4+4)*p^d+2 ≤ 41*N^4 := by
  intro p d
  have hc : p^d ≤ N := codes51 N hm
  have hp : 1 < p := (explicitPrime_spec (fullP (scaleK N))).1.one_lt
  have hd : 1 ≤ d := by unfold d fullD scaleK; omega
  have hpn : p ≤ N := calc
    p = p^1 := by simp
    _ ≤ p^d := Nat.pow_le_pow_right (by omega) hd
    _ ≤ N := hc
  have hdn : d ≤ N := (Nat.lt_pow_self hp).le.trans hc
  have hwn : w ≤ N := hw.trans hpn
  refine ⟨by gcongr, ?_, ?_⟩
  · rw [Nat.add_comm N]
    gcongr
  · calc
      _ ≤ (((((10*N+8)+4)*N+3)+6)*N+4+4)*N+2 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul (by gcongr) hc) _
      _ ≤ 41*N^4 := by
        have h1 : 1 ≤ N := by omega
        have h2 : N ≤ N^2 := by nlinarith
        have h3 : N^2 ≤ N^3 := by nlinarith
        have h4 : N^3 ≤ N^4 := by nlinarith
        linarith

#print axioms resources51
#print axioms codes51
#print axioms progDepth3Var_evalRAMB_spec
end Erdos78CZ16



end

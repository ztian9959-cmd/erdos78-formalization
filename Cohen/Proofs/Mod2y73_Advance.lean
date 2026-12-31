module

public import Mod2y72_Eval

@[expose] public section

/-! Advance from a saved coefficient state, retaining both pointers for the next coordinate. -/
namespace Erdos78CZ16

def keep73 (q : ℕ) := keep71 q ∨ q = 39 ∨ q = 40

theorem advance73 (R B L U X0 k r d M f n N : ℕ) (j : Fin M) (steps : n+N = d*j.val) (c : Fin (3^r) → BinField k)
    (x : BinField k) (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 44 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h26 : s.getD 26 0 = U) (h27 : s.getD 27 0 = 3^k) (h28 : s.getD 28 0 = 0)
    (h36 : s.getD 36 0 = 3^r) (h37 : s.getD 37 0 = 3^r)
    (h38 : s.getD 38 0 = 2*3^k) (h41 : s.getD 41 0 = N)
    (h42 : s.getD 42 0 = U+2*3^k) (h43 : s.getD 43 0 = X0)
    (h44 : s.getD 44 0 = U+2*3^k+2*3^k)
    (buf : buf71 L U (3^r) (2*3^k) s) (hu : U+3*(2*3^k) ≤ B)
    (hx : X0+2*3^k ≤ L) (mx : MemBinField m X0 k x)
    (src : arr71 k r n c s m)
    (fuel : cost72 k r N ≤ f) :
    ∃ g t u, evalRAMB R B eval72 f i s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ q, keep71 q → t.getD q 0 = s.getD q 0) ∧
      buf71 L U (3^r) (2*3^k) t ∧ arr71 k r (d*j.val) c t u ∧
      MemBinField u (U+2*3^k) k
        ((pvEval (binFieldBinomial k r) (2^d) M
          (∑ l, Polynomial.C (c l)*Polynomial.X^l.val) x).2 j) ∧
      ∀ a, a < L ∨ U+3*(2*3^k) ≤ a → u.getD a false = m.getD a false := by
  obtain ⟨p,v,y,e,len,bnd,cnt,_,keep,buf1,arr,frame⟩ :=
    multi71_spec R B L U k r n N (cost71 k r N) c i s m
      (by omega) hl hr h3 h21 h26 h27 h28 h36 h37 h38 h41 buf (by omega)
      src le_rfl
  rw [steps] at arr
  have saved := buf1
  obtain ⟨la,_,_,ha,_⟩ := buf1
  have xv : MemBinField y X0 k x := by
    intro b
    have hb := b.isLt
    rw [frame _ (by omega)]
    exact mx b
  let W := 2*3^k
  let H := 3^r * (72 * 3^k * 3^k + 108 * 3^k + 22) + 14 * 3^k + 4
  have hW : 2 ≤ W := by
    have : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    unfold W; omega
  have eqW : 2*3^k = W := rfl
  obtain ⟨q,t,u,ev,_,lt1,bt,kt,ans,ft⟩ :=
    progHornerEval_spec R B 42 39 43 44 26 27 36 23 30 31 32 33 34 35 28 3 21
      (by omega) (by decide) keep73 (by unfold keep73 keep71 keep69; omega)
      (U+W) (v.getD 39 0) X0 (U+W+W) U k (3^r) H (array66 k r c (d*j.val)) x
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) i v y len bnd (by omega) (by omega)
      ⟨(keep 42 (by unfold keep71 keep69; omega)).trans h42,rfl,
       (keep 43 (by unfold keep71 keep69; omega)).trans h43,
       (keep 44 (by unfold keep71 keep69; omega)).trans h44,
       (keep 26 (by unfold keep71 keep69; omega)).trans h26,
       (keep 27 (by unfold keep71 keep69; omega)).trans h27,cnt,
       (keep 28 (by unfold keep71 keep69; omega)).trans h28,
       (keep 3 (by unfold keep71 keep69; omega)).trans h3,
       (keep 21 (by unfold keep71 keep69; omega)).trans h21⟩ arr xv le_rfl
  refine ⟨_,t,u,seqBudget50 e ev fuel,lt1,bt,fun l h => (kt l (Or.inl h)).trans (keep l h),
    ?_,?_,horner66 k r d M c x j u _ ans,?_⟩
  · unfold buf71
    rw [kt 39 (Or.inr (Or.inl rfl)),kt 40 (Or.inr (Or.inr rfl))]
    exact saved
  · intro l b
    have bl := b.isLt
    have bd := Nat.mul_le_mul_right (2*3^k) l.isLt
    rw [Nat.succ_mul] at bd
    rw [kt 39 (Or.inr (Or.inl rfl)),ft _ (by omega) (by omega) (by omega)]
    exact arr l b
  intro a h
  rw [ft _ (by omega) (by omega) (by omega),frame _ (by omega)]

#print axioms advance73
end Erdos78CZ16


end

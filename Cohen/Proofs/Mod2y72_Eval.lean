module

public import Mod2y71_Multi

@[expose] public section

/-! A PV coordinate from a prepared input array. The Horner accumulator follows scratch. -/
namespace Erdos78CZ16

def eval72 : RAMProg := .seq multi71
  (progHornerEval 42 39 43 44 26 27 36 23 30 31 32 33 34 35 28 3 21)

def cost72 (k r N : ℕ) := cost71 k r N +
  (3^r * (72 * 3^k * 3^k + 108 * 3^k + 22) + 14 * 3^k + 4)

theorem eval72_spec (R B L U X0 k r d M f : ℕ) (j : Fin M) (c : Fin (3^r) → BinField k)
    (x : BinField k) (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 44 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h26 : s.getD 26 0 = U) (h27 : s.getD 27 0 = 3^k) (h28 : s.getD 28 0 = 0)
    (h36 : s.getD 36 0 = 3^r) (h37 : s.getD 37 0 = 3^r)
    (h38 : s.getD 38 0 = 2*3^k) (h41 : s.getD 41 0 = d*j.val)
    (h42 : s.getD 42 0 = U+2*3^k) (h43 : s.getD 43 0 = X0)
    (h44 : s.getD 44 0 = U+2*3^k+2*3^k)
    (buf : buf71 L U (3^r) (2*3^k) s) (hu : U+3*(2*3^k) ≤ B)
    (hx : X0+2*3^k ≤ L) (mx : MemBinField m X0 k x)
    (src : ∀ l : Fin (3^r), MemBinField m (s.getD 39 0+l.val*(2*3^k)) k (c l))
    (fuel : cost72 k r (d*j.val) ≤ f) :
    ∃ g t u, evalRAMB R B eval72 f i s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ q, keep71 q → t.getD q 0 = s.getD q 0) ∧
      MemBinField u (U+2*3^k) k
        ((pvEval (binFieldBinomial k r) (2^d) M
          (∑ l, Polynomial.C (c l)*Polynomial.X^l.val) x).2 j) ∧
      ∀ a, a < L ∨ U+3*(2*3^k) ≤ a → u.getD a false = m.getD a false := by
  obtain ⟨p,v,y,e,len,bnd,cnt,_,keep,buf1,arr,frame⟩ :=
    multi71_spec R B L U k r 0 (d*j.val) (cost71 k r (d*j.val)) c i s m
      (by omega) hl hr h3 h21 h26 h27 h28 h36 h37 h38 h41 buf (by omega)
      (by simpa only [arr71,array66] using src) le_rfl
  rw [Nat.zero_add] at arr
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
      (by omega) (by decide) keep71 (by unfold keep71 keep69; omega)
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
  refine ⟨_,t,u,seqBudget50 e ev fuel,lt1,bt,fun l h => (kt l h).trans (keep l h),
    horner66 k r d M c x j u _ ans,?_⟩
  intro a h
  rw [ft _ (by omega) (by omega) (by omega),frame _ (by omega)]

#print axioms eval72_spec
end Erdos78CZ16

end

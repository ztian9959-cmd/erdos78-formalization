module

public import Mod2y73_Advance

@[expose] public section

/-! Reload the counters and advance one PV coordinate. -/
namespace Erdos78CZ16

def reset74 : RAMProg := .seq (progAdd 36 37 28) (progAdd 41 45 28)
def next74 : RAMProg := .seq reset74 eval72

theorem next74_spec (R B L U X0 k r d M f : ℕ) (j : Fin M) (hj : 0 < j.val) (c : Fin (3^r) → BinField k)
    (x : BinField k) (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 45 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h26 : s.getD 26 0 = U) (h27 : s.getD 27 0 = 3^k) (h28 : s.getD 28 0 = 0)
    (h37 : s.getD 37 0 = 3^r)
    (h38 : s.getD 38 0 = 2*3^k) (h45 : s.getD 45 0 = d)
    (h42 : s.getD 42 0 = U+2*3^k) (h43 : s.getD 43 0 = X0)
    (h44 : s.getD 44 0 = U+2*3^k+2*3^k)
    (buf : buf71 L U (3^r) (2*3^k) s) (hu : U+3*(2*3^k) ≤ B)
    (hx : X0+2*3^k ≤ L) (mx : MemBinField m X0 k x)
    (src : arr71 k r (d*(j.val-1)) c s m)
    (fuel : 2 + cost72 k r d ≤ f) :
    ∃ g t u, evalRAMB R B next74 f i s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ q, keep71 q → t.getD q 0 = s.getD q 0) ∧
      buf71 L U (3^r) (2*3^k) t ∧ arr71 k r (d*j.val) c t u ∧
      MemBinField u (U+2*3^k) k
        ((pvEval (binFieldBinomial k r) (2^d) M
          (∑ l, Polynomial.C (c l)*Polynomial.X^l.val) x).2 j) ∧
      ∀ a, a < L ∨ U+3*(2*3^k) ≤ a → u.getD a false = m.getD a false := by
  have e1 := evalRAMB_add (d:=36) (a:=37) (b:=28) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) hr
  rw [h37,h28,Nat.add_zero] at e1
  have b1 := regsBound_set hr 36 (3^r) (h37 ▸ (hr ⟨37,by omega⟩ : s.getD 37 0 ≤ B))
  have e2 := evalRAMB_add (d:=41) (a:=45) (b:=28) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),
    h45,h28,Nat.add_zero] at e2
  let v := (s.set 36 (3^r)).set 41 d
  have b2 := regsBound_set b1 41 d (h45 ▸ (hr ⟨45,by omega⟩ : s.getD 45 0 ≤ B))
  have keep (q : ℕ) (a : q ≠ 36) (b : q ≠ 41) : v.getD q 0 = s.getD q 0 := by
    unfold v
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm b),getD_set_ne_of_ne _ _ _ _ (Ne.symm a)]
  have vb : buf71 L U (3^r) (2*3^k) v := by
    unfold buf71
    rw [keep 39 (by decide) (by decide),keep 40 (by decide) (by decide)]
    exact buf
  have vs : arr71 k r (d*(j.val-1)) c v m := by
    unfold arr71
    rw [keep 39 (by decide) (by decide)]
    exact src
  have steps : d*(j.val-1)+d = d*j.val := by rw [← Nat.mul_succ,show (j.val-1).succ = j.val by omega]
  obtain ⟨g,t,u,e,len,br,kt,rest⟩ := advance73 R B L U X0 k r d M (cost72 k r d)
    (d*(j.val-1)) d j steps c x i v m (by omega) (by simp [v,hl]) b2
    ((keep 3 (by decide) (by decide)).trans h3)
    ((keep 21 (by decide) (by decide)).trans h21)
    ((keep 26 (by decide) (by decide)).trans h26)
    ((keep 27 (by decide) (by decide)).trans h27)
    ((keep 28 (by decide) (by decide)).trans h28)
    (by unfold v; rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by omega)])
    ((keep 37 (by decide) (by decide)).trans h37) ((keep 38 (by decide) (by decide)).trans h38)
    (getD_set_eq_of_lt _ _ _ (by simp [hl]; omega))
    ((keep 42 (by decide) (by decide)).trans h42)
    ((keep 43 (by decide) (by decide)).trans h43)
    ((keep 44 (by decide) (by decide)).trans h44)
    vb hu hx mx vs le_rfl
  refine ⟨_,t,u,seqBudget50 (seq50 e1 e2) e fuel,len,br,?_,rest⟩
  intro q hq
  exact (kt q hq).trans (keep q (by unfold keep71 keep69 at hq; omega) hq.2.2.2)

#print axioms next74_spec
end Erdos78CZ16


end

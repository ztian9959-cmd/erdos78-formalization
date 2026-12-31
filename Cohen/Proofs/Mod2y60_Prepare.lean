module

public import Mod2y59_Bits

@[expose] public section

/-! Append the current table index to the low extractor bits without changing the table. -/
namespace Erdos78CZ16

def prepare60 : RAMProg :=
  .seq (progMul 20 14 3) (.seq (progConst 21 2) bits59)

theorem prepare60_spec {M W : ℕ} (hW : Nat.clog 2 M ≤ W) (r : Fin M)
    (y : Fin (2^W)) (R B f a : ℕ) (i m : List Bool) (s : List ℕ)
    (hR : 22 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h14 : s.getD 14 0 = r.val)
    (h18 : s.getD 18 0 = Nat.clog 2 M)
    (h19 : s.getD 19 0 = a+(W-Nat.clog 2 M))
    (ha : a+W ≤ B) (hB : 2 ≤ B) (hf : 7*Nat.clog 2 M+3 ≤ f)
    (lo : ∀ j < W-Nat.clog 2 M, m.getD (a+j) false = y.val.testBit j) :
    ∃ k t u, evalRAMB R B prepare60 f i s m = some (k,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j, j < 18 ∨ 22 < j → t.getD j 0 = s.getD j 0) ∧
      (∀ j < W, u.getD (a+j) false =
        (packNonPow2 M W hW (r,binTruncProj W (W-Nat.clog 2 M) y)).val.testBit j) ∧
      ∀ l, l < a+(W-Nat.clog 2 M) ∨ a+W ≤ l → u.getD l false = m.getD l false := by
  have hv : r.val ≤ B := h14 ▸ (hr ⟨14,by omega⟩ : s.getD 14 0 ≤ B)
  have e1 := evalRAMB_mul (d:=20) (a:=14) (b:=3) (f:=f-2+1) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hr
  rw [h14,h3,mul_one] at e1
  have b1 := regsBound_set hr 20 r.val hv
  have e2 := evalRAMB_const (d:=21) (a:=2) (f:=f-2) (i:=i) (m:=m) (by omega) b1
  have b2 := regsBound_set b1 21 2 hB
  have keep (j : ℕ) (hj : j ≠ 20) (hj1 : j ≠ 21) :
      ((s.set 20 r.val).set 21 2).getD j 0 = s.getD j 0 := by
    rw [getD_set_ne_of_ne _ _ _ _ (Ne.symm hj1),getD_set_ne_of_ne _ _ _ _ (Ne.symm hj)]
  obtain ⟨k,t,u,e,l,b,_,_,kt,high,out⟩ := bits59_spec R B (f-2) (a+(W-Nat.clog 2 M))
    (Nat.clog 2 M) r.val i m _ hR (by simp [hl]) b2
    ((keep 3 (by decide) (by decide)).trans h3)
    ((keep 18 (by decide) (by decide)).trans h18)
    ((keep 19 (by decide) (by decide)).trans h19)
    (by rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by omega)])
    (by rw [getD_set_eq_of_lt _ _ _ (by simp [hl]; omega)]) (by omega) (by omega)
  have run := evalRAMB_seq e1 (evalRAMB_seq e2 e)
  rw [show f-2+1+1 = f by omega] at run
  refine ⟨k,t,u,run,l,b,?_,?_,fun j hj => out j (by omega)⟩
  · intro j hj
    exact (kt j (by omega) (by omega) (by omega) (by omega)).trans (keep j (by omega) (by omega))
  · intro j hj
    rw [packed56]
    split
    · rename_i h
      rw [out _ (by omega),lo j h]
    · rw [← high _ (by omega)]
      congr 1
      omega

#print axioms prepare60_spec
end Erdos78CZ16


end

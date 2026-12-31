module

public import Mod2y108_Query

@[expose] public section

/-! Serialize the left vertex and append the index above the low GUV bits. -/
namespace Erdos78CZ16

noncomputable def ext110 (k : ℕ) (hk : 210 ≤ k)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k)) :=
  let S := 2^guvSeedBits (fullNMin k) (wy89 k) (fullE k)
  haveI : NeZero S := ⟨by positivity⟩
  guvTargetExt (fullNMin k) (wy89 k) (fullE k) (full_params_ok k hk).2.1
    (rowSeed40 S r.val) y

def blocks110 : RAMProg :=
  .seq bits59 (.seq (progSub 18 43 24) (.seq (progAdd 19 19 18)
    (.seq (progMul 18 24 3) prepare60)))

theorem blocks110_spec {R B : ℕ} (k X : ℕ) (hk : 210 ≤ k)
    (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k)))
    (r : Fin (size57 k)) (i m : List Bool) (s : List ℕ)
    (hR : 43 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (one : s.getD 3 0 = 1) (idx : s.getD 14 0 = r.val)
    (cnt : s.getD 18 0 = wx89 k) (ptr : s.getD 19 0 = X)
    (src : s.getD 20 0 = x.val) (two : s.getD 21 0 = 2)
    (width : s.getD 24 0 = Nat.clog 2 (size57 k)) (wy : s.getD 43 0 = wy89 k)
    (cap : X+wx89 k+wy89 k ≤ B)
    (lo : MemBits m (X+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val) :
    ∃ f t u, evalRAMB R B blocks110 (7*wx89 k+7*Nat.clog 2 (size57 k)+7) i s m =
      some (f,t,u) ∧ t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j, j < 18 ∨ 22 < j → t.getD j 0 = s.getD j 0) ∧
      MemBits u X (wx89 k) x.val ∧
      MemBits u (X+wx89 k) (wy89 k) (rowArg57 k hk y r).val ∧
      ∀ j, j < X ∨ X+wx89 k+wy89 k ≤ j → u.getD j false = m.getD j false := by
  have w : Nat.clog 2 (size57 k) ≤ wy89 k := width57 k hk
  have b2 : 2 ≤ B := two ▸ (show s.getD 21 0 ≤ B from hb ⟨21,by omega⟩)
  obtain ⟨_,v,n,e,l,b,_,p,keep,left,frame⟩ :=
    bits59_spec R B (7*wx89 k+1) X (wx89 k) x.val i m s (by omega) hl hb
      one cnt ptr src two (by omega) le_rfl
  have kv (j : ℕ) (hj : j < 18 ∨ 22 < j) := keep j (by omega) (by omega) (by omega) (by omega)
  let H := Nat.clog 2 (size57 k)
  let D := wy89 k-H
  let Y := X+wx89 k
  have e1 := evalRAMB_sub (d:=18) (a:=43) (b:=24) (f:=0) (i:=i) (m:=n)
    (by omega) (by omega) (by omega) b
  rw [kv 43 (by decide),kv 24 (by decide),wy,width] at e1
  have b1 := regsBound_set b 18 D (by omega)
  have e2 := evalRAMB_add (d:=19) (a:=19) (b:=18) (f:=0) (i:=i) (m:=n)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),p,getD_set_eq_of_lt _ _ _ (by omega)] at e2
  have b' := regsBound_set b1 19 (Y+D) (by omega)
  have e3 := evalRAMB_mul (d:=18) (a:=24) (b:=3) (f:=0) (i:=i) (m:=n)
    (by omega) (by omega) (by omega) b'
  simp (disch := decide) only [getD_set_ne_of_ne,kv,width,one,mul_one] at e3
  let z := ((v.set 18 D).set 19 (Y+D)).set 18 H
  have bz : RegsBound R B z := regsBound_set b' 18 H (by omega)
  have kz (j : ℕ) (hj : j < 18 ∨ 22 < j) : z.getD j 0 = s.getD j 0 := by
    unfold z
    simp (disch := omega) only [getD_set_ne_of_ne,kv]
  obtain ⟨_,t,u,ep,lt,bt,kt,right,out⟩ := prepare60_spec w r (ext110 k hk y r)
    R B (7*H+3) Y i n z (by omega) (by simp [z,l]) bz
    ((kz 3 (by decide)).trans one) ((kz 14 (by decide)).trans idx)
    (getD_set_eq_of_lt _ _ _ (by simp [l]; omega))
    (by unfold z; rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by simp [l]; omega)])
    cap b2 le_rfl (fun j hj => (frame _ (.inr (by omega))).trans (lo j hj))
  refine ⟨_,t,u,seqBudget50 e (seq50 e1 (seq50 e2 (seq50 e3 ep))) (by omega),
    lt,bt,fun j hj => (kt j hj).trans (kz j hj),?_,right,?_⟩
  · intro j hj
    exact (out _ (.inl (by omega))).trans (left j hj)
  · intro j hj
    exact (out _ (by omega)).trans (frame _ (by omega))

#print axioms blocks110_spec
end Erdos78CZ16

end

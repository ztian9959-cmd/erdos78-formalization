module

public import Mod2y66_Coordinates

@[expose] public section

/-! A single PV coefficient update using two source pointers to the same field element. -/
namespace Erdos78CZ16

def fix67 : RAMProg := .ite0 29 .skip (progBinFieldMulX 23 27 30 31 32 33 21 3)
def cell67 : RAMProg := .seq (progBinFieldMul 23 24 25 26 27 30 31 32 33 34 35 28 3 21) fix67
def cost67 (k : ℕ) := 72*3^k*3^k + 72*3^k + 10 + (14*3^k+14)
def keep67 (j : ℕ) := j < 30 ∨ 35 < j

theorem fix67_spec (R B dst k : ℕ) (v : BinField k) (wrap : Prop) [Decidable wrap]
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 35 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (hd : dst+2*3^k ≤ B) (h2 : 2 ≤ B)
    (d : s.getD 23 0 = dst) (h : s.getD 27 0 = 3^k)
    (two : s.getD 21 0 = 2) (one : s.getD 3 0 = 1)
    (flag : s.getD 29 0 = 0 ↔ ¬ wrap) (hv : MemBinField m dst k v) :
    ∃ f t u, evalRAMB R B fix67 (14*3^k+14) i s m = some (f,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j, keep67 j → t.getD j 0 = s.getD j 0) ∧
      MemBinField u dst k (if wrap then v * binFieldGen k else v) ∧
      ∀ a, a < dst ∨ dst+2*3^k ≤ a → u.getD a false = m.getD a false := by
  unfold fix67
  by_cases hw : wrap
  · obtain ⟨f,t,u,e,_,l,b,keep,z,out⟩ := progBinFieldMulX_spec R B 23 27 30 31 32 33 21 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
      keep67 (by unfold keep67; omega) (by unfold keep67; omega)
      (by unfold keep67; omega) (by unfold keep67; omega)
      dst k (14*3^k+12) v i s m hl hb hd h2 d h two one hv le_rfl
    have e1 := fuel50 R B _ 1 _ _ _ _ _ _ _ e
    refine ⟨f,t,u,evalRAMB_ite0_nz ?_ e1,l,b,keep,by rwa [if_pos hw],out⟩
    rw [Nat.mod_eq_of_lt (by omega : 29 < R+1)]
    exact fun hz => flag.mp hz hw
  · refine ⟨14*3^k+13,s,m,evalRAMB_ite0_zero ?_ ?_,hl,hb,fun _ _ => rfl,by rwa [if_neg hw],fun _ _ => rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega : 29 < R+1)]
      exact flag.mpr hw
    · rfl

theorem cell67_spec (R B dst src tmp k D : ℕ) (c : Fin D → BinField k) (j : Fin D)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 35 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (hd : dst+2*3^k ≤ B) (hs : src+2*3^k ≤ B) (ht : tmp+2*3^k ≤ B) (h2 : 2 ≤ B)
    (ds : dst+2*3^k ≤ src ∨ src+2*3^k ≤ dst)
    (dt : dst+2*3^k ≤ tmp ∨ tmp+2*3^k ≤ dst)
    (ts : tmp+2*3^k ≤ src ∨ src+2*3^k ≤ tmp)
    (d : s.getD 23 0 = dst) (a : s.getD 24 0 = src) (b : s.getD 25 0 = src)
    (t0 : s.getD 26 0 = tmp) (h : s.getD 27 0 = 3^k) (zero : s.getD 28 0 = 0)
    (two : s.getD 21 0 = 2) (one : s.getD 3 0 = 1)
    (flag : s.getD 29 0 = 0 ↔ 2*j.val < D) (hv : MemBinField m src k (c j)) :
    ∃ f t u, evalRAMB R B cell67 (cost67 k) i s m = some (f,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ q, keep67 q → t.getD q 0 = s.getD q 0) ∧
      MemBinField u dst k (scatter65 (binFieldGen k) c j) ∧
      ∀ q, (q < dst ∨ dst+2*3^k ≤ q) → (q < tmp ∨ tmp+2*3^k ≤ q) →
        u.getD q false = m.getD q false := by
  obtain ⟨f,r,v,e,_,lr,br,kr,vr,fr⟩ :=
    progBinFieldMul_spec R B 23 24 25 26 27 30 31 32 33 34 35 28 3 21
      (by omega) (by decide) keep67
      (by unfold keep67; omega) dst src src tmp k (72*3^k*3^k+72*3^k+10)
      (c j) (c j) ds ds dt ts ts i s m hl hb ⟨hd,hs,hs,ht⟩ h2
      ⟨d,a,b,t0,h,zero,one,two⟩ hv hv le_rfl
  have low (q : ℕ) (hq : q < 30) := kr q (Or.inl hq)
  obtain ⟨g,t,u,e2,lt1,bt,kt,vt,ft⟩ := fix67_spec R B dst k (c j*c j) (D ≤ 2*j.val)
    i r v hR lr br hd h2 ((low 23 (by decide)).trans d) ((low 27 (by decide)).trans h)
    ((low 21 (by decide)).trans two) ((low 3 (by decide)).trans one)
    (by rw [low 29 (by decide),flag,not_le]) vr
  refine ⟨_,t,u,seq50 e e2,lt1,bt,fun q hq => (kt q hq).trans (kr q hq),?_,
    fun q hq hq2 => (ft q hq).trans (fr q hq hq2)⟩
  unfold scatter65
  rw [sq]
  split <;> split at vt <;> first | exact vt | omega

#print axioms fix67_spec
#print axioms cell67_spec
end Erdos78CZ16

end

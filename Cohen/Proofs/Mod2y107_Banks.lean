module

public import Mod2y105_Logs

@[expose] public section

/-! Populate both design banks from the two field half-widths. -/
namespace Erdos78CZ16

def bank107 (j : ℕ) : RAMProg :=
  .seq (progMul 5 21 (j+2)) (.seq (progMul 5 21 5)
    (.seq logs105 (.seq (progMul j 10 3) (progMul (j+1) 7 3))))

def units107 (s : List ℕ) := s.getD 3 0 = 1 ∧ s.getD 21 0 = 2 ∧ s.getD 22 0 = 3

theorem bank107_spec {R B : ℕ} (j h : ℕ) (s : List ℕ) (i m : List Bool)
    (lo : 22 < j) (hi : j+2 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (cap : designSize (2*h) ≤ B) (units : units107 s) (arg : s.getD (j+2) 0 = h) :
    ∃ f t, evalRAMB R B (bank107 j) (16*B+19) i s m = some (f,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ units107 t ∧
      t.getD j 0 = 3^designIndex (2*h) ∧ t.getD (j+1) 0 = designSize (2*h) ∧
      ∀ a, 10 < a → a ≠ j → a ≠ j+1 → t.getD a 0 = s.getD a 0 := by
  obtain ⟨one,two,three⟩ := units
  have bound := (design_lower (2*h)).trans cap
  have e1 := evalRAMB_mul (d:=5) (a:=21) (b:=j+2) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) hb
  rw [two,arg] at e1
  have b1 := regsBound_set hb 5 (2*h) (by omega)
  have e2 := evalRAMB_mul (d:=5) (a:=21) (b:=5) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) b1
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),two,getD_set_eq_of_lt _ _ _ (by omega)] at e2
  let v := (s.set 5 (2*h)).set 5 (2*(2*h))
  have bv : RegsBound R B v := regsBound_set b1 5 _ bound
  have kv (a : ℕ) (ha : a ≠ 5) : v.getD a 0 = s.getD a 0 := by
    unfold v
    rw [getD_set_ne_of_ne _ _ _ _ ha.symm,getD_set_ne_of_ne _ _ _ _ ha.symm]
  obtain ⟨_,u,e3,lu,bu,du,su,ku⟩ := logs105_spec (2*h) v i m (by omega)
    (by simp [v,hl]) bv cap ((kv 3 (by decide)).trans one)
    ((kv 21 (by decide)).trans two) ((kv 22 (by decide)).trans three)
    (getD_set_eq_of_lt _ _ _ (by simp [hl]; omega))
  have ou := (ku 3 (.inl (by decide))).trans ((kv 3 (by decide)).trans one)
  have e4 := evalRAMB_mul (d:=j) (a:=10) (b:=3) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) bu
  rw [du,ou,mul_one] at e4
  let d := 3^designIndex (2*h)
  have bd : d ≤ B := by unfold d; rw [← du]; exact bu ⟨10,by omega⟩
  have b4 := regsBound_set bu j d bd
  have e5 := evalRAMB_mul (d:=j+1) (a:=7) (b:=3) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) b4
  rw [getD_set_ne_of_ne _ _ _ _ (by omega),getD_set_ne_of_ne _ _ _ _ (by omega),
    su,ou,mul_one] at e5
  let t := (u.set j d).set (j+1) (designSize (2*h))
  have keep (a : ℕ) (ha : keep105 a) (ne : a ≠ 5) (n : a ≠ j) (n' : a ≠ j+1) :
      t.getD a 0 = s.getD a 0 := by
    unfold t
    rw [getD_set_ne_of_ne _ _ _ _ n'.symm,getD_set_ne_of_ne _ _ _ _ n.symm,ku a ha,kv a ne]
  refine ⟨_,t,seqBudget50 e1 (seq50 e2 (seq50 e3 (seq50 e4 e5))) (by omega),
    by simp [t,lu],regsBound_set b4 _ _ cap,?_,?_,?_,fun a ha => keep a (.inr ha) (by omega)⟩
  · unfold units107
    rw [keep 3 (.inl (by decide)) (by decide) (by omega) (by omega),
        keep 21 (.inr (by decide)) (by decide) (by omega) (by omega),
        keep 22 (.inr (by decide)) (by decide) (by omega) (by omega)]
    exact ⟨one,two,three⟩
  · unfold t
    rw [getD_set_ne_of_ne _ _ _ _ (by omega),getD_set_eq_of_lt _ _ _ (by omega)]
  · exact getD_set_eq_of_lt _ _ _ (by simp [lu]; omega)

#print axioms bank107_spec

def banks107 : RAMProg := .seq (bank107 52) (bank107 64)

def input107 (s : List ℕ) (a X : ℕ) : Prop :=
  let k := a+8
  units107 s ∧ s.getD 18 0 = X ∧ s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧
  s.getD 43 0 = wy89 k ∧ s.getD 54 0 = 3^(7*k) ∧
  s.getD 66 0 = 3^k ∧ s.getD 70 0 = wq89 k ∧ s.getD 72 0 = wx89 k

theorem banks107_spec {R B : ℕ} (a X : ℕ) (s : List ℕ) (i m : List Bool)
    (hr : 236 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s)
    (hk : 46 ≤ a+8) (hx : wx89 (a+8) ≤ i.length) (hy : wy89 (a+8) ≤ i.length)
    (cap : X+7*i.length ≤ B) (arg : input107 s a X) :
    ∃ f t, evalRAMB R B banks107 (32*B+38) i s m = some (f,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ seed102 t a X := by
  let k := a+8
  have geo := (geometry101 k i.length X hk hx hy).trans cap
  have size := (capacity98 k _ B geo).2
  have cw : designSize (wideField k) ≤ B := by omega
  have cn : designSize (outerN k) ≤ B := by omega
  obtain ⟨u,x,a0,a1,y,w,n,q,z⟩ := arg
  obtain ⟨_,v,ev,lv,bv,uv,dw,sw,kv⟩ := bank107_spec 52 (3^(7*k)) s i m
    (by decide) (by omega) hl hb cw u w
  obtain ⟨_,t,et,lt,bt,_,dn,sn,kt⟩ := bank107_spec 64 (3^k) v i m
    (by decide) (by omega) lv bv cn uv ((kv 66 (by decide) (by decide) (by decide)).trans n)
  refine ⟨_,t,seqBudget50 ev et (by omega),lt,bt,?_⟩
  simp only [seed102]
  simp (disch := decide) only [kt,kv]
  exact ⟨x,a0,a1,y,dw,sw,w,dn,sn,n,q,z⟩

#print axioms banks107_spec
end Erdos78CZ16

end

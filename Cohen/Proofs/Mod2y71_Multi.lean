module

public import Mod2y70_Swap

@[expose] public section

/-! Repeated PV squaring. Register 39 always points at the newest array. -/
namespace Erdos78CZ16

def multi71 := RAMProg.whileNZ 41 (.seq round69 (.seq swap70 (progSub 41 41 3)))
def cost71 (k r n : ℕ) := ((cost67 k+11)*3^r+8)*n+1
def keep71 (j : ℕ) := keep69 j ∧ j ≠ 39 ∧ j ≠ 40 ∧ j ≠ 41

def buf71 (L U D W : ℕ) (s : List ℕ) : Prop :=
  let A := s.getD 39 0
  let Z := s.getD 40 0
  L ≤ A ∧ L ≤ Z ∧ (A+D*W ≤ Z ∨ Z+D*W ≤ A) ∧ A+D*W ≤ U ∧ Z+D*W ≤ U

def arr71 (k r n : ℕ) (c : Fin (3^r) → BinField k) (s : List ℕ) (m : List Bool) :=
  ∀ j : Fin (3^r), MemBinField m (s.getD 39 0+j.val*(2*3^k)) k (array66 k r c n j)

theorem multi71_spec (R B L U k r n N f : ℕ) (c : Fin (3^r) → BinField k)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 41 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h26 : s.getD 26 0 = U) (h27 : s.getD 27 0 = 3^k) (h28 : s.getD 28 0 = 0)
    (h36 : s.getD 36 0 = 3^r) (h37 : s.getD 37 0 = 3^r)
    (h38 : s.getD 38 0 = 2*3^k) (h41 : s.getD 41 0 = N)
    (buf : buf71 L U (3^r) (2*3^k) s) (hu : U+2*3^k ≤ B)
    (src : arr71 k r n c s m) (fuel : cost71 k r N ≤ f) :
    ∃ g t u, evalRAMB R B multi71 f i s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 36 0 = 3^r ∧ t.getD 41 0 = 0 ∧
      (∀ j, keep71 j → t.getD j 0 = s.getD j 0) ∧
      buf71 L U (3^r) (2*3^k) t ∧ arr71 k r (n+N) c t u ∧
      ∀ a, a < L ∨ U+2*3^k ≤ a → u.getD a false = m.getD a false := by
  let C := (cost67 k+11)*3^r+1
  let I := fun (q g : ℕ) (t : List ℕ) (u : List Bool) =>
    q ≤ N ∧ (C+7)*q+1 ≤ g ∧ t.length = R+1 ∧ RegsBound R B t ∧
    t.getD 36 0 = 3^r ∧ t.getD 41 0 = q ∧
    (∀ j, keep71 j → t.getD j 0 = s.getD j 0) ∧
    buf71 L U (3^r) (2*3^k) t ∧ arr71 k r (n+(N-q)) c t u ∧
    ∀ a, a < L ∨ U+2*3^k ≤ a → u.getD a false = m.getD a false
  have init : I N f s m := ⟨le_rfl,fuel,hl,hr,h36,h41,fun _ _ => rfl,buf,
    by simpa using src,fun _ _ => rfl⟩
  suffices h : ∃ g t u, evalRAMB R B multi71 f i s m = some (g,t,u) ∧ I 0 (g+1) t u by
    obtain ⟨g,t,u,e,_,_,rest⟩ := h
    exact ⟨g,t,u,e,rest⟩
  refine evalRAMB_whileNZ_bounded R B 41 _ i I ?_ ?_ N f s m init
  · rintro g t u ⟨_,hg,_,_,_,cnt,_⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 41 < R+1)],by omega⟩
  · rintro q g t u ⟨hq,hg,len,br,ct,cnt,keep,buf1,input,out⟩
    rw [Nat.mul_succ] at hg
    obtain ⟨la,lz,sep,ha,hz⟩ := buf1
    have one := (keep 3 (by unfold keep71 keep69; omega)).trans h3
    have deg := (keep 37 (by unfold keep71 keep69; omega)).trans h37
    obtain ⟨p,v,y,e,lv,bv,_,kv,written,frame⟩ :=
      round69_spec R B (t.getD 39 0) (t.getD 40 0) U k r (n+(N-(q+1))) C c i t u
        (by omega) len br one ((keep 21 (by unfold keep71 keep69; omega)).trans h21)
        ((keep 26 (by unfold keep71 keep69; omega)).trans h26)
        ((keep 27 (by unfold keep71 keep69; omega)).trans h27)
        ((keep 28 (by unfold keep71 keep69; omega)).trans h28) ct deg
        ((keep 38 (by unfold keep71 keep69; omega)).trans h38) rfl rfl sep ha hz hu input le_rfl
    obtain ⟨w,sw,lw,bw,w39,w40,w36,kw⟩ := swap70_spec R B i y v (by omega) lv bv
      (by rw [kv 28 (by unfold keep69; omega),keep 28 (by unfold keep71 keep69; omega),h28])
    have wk (j : ℕ) (hj : keep69 j) (a : j ≠ 39) (b : j ≠ 40) :
        w.getD j 0 = t.getD j 0 :=
      (kw j (by unfold keep69 at hj; omega) (by unfold keep69 at hj; omega) a b).trans (kv j hj)
    have sub := evalRAMB_sub (d:=41) (a:=41) (b:=3) (i:=i) (m:=y) (f:=0)
      (by omega) (by omega) (by omega) bw
    rw [wk 41 (by unfold keep69; omega) (by decide) (by decide),cnt,
      wk 3 (by unfold keep69; omega) (by decide) (by decide),one,Nat.add_sub_cancel] at sub
    have run := budget50 (seq50 e (seq50 sw sub)) (show C+(4+1) ≤ g-1 by omega)
    let z := w.set 41 q
    have zk (j : ℕ) (hj : 41 ≠ j) : z.getD j 0 = w.getD j 0 := getD_set_ne_of_ne _ _ _ _ hj
    have z39 := (zk 39 (by decide)).trans (w39.trans (kv 40 (by unfold keep69; omega)))
    have z40 := (zk 40 (by decide)).trans (w40.trans (kv 39 (by unfold keep69; omega)))
    have qb : q ≤ B := by
      have hh : t.getD 41 0 ≤ B := br ⟨41,by omega⟩
      omega
    let rem := 0+0+p+(g-1-(C+(4+1)))
    refine ⟨by rw [Nat.mod_eq_of_lt (by omega : 41 < R+1),cnt]; omega,by omega,rem-1,z,y,
      by rw [show rem-1+1 = rem by unfold rem; omega]; exact run,by omega,by unfold rem; omega,
      by simp [z,lw],regsBound_set bw _ _ qb,?_,getD_set_eq_of_lt _ _ _ (by omega),?_,?_,?_,?_⟩
    · rw [zk 36 (by decide),w36,kv 37 (by unfold keep69; omega),deg]
    · intro j hj
      rw [zk j (Ne.symm hj.2.2.2),wk j hj.1 hj.2.1 hj.2.2.1,keep j hj]
    · simp only [buf71,z39,z40]
      exact ⟨lz,la,sep.symm,hz,ha⟩
    · unfold arr71
      rw [z39,show n+(N-q) = n+(N-(q+1))+1 by omega]
      exact written
    · intro a h
      rw [frame _ (by omega) (by omega),out _ h]

#print axioms multi71_spec
end Erdos78CZ16

end

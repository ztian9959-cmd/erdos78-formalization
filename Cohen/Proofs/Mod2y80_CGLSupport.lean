module

public import AG_RAMAdvice

@[expose] public section

/-! Standalone support for CGL advice traversal. -/
namespace Erdos78CZ16

private theorem padFuel80 (R B : ℕ) (p : RAMProg) (d : ℕ) :
    ∀ f i rs m k s t, evalRAMB R B p f i rs m = some (k,s,t) →
      evalRAMB R B p (f+d) i rs m = some (k+d,s,t) := by
  induction p with
  | skip => simp [evalRAMB]
  | op o x a b ho =>
    intro f i rs m k s t h
    cases f <;> simp [evalRAMB,Nat.succ_add] at h ⊢
    grind
  | seq p q hp hq =>
    intro f i rs m k s t h
    rw [evalRAMB] at h ⊢
    cases e : evalRAMB R B p f i rs m with
    | none => simp [e] at h
    | some v =>
      obtain ⟨j,u,w⟩ := v
      rw [hp _ _ _ _ _ _ _ e]
      rw [e] at h
      exact hq j i u w k s t h
  | ite0 r p q hp hq =>
    intro f i rs m k s t h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [Nat.succ_add,evalRAMB]
      rw [evalRAMB] at h
      split at h
      · rename_i hz
        rw [if_pos hz]
        exact hp _ _ _ _ _ _ _ h
      · rename_i hn
        rw [if_neg hn]
        split at h
        · rename_i j u w e
          rw [hq _ _ _ _ _ _ _ e,Nat.succ_add]
          cases h
          rfl
        · contradiction
  | whileNZ r p hp =>
    suffices aux : ∀ n f i rs m k s t,
        evalWhileB R r (evalRAMB R B p) n f i rs m = some (k,s,t) →
        evalWhileB R r (evalRAMB R B p) (n+d) (f+d) i rs m = some (k+d,s,t) by
      intro f i rs m k s t h
      rw [evalRAMB, Nat.add_right_comm]
      exact aux (f+1) f i rs m k s t h
    intro n
    induction n with
    | zero => simp [evalWhileB]
    | succ n ih =>
      intro f i rs m k s t h
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        rw [Nat.succ_add,Nat.succ_add,evalWhileB]
        rw [evalWhileB] at h
        split at h
        · rename_i hz
          rw [if_pos hz]
          cases h
          rfl
        · rename_i hn
          rw [if_neg hn]
          split at h
          · rename_i j u w e
            rw [hp _ _ _ _ _ _ _ e,Nat.succ_add]
            exact ih _ _ _ _ _ _ _ h
          · contradiction


private theorem padBudget80 {R B f F k : ℕ} {p : RAMProg} {i m t : List Bool} {rs s : List ℕ}
    (h : evalRAMB R B p f i rs m = some (k,s,t)) (hf : f ≤ F) :
    evalRAMB R B p F i rs m = some (k + (F-f),s,t) := by
  simpa only [Nat.add_sub_of_le hf] using padFuel80 R B p (F-f) f i rs m k s t h


/-- Compose independent runs, carrying any unused budget into the second run. -/
private theorem seqFuel80 {R B f g k j : ℕ} {p q : RAMProg} {i m t u : List Bool} {rs s v : List ℕ}
    (h : evalRAMB R B p f i rs m = some (k,s,t))
    (h₂ : evalRAMB R B q g i s t = some (j,v,u)) :
    evalRAMB R B (.seq p q) (f+g) i rs m = some (j+k,v,u) := by
  rw [evalRAMB, padFuel80 R B p g _ _ _ _ _ _ _ h, Nat.add_comm k g]
  exact padFuel80 R B q k _ _ _ _ _ _ _ h₂

end Erdos78CZ16
namespace Erdos78CZ16

variable {X Y P D S T : Type}
    (W : P → X → T) (Q : T → P × D → S) (V : S → X → T) (G : T → Y → P × D)
    (x : X) (y : Y) {N : ℕ} (adv : Fin N → Bool) (start : P × D)

def prefix76 (l : ℕ) (hl : l ≤ N) :=
  cglIter2 W Q V G x y (fun j : Fin l => adv ⟨j.val,lt_of_lt_of_le j.isLt hl⟩) start

theorem prefix76_step (l : ℕ) (hl : l < N) :
    prefix76 W Q V G x y adv start (l+1) hl =
    cglFullStep2 W Q V G x y (adv ⟨l,hl⟩) (prefix76 W Q V G x y adv start l hl.le) := by
  rw [prefix76,cglIter2]; rfl

def read76 : RAMProg :=
  .seq (progReadMem 62 60) (.seq (progAdd 60 60 3) (progSub 61 61 3))

theorem read76_spec (R B a n : ℕ) (s : List ℕ) (i m : List Bool)
    (hR : 62 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (one : s.getD 3 0 = 1) (ptr : s.getD 60 0 = a) (cnt : s.getD 61 0 = n+1)
    (ha : a+1 ≤ B) :
    ∃ t, evalRAMB R B read76 3 i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 60 0 = a+1 ∧ t.getD 61 0 = n ∧
      t.getD 62 0 = (if m.getD a false then 1 else 0) ∧
      ∀ j, j < 60 ∨ 62 < j → t.getD j 0 = s.getD j 0 := by
  have hn : n+1 ≤ B := cnt ▸ (hr ⟨61,by omega⟩ : s.getD 61 0 ≤ B)
  have e := evalRAMB_readMem (d:=62) (a:=60) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) hr
  rw [ptr] at e
  let v := if m.getD a false then 1 else 0
  have b := regsBound_set hr 62 v (by unfold v; split <;> omega)
  have e2 := evalRAMB_add (d:=60) (a:=60) (b:=3) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) b
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),ptr,one] at e2
  have b2 := regsBound_set b 60 (a+1) ha
  have e3 := evalRAMB_sub (d:=61) (a:=61) (b:=3) (i:=i) (m:=m) (f:=0)
    (by omega) (by omega) (by omega) b2
  rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),
      getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),cnt,one,Nat.add_sub_cancel] at e3
  refine ⟨_,seqFuel80 e (seqFuel80 e2 e3),by simp [hl],regsBound_set b2 _ _ (by omega),?_,?_,?_,?_⟩
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_eq_of_lt _ _ _ (by simp [hl]; omega)]
  · exact getD_set_eq_of_lt _ _ _ (by simp [hl]; omega)
  · rw [getD_set_ne_of_ne _ _ _ _ (by decide),getD_set_ne_of_ne _ _ _ _ (by decide),
      getD_set_eq_of_lt _ _ _ (by omega)]
  · intro j hj
    rw [getD_set_ne_of_ne _ _ _ _ (by omega),getD_set_ne_of_ne _ _ _ _ (by omega),
      getD_set_ne_of_ne _ _ _ _ (by omega)]

#print axioms prefix76_step
#print axioms read76_spec
end Erdos78CZ16

namespace Erdos78CZ16

def iter77 (step : RAMProg) := RAMProg.whileNZ 61 (.seq read76 step)

theorem iter77_spec {X Y P D S T : Type}
    (W : P → X → T) (Q : T → P × D → S) (V : S → X → T) (G : T → Y → P × D)
    (x : X) (y : Y) {N : ℕ} (adv : Fin N → Bool) (start : P × D)
    (R B a F f : ℕ) (step : RAMProg) (i : List Bool)
    (State : P × D → List ℕ → List Bool → Prop)
    (stable : ∀ z s m (t : List ℕ), State z s m → (∀ j, j < 60 ∨ 62 < j → t.getD j 0 = s.getD j 0) →
      State z t m)
    (run : ∀ (l : Fin N) z (s : List ℕ) (m : List Bool),
      State z s m → s.length = R+1 → RegsBound R B s → s.getD 3 0 = 1 →
      s.getD 60 0 = a+l.val+1 → s.getD 61 0 = N-(l.val+1) →
      s.getD 62 0 = (if adv l then 1 else 0) →
      ∃ g t u, evalRAMB R B step F i s m = some (g,t,u) ∧
        State (cglFullStep2 W Q V G x y (adv l) z) t u ∧ t.length = R+1 ∧ RegsBound R B t ∧
        t.getD 3 0 = 1 ∧ t.getD 60 0 = a+l.val+1 ∧ t.getD 61 0 = N-(l.val+1) ∧
        ∀ j : Fin N, l < j → u.getD (a+j.val) false = m.getD (a+j.val) false)
    (s : List ℕ) (m : List Bool) (hR : 62 ≤ R) (ha : a+N ≤ B) (hf : (F+5)*N+1 ≤ f)
    (hl : s.length = R+1) (hr : RegsBound R B s) (h3 : s.getD 3 0 = 1)
    (ptr : s.getD 60 0 = a) (cnt : s.getD 61 0 = N)
    (init : State start s m) (bits : ∀ j : Fin N, m.getD (a+j.val) false = adv j) :
    ∃ g t u, evalRAMB R B (iter77 step) f i s m = some (g,t,u) ∧
      State (cglIter2 W Q V G x y adv start) t u ∧ t.length = R+1 ∧ RegsBound R B t ∧
      t.getD 3 0 = 1 ∧ t.getD 60 0 = a+N ∧ t.getD 61 0 = 0 := by
  let I := fun (q g : ℕ) (r : List ℕ) (u : List Bool) =>
    q ≤ N ∧ (F+5)*q+1 ≤ g ∧
    State (prefix76 W Q V G x y adv start (N-q) (Nat.sub_le _ _)) r u ∧
    r.length = R+1 ∧ RegsBound R B r ∧ r.getD 3 0 = 1 ∧
    r.getD 60 0 = a+(N-q) ∧ r.getD 61 0 = q ∧
    ∀ j : Fin N, N-q ≤ j.val → u.getD (a+j.val) false = adv j
  have h0 : I N f s m := by
    refine ⟨le_rfl,hf,?_,hl,hr,h3,by simpa using ptr,cnt,fun j _ => bits j⟩
    have base (l : ℕ) (hl0 : l ≤ N) (h : l = 0) :
        State (prefix76 W Q V G x y adv start l hl0) s m := by
      subst l
      exact init
    exact base _ _ (Nat.sub_self N)
  suffices he : ∃ g t u, evalRAMB R B (iter77 step) f i s m = some (g,t,u) ∧ I 0 (g+1) t u by
    obtain ⟨g,t,u,e,_,_,st,l,b,o,p,c,_⟩ := he
    exact ⟨g,t,u,e,st,l,b,o,p,c⟩
  refine evalRAMB_whileNZ_bounded R B 61 _ i I ?_ ?_ N f s m h0
  · rintro g r u ⟨_,hg,_,_,_,_,_,c,_⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 61 < R+1)],by omega⟩
  · rintro q g r u ⟨hq,hg,st,l,b,o,p,c,hbits⟩
    rw [Nat.mul_succ] at hg
    let j : Fin N := ⟨N-(q+1),by omega⟩
    have hj : j.val = N-(q+1) := rfl
    obtain ⟨v,e,lv,bv,pv,cv,bit,keep⟩ := read76_spec R B (a+j.val) q r i u hR l b o p c (by omega)
    rw [hbits j le_rfl] at bit
    obtain ⟨k,w,y,e2,sw,lw,bw,ow,pw,cw,frame⟩ := run j _ v u (stable _ r u v st keep)
      lv bv ((keep 3 (by omega)).trans o) pv (by omega) bit
    have ev := padBudget80 (seqFuel80 e e2) (show 3+F ≤ g-1 by omega)
    let rem := k+0+(g-1-(3+F))
    refine ⟨by rw [Nat.mod_eq_of_lt (by omega : 61 < R+1),c]; omega,by omega,rem-1,w,y,
      by rw [show rem-1+1 = rem by unfold rem; omega]; exact ev,by omega,by unfold rem; omega,
      ?_,lw,bw,ow,by omega,by omega,?_⟩
    · have eq : N-q = j.val+1 := by omega
      simp only [eq,prefix76_step]
      exact sw
    · intro z hz
      rw [frame z (show j.val < z.val by omega),hbits z (by omega)]

#print axioms iter77_spec
end Erdos78CZ16

namespace Erdos78CZ16

def flip78 (fast slow : RAMProg) : RAMProg :=
  .ite0 62 (.seq fast slow) (.seq slow fast)

theorem flip78_spec {X Y P D S T : Type}
    (W : P → X → T) (Q : T → P × D → S) (V : S → X → T) (G : T → Y → P × D)
    (x : X) (y : Y) (R B F H : ℕ) (i : List Bool) (fast slow : RAMProg)
    (Inv : P × D → List ℕ → List Bool → Prop)
    (quick : ∀ z s m, Inv z s m →
      ∃ k t u, evalRAMB R B fast F i s m = some (k,t,u) ∧ Inv (G (W z.1 x) y) t u)
    (full : ∀ z s m, Inv z s m →
      ∃ k t u, evalRAMB R B slow H i s m = some (k,t,u) ∧ Inv (G (V (Q (W z.1 x) z) x) y) t u)
    (hR : 62 ≤ R) (z : P × D) (s : List ℕ) (m : List Bool) (b : Bool)
    (init : Inv z s m) (hb : s.getD 62 0 = if b then 1 else 0) :
    ∃ k t u, evalRAMB R B (flip78 fast slow) (F+H+2) i s m = some (k,t,u) ∧
      Inv (cglFullStep2 W Q V G x y b z) t u := by
  unfold flip78
  cases b with
  | false =>
    obtain ⟨p,v,w,e,h⟩ := quick _ _ _ init
    obtain ⟨q,t,u,e2,ans⟩ := full _ _ _ h
    have run := padFuel80 R B _ 1 _ _ _ _ _ _ _ (seqFuel80 e e2)
    exact ⟨_,t,u,evalRAMB_ite0_zero (by rw [Nat.mod_eq_of_lt (by omega : 62 < R+1)]; exact hb) run,ans⟩
  | true =>
    obtain ⟨p,v,w,e,h⟩ := full _ _ _ init
    obtain ⟨q,t,u,e2,ans⟩ := quick _ _ _ h
    have run := padFuel80 R B _ 1 _ _ _ _ _ _ _ (seqFuel80 e e2)
    rw [Nat.add_comm H F] at run
    refine ⟨_,t,u,evalRAMB_ite0_nz ?_ run,ans⟩
    rw [Nat.mod_eq_of_lt (by omega : 62 < R+1),hb]
    decide

#print axioms flip78_spec
end Erdos78CZ16

namespace Erdos78CZ16

def ctrl79 {Z : Type} {N : ℕ} (State : Z → List ℕ → List Bool → Prop)
    (R B a : ℕ) (l : Fin N) (z : Z) (s : List ℕ) (m : List Bool) :=
  State z s m ∧ s.length = R+1 ∧ RegsBound R B s ∧ s.getD 3 0 = 1 ∧
  s.getD 60 0 = a+l.val+1 ∧ s.getD 61 0 = N-(l.val+1)

theorem advice79 {X Y P D S T : Type}
    (W : P → X → T) (Q : T → P × D → S) (V : S → X → T) (G : T → Y → P × D)
    (x : X) (y : Y) {N : ℕ} (adv : Fin N → Bool) (start : P × D)
    (R B a F H f : ℕ) (fast slow : RAMProg) (i : List Bool)
    (State : P × D → List ℕ → List Bool → Prop)
    (stable : ∀ z s m (t : List ℕ), State z s m → (∀ j, j < 60 ∨ 62 < j → t.getD j 0 = s.getD j 0) →
      State z t m)
    (pres : ∀ z s m, State z s m → ∀ j : Fin N, m.getD (a+j.val) false = adv j)
    (quick : ∀ (l : Fin N) z s m, ctrl79 State R B a l z s m →
      ∃ k t u, evalRAMB R B fast F i s m = some (k,t,u) ∧
        ctrl79 State R B a l (G (W z.1 x) y) t u)
    (full : ∀ (l : Fin N) z s m, ctrl79 State R B a l z s m →
      ∃ k t u, evalRAMB R B slow H i s m = some (k,t,u) ∧
        ctrl79 State R B a l (G (V (Q (W z.1 x) z) x) y) t u)
    (s : List ℕ) (m : List Bool) (hR : 62 ≤ R) (ha : a+N ≤ B) (hf : (F+H+7)*N+1 ≤ f)
    (hl : s.length = R+1) (hr : RegsBound R B s) (h3 : s.getD 3 0 = 1)
    (ptr : s.getD 60 0 = a) (cnt : s.getD 61 0 = N)
    (init : State start s m) :
    ∃ g t u, evalRAMB R B (iter77 (flip78 fast slow)) f i s m = some (g,t,u) ∧
      State (cglIter2 W Q V G x y adv start) t u ∧ t.length = R+1 ∧ RegsBound R B t ∧
      t.getD 3 0 = 1 ∧ t.getD 60 0 = a+N ∧ t.getD 61 0 = 0 := by
  refine iter77_spec W Q V G x y adv start R B a (F+H+2) f (flip78 fast slow) i
    State stable ?_ s m hR ha hf hl hr h3 ptr cnt init (pres _ _ _ init)
  intro l z v u st len reg one p q flag
  obtain ⟨k,t,w,e,st1,lt1,br,ot,pt,qt⟩ :=
    flip78_spec W Q V G x y R B F H i fast slow (ctrl79 State R B a l)
      (quick l) (full l) hR z v u (adv l) ⟨st,len,reg,one,p,q⟩ flag
  exact ⟨k,t,w,e,st1,lt1,br,ot,pt,qt,fun j _ => (pres _ _ _ st1 j).trans (pres _ _ _ st j).symm⟩

#print axioms advice79
end Erdos78CZ16

end

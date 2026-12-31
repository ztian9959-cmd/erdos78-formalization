module

public import Mod2y111_Join

@[expose] public section

/-! Syntactic preservation of outer loop registers, and the prefix below the row. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

def protected113 (j : ℕ) := j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 14 ∨ j = 15 ∨ j = 16

def safe113 : RAMProg → Bool
  | .skip => true
  | .op o d a _ _ => o == 8 || (d ≤ 236 && ((d == 3 && o == 0 && a == 1) ||
      (d != 1 && d != 2 && d != 3 && d != 4 && d != 14 && d != 15 && d != 16)))
  | .seq p q | .ite0 _ p q => safe113 p && safe113 q
  | .whileNZ _ p => safe113 p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem joinSafe113 : safe113 join111 = true := by decide +kernel

theorem safeRun113 {R B j : ℕ} (hr : 236 ≤ R) (hj : protected113 j) (p : RAMProg)
    (ok : safe113 p = true) :
    ∀ f i s m g t u, evalRAMB R B p f i s m = some (g,t,u) →
      (j = 3 → s.getD j 0 = 1) → t.getD j 0 = s.getD j 0 := by
  unfold protected113 at hj
  induction p with
  | skip =>
    intro f i s m g t u h _
    simp [evalRAMB] at h
    simp [h]
  | op o d a b ho =>
    intro f i s m g t u h h3
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [evalRAMB] at h
      split at h
      · have ht := (Option.some.inj h)
        have et := congrArg (fun v : ℕ × List ℕ × List Bool => v.2.1) ht
        change (evalOpExt R o d a b i s m).1 = t at et
        rw [← et]
        simp only [safe113,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          beq_iff_eq,bne_iff_ne] at ok
        rcases ok with rfl|⟨hd,hcase⟩
        · rfl
        have md := Nat.mod_eq_of_lt (show d < R+1 by omega)
        rcases hcase with ⟨⟨rfl,rfl⟩,rfl⟩|ns
        · simp only [evalOpExt,md]
          by_cases he : j = 3
          · subst j
            by_cases hl : 3 < s.length
            · rw [getD_set_eq_of_lt _ _ _ hl,h3 rfl]
            · rw [List.set_eq_of_length_le (by omega)]
          · exact getD_set_ne_of_ne _ _ _ _ (Ne.symm he)
        · have ne : d ≠ j := by omega
          unfold evalOpExt
          simp only [md]
          split <;> first | rfl | exact getD_set_ne_of_ne _ _ _ _ ne
      · contradiction
  | seq p q ip iq =>
    simp only [safe113,Bool.and_eq_true] at ok
    intro f i s m g t u h h3
    rw [evalRAMB] at h
    cases e : evalRAMB R B p f i s m with
    | none => simp [e] at h
    | some v =>
      obtain ⟨l,r,w⟩ := v
      rw [e] at h
      have a := ip ok.1 _ _ _ _ _ _ _ e h3
      exact (iq ok.2 l i r w g t u h (fun he => a.trans (h3 he))).trans a
  | ite0 r p q ip iq =>
    simp only [safe113,Bool.and_eq_true] at ok
    intro f i s m g t u h h3
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [evalRAMB] at h
      split at h
      · exact ip ok.1 _ _ _ _ _ _ _ h h3
      · split at h
        · rename_i l v w e
          cases h
          exact iq ok.2 _ _ _ _ _ _ _ e h3
        · contradiction
  | whileNZ r p ip =>
    intro f i s m g t u h h3
    rw [evalRAMB] at h
    generalize f+1 = n at h
    induction n generalizing f s m with
    | zero => simp [evalWhileB] at h
    | succ n ih =>
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        rw [evalWhileB] at h
        split at h
        · cases h; rfl
        · split at h
          · rename_i l v w e
            have a := ip ok _ _ _ _ _ _ _ e h3
            exact (ih l v w (fun he => a.trans (h3 he)) h).trans a
          · contradiction

#print axioms safeRun113

private theorem prefix95
    (R B i_idx f : ℕ)
    (hR : 62 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (x_base y_base adv_base scr : ℕ)
    (hdisj_aw : adv_base + outerN (i_idx + 8) / 256 ≤ scr ∨ scr + 8 * 3 ^ (i_idx + 1) ≤ adv_base)
    (hdisj_ax : adv_base + outerN (i_idx + 8) / 256 ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ adv_base)
    (hdisj_ay : adv_base + outerN (i_idx + 8) / 256 ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ adv_base)
    (hdisj_wx : scr + 8 * 3 ^ (i_idx + 1) ≤ x_base ∨
      x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ scr)
    (hdisj_wy : scr + 8 * 3 ^ (i_idx + 1) ≤ y_base ∨
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ scr)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R + 1) (hB : RegsBound R B rs)
    (hB_all : x_base + wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)) ≤ B ∧
      y_base + (outerN (i_idx + 8)) ^ 40 ≤ B ∧
      adv_base + outerN (i_idx + 8) / 256 ≤ B ∧
      scr + 8 * 3 ^ (i_idx + 1) ≤ B ∧ 2 ≤ B)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = x_base ∧ rs.getD 19 0 = y_base ∧
      rs.getD 38 0 = scr ∧ rs.getD 39 0 = adv_base ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_x : MemBits m x_base (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m y_base ((outerN (i_idx + 8)) ^ 40) y.val)
    (hf : pointAdviceFuel (3 ^ i_idx) (3 ^ (i_idx + 1))
      ((wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)))
      ((outerN (i_idx + 8)) ^ 40) (outerN (i_idx + 8) / 256) ≤ f)
    (hk : 46 ≤ i_idx+8) {Z J K A : ℕ}
    (lay : Layout89 R B (i_idx+8) x_base y_base Z J K A rs)
    (wc : Fits88 R B rs 192 (7*(i_idx+8)) (wx89 (i_idx+8)) (ws89 (i_idx+8)) y_base x_base J A)
    (ha : adv_base + outerN (i_idx+8)/256 ≤ Z) :
    ∃ g t u, evalRAMB R B row95 ((f+2)+cost94 (i_idx+8) (outerN (i_idx+8)/256))
      inp rs m = some (g,t,u) ∧ t.length = R+1 ∧ RegsBound R B t ∧
      u.getD J false = explicitRow i_idx hk x y ∧
      ∀ j, j < adv_base → j < scr → j < Z → u.getD j false = m.getD j false := by
  obtain ⟨_,s,v,e,l,b,o,ptr,cnt,keep,bits,out⟩ :=
    start83_spec R B i_idx f hR x y x_base y_base adv_base scr hdisj_aw hdisj_ax hdisj_ay
      hdisj_wx hdisj_wy inp rs m hlen hB hB_all hr_in hm_x hm_y hf
  have high : ∀ j, 62 < j → s.getD j 0 = rs.getD j 0 := fun j hj => keep j (by omega)
  have st : Stable88 R B s s :=
    ⟨l,b,o,(keep 21 (by decide)).trans hr_in.2.1,(keep 28 (by decide)).trans hr_in.2.2.1,fun _ _ => rfl⟩
  have mx : MemBits v x_base (wx89 (i_idx+8)) x.val := by
    intro j hj
    unfold wx89 at hj
    rw [out _ (by omega) (by omega),hm_x j hj]
  have my : MemBits v y_base (wy89 (i_idx+8)) y.val := by
    intro j hj
    unfold wy89 at hj
    rw [out _ (by omega) (by omega),hm_y j hj]
  obtain ⟨_,t,u,e2,len,bd,w,pre⟩ :=
    core94_spec (i_idx+8) hk (advice82 i_idx x y) s inp v x y (lay.rebase91 high)
      st (wc.rebase91 high) mx my ha hB_all.2.2.1 ptr cnt bits
  refine ⟨_,t,u,seq50 e e2,len,bd,?_,fun j hj hs hz => (pre j hz).trans (out j (.inl hj) (.inl hs))⟩
  have pos : 0 < ws89 (i_idx+8) := by
    unfold ws89 seedWidth designSize outerN
    positivity
  exact (w 0 pos).trans (row82 i_idx hk x y).symm

private theorem prefix100 (R B i_idx : ℕ) (hR : 236 ≤ R)
    (x : Fin (2 ^ (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8)))))
    (y : Fin (2 ^ ((outerN (i_idx + 8)) ^ 40)))
    (X Y D Z J K A : ℕ) (hk : 46 ≤ i_idx+8)
    (xy : X+wx89 (i_idx+8) ≤ Y) (yd : Y+wy89 (i_idx+8) ≤ D)
    (dz : D+outerN (i_idx+8)/256 ≤ Z)
    (hj : Z+wq89 (i_idx+8) = J) (ht : J+ws89 (i_idx+8) = K) (ha : K+ws89 (i_idx+8) = A)
    (cap : A + 84*(2*wideField (i_idx+8))^3 ≤ B)
    (inp : List Bool) (rs : List ℕ) (m : List Bool)
    (hlen : rs.length = R+1) (hB : RegsBound R B rs)
    (p : params97 rs (i_idx+8) X Y Z J K A)
    (hx : wx89 (i_idx+8) ≤ inp.length) (hy : wy89 (i_idx+8) ≤ inp.length)
    (hr_in : rs.getD 3 0 = 1 ∧ rs.getD 21 0 = 2 ∧ rs.getD 28 0 = 0 ∧
      rs.getD 18 0 = X ∧ rs.getD 19 0 = Y ∧
      rs.getD 38 0 = Z ∧ rs.getD 39 0 = D ∧
      rs.getD 40 0 = 3 ^ i_idx ∧ rs.getD 41 0 = 3 ^ (i_idx + 1) ∧
      rs.getD 42 0 = (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) / (2 * 3 ^ (i_idx + 1)) ∧
      rs.getD 43 0 = (outerN (i_idx + 8)) ^ 40 ∧ rs.getD 44 0 = outerN (i_idx + 8) / 256)
    (hm_x : MemBits m X (wideField (i_idx + 8) * 2 ^ (outerDx (i_idx + 8))) x.val)
    (hm_y : MemBits m Y ((outerN (i_idx + 8)) ^ 40) y.val)
    : ∃ g t u, evalRAMB R B run100 (clock100.eval inp.length) inp rs m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ u.getD J false = explicitRow i_idx hk x y ∧
      (∀ j < X, u.getD j false = m.getD j false) := by
  obtain ⟨s,e,l,b,keep,w,q,v,g,i⟩ := config97 rs inp m hR hlen hB hr_in.2.2.1 p
  obtain ⟨room,size⟩ := capacity98 _ _ _ cap
  obtain ⟨lay,wc⟩ := layout96 hk s hR (by omega) (by omega) hj ht ha room size w q v g i
  have hs : 8*3^(i_idx+1) ≤ wq89 (i_idx+8) := by
    apply le_trans _ (Nat.le_self_pow (by decide : 32 ≠ 0) (outerN (i_idx+8)))
    unfold outerN
    rw [pow_add,pow_add]
    omega
  have bz : 66 ≤ B := (le_max_left _ _).trans size
  have budget := rowFuel99 i_idx inp.length hk hx hy
  obtain ⟨_,t,u,ev,len,bd,out,pre⟩ := prefix95 R B i_idx _ (by omega) x y X Y D Z
    (.inl dz) (.inr (by unfold wx89 wy89 at *; omega)) (.inr yd)
    (.inr (by unfold wx89 wy89 at *; omega)) (.inr (by unfold wy89 at *; omega))
    inp s m l b (by unfold wx89 wy89 at *; omega)
    (by
      rw [keep 3 (by decide),keep 21 (by decide),keep 28 (by decide),
        keep 18 (by decide),keep 19 (by decide),keep 38 (by decide),keep 39 (by decide),
        keep 40 (by decide),keep 41 (by decide),keep 42 (by decide),keep 43 (by decide),
        keep 44 (by decide)]
      exact hr_in) hm_x hm_y le_rfl hk lay wc dz
  refine ⟨_,t,u,seqBudget50 e ev ?_,len,bd,out,fun j hj => pre j (by omega) (by omega) (by omega)⟩
  rw [clock100,eval_add,eval_ofNat]
  exact Nat.add_le_add_left budget 70

private theorem prefix104 (R B a X : ℕ) (s : List ℕ) (inp m : List Bool)
    (x : Fin (2^wx89 (a+8))) (y : Fin (2^wy89 (a+8)))
    (r : 236 ≤ R) (l : s.length = R+1) (b : RegsBound R B s)
    (hk : 46 ≤ a+8) (hx : wx89 (a+8) ≤ inp.length) (hy : wy89 (a+8) ≤ inp.length)
    (cap : X+7*inp.length ≤ B) (seed : seed102 s a X)
    (mx : MemBits m X (wx89 (a+8)) x.val)
    (my : MemBits m (X+wx89 (a+8)) (wy89 (a+8)) y.val) :
    let k := a+8
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∃ g t u, evalRAMB R B packed104 (time104.eval inp.length) inp s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ u.getD J false = explicitRow a hk x y ∧
      (∀ j < X, u.getD j false = m.getD j false) := by
  intro k J
  obtain ⟨v,e,lv,bv,p,h⟩ := setup102_spec R B a X inp.length s inp m r l b hk hx hy cap seed
  have size := (geometry101 k inp.length X hk hx hy).trans cap
  obtain ⟨_,t,u,ev,lt,bt,out,pre⟩ := prefix100 R B a r x y X _ _ _ J _ _ hk
    le_rfl le_rfl le_rfl rfl rfl rfl size inp v m lv bv p hx hy h mx my
  rw [time104,eval_add,eval_ofNat]
  exact ⟨_,t,u,seq50 e ev,lt,bt,out,pre⟩

private theorem prefix108 (R N u v X : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (hl : s.length = R+1) :
    let a := scaleK N - 8
    let k := a+8
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^wy89 k)),
      X ≤ i.length → RegsBound R B s → input107 s a X →
      MemBits m X (wx89 k) x.val → MemBits m (X+wx89 k) (wy89 k) y.val →
      ∃ g t w, evalRAMB R B query108 (time108.eval i.length) i s m = some (g,t,w) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        w.getD J false = explicitRow a (scale106 N hm).1 x y ∧
      (∀ j < X, w.getD j false = m.getD j false) := by
  intro a k i B J x y base b seed mx my
  obtain ⟨hk,_,width⟩ := scale106 N hm
  obtain ⟨hx,hy⟩ := width u v
  have cap : X+7*i.length ≤ B := by
    simp only [B,space108,eval_mul,eval_ofNat,eval_X]
    omega
  obtain ⟨_,q,e,l,bq,ready⟩ := banks107_spec a X s i m hr hl b hk hx hy cap seed
  obtain ⟨_,t,w,run,lt,bt,out,pre⟩ :=
    prefix104 R B a X q i m x y hr l bq hk hx hy cap ready mx my
  rw [time108,eval_add,eval_add,eval_mul,eval_ofNat,eval_ofNat]
  exact ⟨_,t,w,seq50 e run,lt,bt,out,pre⟩

theorem prefix111 (R N u v X : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (hl : s.length = R+1) :
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := X+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k)))
      (r : Fin (size57 k)),
      X ≤ i.length → RegsBound R B s →
      s.getD 3 0 = 1 → s.getD 14 0 = r.val → s.getD 18 0 = wx89 k →
      s.getD 19 0 = X → s.getD 20 0 = x.val → s.getD 21 0 = 2 →
      s.getD 23 0 = X → s.getD 24 0 = Nat.clog 2 (size57 k) →
      (s.getD 40 0 = 3^a ∧ s.getD 41 0 = 3^(a+1) ∧ s.getD 43 0 = wy89 k ∧
       s.getD 54 0 = 3^(7*k) ∧ s.getD 66 0 = 3^k ∧ s.getD 70 0 = wq89 k ∧ s.getD 72 0 = wx89 k) →
      MemBits m (X+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val →
      ∃ g t w, evalRAMB R B join111 (time111.eval i.length) i s m = some (g,t,w) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        w.getD J false = explicitRow a (scale106 N hm).1 x (rowArg57 k hk y r) ∧
      (∀ j < X, w.getD j false = m.getD j false) := by
  intro a k hk i B J x y r base b one idx cnt ptr src two xx width regs lo
  have hx : wx89 k ≤ i.length := ((scale106 N hm).2.2 u v).1
  have hy : wy89 k ≤ i.length := ((scale106 N hm).2.2 u v).2
  have hw : Nat.clog 2 (size57 k) ≤ wy89 k := width57 k hk
  have eq : B = 8*i.length := by simp [B,space108]
  have pos : 0 < wy89 k := by unfold wy89 outerN; positivity
  obtain ⟨_,t,w,e,l,bt,keep,mx,my,frame⟩ := blocks110_spec k X hk x y r i m s
    (by omega) hl b one idx cnt ptr src two width regs.2.2.1 (by omega) lo
  obtain ⟨q,f,lq,bq,ready⟩ := restore111_spec (a:=a) (X:=X) t i w hr l bt (by omega)
    ((keep 3 (by decide)).trans one) ((keep 23 (by decide)).trans xx)
    (by simp (disch := decide) only [keep]; exact regs)
  obtain ⟨_,z,n,g,lz,bz,out,pre⟩ := prefix108 R N u v X q w hm hr lq x
    (rowArg57 k hk y r) base bq ready mx my
  rw [time111,eval_add,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
  refine ⟨_,z,n,seqBudget50 e (seq50 f g) ?_,lz,bz,out,fun j hj => (pre j hj).trans (frame j (.inl hj))⟩
  change _ + (3 + time108.eval i.length) ≤ _
  omega

theorem control113 {R B f g : ℕ} {i m u : List Bool} {s t : List ℕ}
    (hr : 236 ≤ R) (one : s.getD 3 0 = 1)
    (e : evalRAMB R B join111 f i s m = some (g,t,u)) :
    ∀ j, protected113 j → t.getD j 0 = s.getD j 0 := by
  intro j hj
  exact safeRun113 hr hj join111 joinSafe113 _ _ _ _ _ _ _ e (fun he => he.symm ▸ one)

#print axioms control113
#print axioms prefix111
end Erdos78CZ16

end

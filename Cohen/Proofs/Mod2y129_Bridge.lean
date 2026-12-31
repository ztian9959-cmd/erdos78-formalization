module

public import Mod2y128_Frontend

@[expose] public section

/-! Transport row evaluation across equal-length encodings and preserve a persistent register bank. -/
namespace Erdos78CZ16
open BitstringEncoding Polynomial

def local129 : RAMProg → Bool
  | .skip => true
  | .op o d _ _ _ => o == 8 || (o < 8 && d ≤ 236)
  | .seq p q | .ite0 _ p q => local129 p && local129 q
  | .whileNZ _ p => local129 p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem readoutLocal129 : local129 readout115 = true := by decide +kernel

theorem transport129 {R B : ℕ} (hr : 236 ≤ R) (p : RAMProg) (ok : local129 p = true)
    (i i' : List Bool) :
    ∀ f s m g t u, evalRAMB R B p f i s m = some (g,t,u) →
      evalRAMB R B p f i' s m = some (g,t,u) ∧
      ∀ j, 236 < j → t.getD j 0 = s.getD j 0 := by
  induction p with
  | skip =>
    intro f s m g t u h
    rw [evalRAMB] at h ⊢
    cases h
    exact ⟨rfl,fun _ _ => rfl⟩
  | op o d a b ho =>
    intro f s m g t u h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [evalRAMB] at h ⊢
      split at h
      · rename_i bound
        rw [if_pos bound]
        simp only [local129,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        cases h
        rcases ok with rfl|⟨lt,hd⟩
        · exact ⟨rfl,fun _ _ => rfl⟩
        have md := Nat.mod_eq_of_lt (show d < R+1 by omega)
        constructor
        · interval_cases o <;> rfl
        · intro j hj
          have ne : d ≠ j := by omega
          interval_cases o <;> simp only [evalOpExt,md] <;> exact getD_set_ne_of_ne _ _ _ _ ne
      · contradiction
  | seq p q ip iq =>
    simp only [local129,Bool.and_eq_true] at ok
    intro f s m g t u h
    rw [evalRAMB] at h ⊢
    cases e : evalRAMB R B p f i s m with
    | none => simp [e] at h
    | some v =>
      obtain ⟨l,r,w⟩ := v
      rw [e] at h
      obtain ⟨ep,kp⟩ := ip ok.1 _ _ _ _ _ _ e
      obtain ⟨eq,kq⟩ := iq ok.2 l r w g t u h
      rw [ep]
      exact ⟨eq,fun j hj => (kq j hj).trans (kp j hj)⟩
  | ite0 r p q ip iq =>
    simp only [local129,Bool.and_eq_true] at ok
    intro f s m g t u h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      rw [evalRAMB] at h ⊢
      split at h
      · rename_i hz
        rw [if_pos hz]
        exact ip ok.1 _ _ _ _ _ _ h
      · rename_i nz
        rw [if_neg nz]
        split at h
        · rename_i l v w e
          cases h
          obtain ⟨eq,kq⟩ := iq ok.2 _ _ _ _ _ _ e
          rw [eq]
          exact ⟨rfl,kq⟩
        · contradiction
  | whileNZ r p ip =>
    intro f s m g t u h
    rw [evalRAMB] at h ⊢
    generalize f+1 = n at h ⊢
    induction n generalizing f s m with
    | zero => simp [evalWhileB] at h
    | succ n ih =>
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        rw [evalWhileB] at h ⊢
        split at h
        · rename_i hz
          rw [if_pos hz]
          cases h
          exact ⟨rfl,fun _ _ => rfl⟩
        · rename_i nz
          rw [if_neg nz]
          split at h
          · rename_i l v w e
            obtain ⟨ep,kp⟩ := ip ok _ _ _ _ _ _ e
            obtain ⟨er,kr⟩ := ih l v w h
            rw [ep]
            exact ⟨er,fun j hj => (kr j hj).trans (kp j hj)⟩
          · contradiction

#print axioms transport129
#print axioms readoutLocal129

def bank129 (Q : (ℕ → ℕ) → Prop) (s : List ℕ) := Q (fun j => s.getD (237+j) 0)

theorem bank129_keep {Q : (ℕ → ℕ) → Prop} {s t : List ℕ} (h : bank129 Q s)
    (keep : ∀ j, 236 < j → t.getD j 0 = s.getD j 0) : bank129 Q t := by
  unfold bank129 at *
  rwa [show (fun j => t.getD (237+j) 0) = (fun j => s.getD (237+j) 0) from
    funext fun j => keep _ (by omega)]

def rowPrep129 (R N a : ℕ) (hk : 210 ≤ a+8) (i : List Bool)
    (prep : RAMProg) (P : Polynomial ℕ) (Q : (ℕ → ℕ) → Prop)
    (x : Fin (2^wx89 (a+8)))
    (y : Fin (2^guvInputBits (fullNMin (a+8)) (wy89 (a+8)) (fullE (a+8)))) : Prop :=
    let k := a+8
    let B := space108.eval i.length
    let J := N+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (r : Fin (size57 k)) (t : List ℕ) (n : List Bool),
      bank129 Q t → outer117 R k t → RegsBound R B t → t.getD 14 0 = r.val → t.getD 3 0 = 1 →
      ∃ f q z, evalRAMB R B prep (P.eval i.length) i t n = some (f,q,z) ∧
        bank129 Q q ∧ outer117 R k q ∧ RegsBound R B q ∧ q.getD 16 0 = J ∧
        q.getD 3 0 = 1 ∧ q.getD 14 0 = r.val ∧ q.getD 18 0 = wx89 k ∧
        q.getD 19 0 = N ∧ q.getD 20 0 = x.val ∧ q.getD 21 0 = 2 ∧
        q.getD 23 0 = N ∧ q.getD 24 0 = Nat.clog 2 (size57 k) ∧
        (q.getD 40 0 = 3^a ∧ q.getD 41 0 = 3^(a+1) ∧ q.getD 43 0 = wy89 k ∧
          q.getD 54 0 = 3^(7*k) ∧ q.getD 66 0 = 3^k ∧ q.getD 70 0 = wq89 k ∧ q.getD 72 0 = wx89 k) ∧
        MemBits z (N+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
        ∀ j < N, z.getD j false = n.getD j false

theorem pipeline129 (R N u v : ℕ) (xs : List Bool) (len : xs.length = N)
    (Q : (ℕ → ℕ) → Prop) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (prep : RAMProg) (P : Polynomial ℕ) :
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    let i := bitEncode (xs,u,v)
    let B := space108.eval i.length
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))),
    outer117 R k s → RegsBound R B s → s.getD 14 0 = size57 k → s.getD 3 0 = 1 →
    bank129 Q s → rowPrep129 R N a hk i prep P Q x y →
    ∃ g t w, evalRAMB R B (pipeline55 (.seq prep readout115))
        ((pipelineTime117 P).eval i.length) i s m = some (g,t,w) ∧
      (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = explicitColorOf a hk x y := by
  intro a k hk i B x y start bound count one bank step
  have lengths : (bitEncode (List.replicate N true,u,v)).length = i.length := by
    change (delimit (bitEncode (List.replicate N true)) ++ bitEncode (u,v)).length =
      (delimit (bitEncode xs) ++ bitEncode (u,v)).length
    simp only [List.length_append,length_delimit,bitEncode_listBool_length,List.length_replicate,len]
  have hN : N ≤ i.length := by
    rw [← lengths]
    change N ≤ (delimit (bitEncode (List.replicate N true)) ++ bitEncode (u,v)).length
    rw [List.length_append,length_delimit,bitEncode_listBool_length,List.length_replicate]
    omega
  have hB : N ≤ B := by simp only [B,space108,eval_mul,eval_ofNat,eval_X]; omega
  have ke : k = scaleK N := (scale106 N hm).2.1
  have sz : size57 k ≤ N := by
    have h := scale_params_lt_N hm
    dsimp only at h
    rw [ke]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans h.2.2.2.2.1.le
  let T := P.eval i.length + time115.eval i.length
  have budget : (T+4)*N+1+41*N^4 ≤ (pipelineTime117 P).eval i.length := by
    simp only [pipelineTime117,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,eval_pow,T]
    gcongr
  refine color58 N R B T _ hm (by omega) hB budget i s m (.seq prep readout115)
    (bank129 Q) a hk ke x y ⟨bank,start⟩ bound count one ?_
  intro j r n inv br cj o
  have lj : j.val < N := lt_of_lt_of_le j.isLt sz
  have inv' : outer117 R k (r.set 14 j.val) := by
    simp (disch := decide) only [outer117,List.length_set,getD_set_ne_of_ne]
    exact inv.2
  have bb := regsBound_set br 14 j.val (lj.le.trans hB)
  obtain ⟨_,q,z,ep,bqkeep,iq,bq,addr,o3,idx,cnt,ptr,src,two,xx,width,regs,lo,mem⟩ :=
    step j _ n (bank129_keep inv.1 (by
      intro l hl
      exact getD_set_ne_of_ne _ _ _ _ (by omega))) inv' bb (getD_set_eq_of_lt _ _ _ (by have := inv.2.1; omega))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans o)
  have row := readout115_spec R N u v N q z hm hr iq.1 x y j addr
  rw [lengths] at row
  obtain ⟨_,t,w,er,lt,bt,out,keep,pre⟩ := row hN bq o3 idx cnt ptr src two xx width regs lo
  obtain ⟨actual,high⟩ := transport129 hr readout115 readoutLocal129 _ i _ _ _ _ _ _ er
  have it : outer117 R k t := by
    unfold outer117
    simp (disch := unfold protected113; decide) only [keep]
    exact ⟨lt,iq.2⟩
  refine ⟨_,t,w,seq50 ep actual,⟨bank129_keep bqkeep high,it⟩,bt,
    (keep 14 (by unfold protected113; decide)).trans idx,
    (keep 3 (by unfold protected113; decide)).trans o3,out,?_⟩
  intro l _
  have ll := lt_of_lt_of_le l.isLt sz
  exact (pre _ ll).trans (mem _ ll)

#print axioms pipeline129

-- Adapt scatter97 to the high bank, using the existing unit in register 3.


def save129 : List (ℕ × ℕ) → RAMProg
  | [] => .skip
  | (d,a)::ds => .seq (progMul d a 3) (save129 ds)

theorem save129_spec {R B : ℕ} (i m : List Bool) (hr : 236 ≤ R)
    (ds : List (ℕ × ℕ)) (s : List ℕ)
    (hl : s.length = R+1) (hb : RegsBound R B s) (hz : s.getD 3 0 = 1)
    (bounds : ∀ p ∈ ds, 237 ≤ p.1 ∧ p.1 ≤ R ∧ p.2 < 237)
    (uniq : (ds.map Prod.fst).Nodup) :
    ∃ t, evalRAMB R B (save129 ds) ds.length i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ d a, (d,a) ∈ ds → t.getD d 0 = s.getD a 0) ∧
      (∀ j, j ∉ ds.map Prod.fst → t.getD j 0 = s.getD j 0) := by
  induction ds generalizing s with
  | nil => exact ⟨s,rfl,hl,hb,by simp,fun _ _ => rfl⟩
  | cons p ds ih =>
    obtain ⟨d,a⟩ := p
    obtain ⟨hd,hR,ha⟩ := bounds (d,a) (by simp)
    change 237 ≤ d at hd
    change d ≤ R at hR
    change a < 237 at ha
    simp only [List.map_cons,List.nodup_cons] at uniq
    have e := evalRAMB_mul (d:=d) (a:=a) (b:=3) (i:=i) (m:=m) (f:=0)
      (by omega) (by omega) (by omega) hb
    rw [hz,Nat.mul_one] at e
    have b := regsBound_set hb d (s.getD a 0) (hb ⟨a,by omega⟩)
    obtain ⟨t,run,l,bt,read,keep⟩ := ih _ (by simp [hl]) b
      (by rw [getD_set_ne_of_ne _ _ _ _ (by omega),hz])
      (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) uniq.2
    have ev := seq50 e run
    rw [Nat.add_comm 1] at ev
    refine ⟨t,ev,l,bt,?_,?_⟩
    · intro j v hj
      rcases List.mem_cons.mp hj with eq|mem
      · cases eq
        rw [keep _ uniq.1]
        exact getD_set_eq_of_lt _ _ _ (by omega)
      · have hv : v < 237 := (bounds (j,v) (List.mem_cons_of_mem _ mem)).2.2
        rw [read j v mem,getD_set_ne_of_ne _ _ _ _ (by omega)]
    · intro j hj
      simp only [List.map_cons,List.mem_cons,not_or] at hj
      rw [keep j hj.2,getD_set_ne_of_ne _ _ _ _ (Ne.symm hj.1)]


def slots129 : List (ℕ × ℕ) :=
  [(237,10),(238,16),(239,18),(240,7),(241,8),(242,13)]

def saved129 (N u y : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = N ∧ r 1 = u ∧ r 2 = y ∧ r 3 = scaleK N ∧
  r 4 = outerDx (scaleK N) ∧ r 5 = scaleM N

def program129 (prep : RAMProg) :=
  RAMProg.seq (save129 slots129) (pipeline55 (.seq prep readout115))

def prepare129 (R : ℕ) (prep : RAMProg) (P : Polynomial ℕ) : Prop :=
  ∀ (xs : List Bool) (u v : ℕ),
    let N := xs.length
    let y := v % 2^Nat.clog 2 N
    ∀ hm : 68 ≤ scaleM N, u < y → y < N →
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    ∀ (x : Fin (2^wx89 k)) (z : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))),
    x.val = u → z.val = y →
    rowPrep129 R N a hk (bitEncode (xs,u,v)) prep P (saved129 N u y) x z

theorem core129 {R : ℕ} {prep : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (ready : prepare129 R prep P) :
    core128 R (program129 prep) (6 + pipelineTime117 P) := by
  intro xs u v i N y B hm hu hy s out bs sz one k dx m n l r
  obtain ⟨t,e,lt,bt,read,keep⟩ := save129_spec (B:=B) i [] (by omega : 236 ≤ R)
    slots129 s out.1 bs one (by
      intro p hp
      simp only [slots129,List.mem_cons,List.not_mem_nil] at hp
      rcases hp with h|h|h|h|h|h|h <;> first | contradiction | subst p; simp; omega)
    (by decide)
  have bank : bank129 (saved129 N u y) t := by
    exact ⟨(read 237 10 (by decide)).trans n,(read 238 16 (by decide)).trans l,
      (read 239 18 (by decide)).trans r,(read 240 7 (by decide)).trans k,
      (read 241 8 (by decide)).trans dx,(read 242 13 (by decide)).trans m⟩
  have start : outer117 R (scaleK N) t := by
    rcases out with ⟨_,a,b,c,d⟩
    exact ⟨lt,(keep 1 (by decide)).trans a,(keep 2 (by decide)).trans b,
      (keep 4 (by decide)).trans c,(keep 15 (by decide)).trans d⟩
  let a := scaleK N - 8
  have ke : a+8 = scaleK N := (scale106 N hm).2.1
  have hk : 210 ≤ a+8 := (scaleK_ge_210 hm).trans ke.ge
  have hx : N ≤ 2^wx89 (a+8) := by rw [ke]; exact scale_left_cap N
  have hz : N ≤ 2^guvInputBits (fullNMin (a+8)) (wy89 (a+8)) (fullE (a+8)) :=
    hx.trans (Nat.pow_le_pow_right (by decide) (explicitColorOf_disperses a hk).1)
  let x : Fin (2^wx89 (a+8)) := ⟨u,(hu.trans hy).trans_le hx⟩
  let z : Fin (2^guvInputBits (fullNMin (a+8)) (wy89 (a+8)) (fullE (a+8))) := ⟨y,hy.trans_le hz⟩
  have st : outer117 R (a+8) t := by rw [ke]; exact start
  have cnt : t.getD 14 0 = size57 (a+8) := by rw [ke]; exact (keep 14 (by decide)).trans sz
  obtain ⟨_,w,o,run,bw,ans⟩ := pipeline129 R N u v xs rfl _ t [] hm (by omega) prep P
    x z st bt cnt ((keep 3 (by decide)).trans one) bank (ready xs u v hm hu hy x z rfl rfl)
  refine ⟨_,w,o,seqBudget50 e run (by simp only [eval_add,eval_ofNat]; exact le_rfl),bw,?_⟩
  rw [ans]
  have ym := Nat.mod_eq_of_lt (hy.trans_le (Nat.le_pow_clog (by decide : 1 < 2) N))
  simp only [explicitAdjCore,ym]
  split
  · simp only [min_eq_left hu.le,max_eq_right hu.le]
    rfl
  · omega

open Filter Real ComplexityTheory in
theorem cohen129 {R : ℕ} {prep : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (ready : prepare129 R prep P) :
    ∃ C > (0:ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          adj (List.replicate N true,x.val,y.val) = true
        let m := ⌈(2:ℝ)^(log (log N))^C⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m :=
  cohen128 (by omega : 22 ≤ R) (core129 hr ready)

#print axioms core129
#print axioms cohen129
end Erdos78CZ16

end

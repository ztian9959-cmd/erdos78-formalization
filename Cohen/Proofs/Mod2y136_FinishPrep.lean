module

public import Mod2y129_Bridge
public import Mod2y134_GUVRun

@[expose] public section

/-! Restore the readout interface after GUV evaluation, without disturbing the table. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

-- save129 also works in reverse when the sources and destinations are separated.
private theorem restore136 {R B : ℕ} (i m : List Bool) (hr : 242 ≤ R)
    (ds : List (ℕ × ℕ)) (s : List ℕ)
    (hl : s.length = R+1) (hb : RegsBound R B s) (hz : s.getD 3 0 = 1)
    (bounds : ∀ p ∈ ds, 16 ≤ p.1 ∧ p.1 ≤ 72 ∧ 73 ≤ p.2 ∧ p.2 ≤ 242)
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
    change 16 ≤ d at hd
    change d ≤ 72 at hR
    change 73 ≤ a ∧ a ≤ 242 at ha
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
      · have hv : 73 ≤ v ∧ v ≤ 242 := (bounds (j,v) (List.mem_cons_of_mem _ mem)).2.2
        rw [read j v mem,getD_set_ne_of_ne _ _ _ _ (by omega)]
    · intro j hj
      simp only [List.map_cons,List.mem_cons,not_or] at hj
      rw [keep j hj.2,getD_set_ne_of_ne _ _ _ _ (Ne.symm hj.1)]



def copies136 : List (ℕ × ℕ) :=
  [(16,80),(18,77),(19,237),(20,238),(23,237),(24,81),(40,73),
   (41,74),(43,78),(54,76),(66,75),(70,79),(72,77)]

def staged136 (N k : ℕ) (s : List ℕ) : Prop :=
  let a := k - 8
  let J := N + wx89 k + wy89 k + outerN k / 256 + wq89 k
  s.getD 73 0 = 3 ^ a ∧ s.getD 74 0 = 3 ^ (a + 1) ∧
  s.getD 75 0 = 3 ^ k ∧ s.getD 76 0 = 3 ^ (7 * k) ∧
  s.getD 77 0 = wx89 k ∧ s.getD 78 0 = wy89 k ∧
  s.getD 79 0 = wq89 k ∧ s.getD 80 0 = J ∧
  s.getD 81 0 = Nat.clog 2 (size57 k)

def finish136 := RAMProg.seq guvRun134 (.seq (progConst 21 2) (save129 copies136))

private theorem copyBounds136 :
    ∀ p ∈ copies136, 16 ≤ p.1 ∧ p.1 ≤ 72 ∧ 73 ≤ p.2 ∧ p.2 ≤ 242 := by decide

private theorem copyKeep136 (j : ℕ) (h : j < 16 ∨ 72 < j) :
    j ∉ copies136.map Prod.fst := by
  intro hj
  obtain ⟨⟨d,a⟩,mem,rfl⟩ := List.mem_map.mp hj
  have b := copyBounds136 (d,a) mem
  simp only at b h
  omega

theorem finish136_spec (R B N k : ℕ) (hm : 68 ≤ scaleM N) (ke : k = scaleK N)
    (hk : 210 ≤ k) (u : ℕ)
    (y : Fin (2 ^ guvInputBits (fullNMin k) (wy89 k) (fullE k)))
    (r : Fin (size57 k)) (i : List Bool) (s : List ℕ) (m : List Bool)
    (hr : 242 ≤ R) (cap : 4*N ≤ B)
    (bank : bank129 (saved129 N u y.val) s) (out : outer117 R k s)
    (bs : RegsBound R B s) (idx : s.getD 14 0 = r.val)
    (guv : GUVRegs134 N k y s) (stage : staged136 N k s) :
    ∃ f q z, evalRAMB R B finish136 (N+64) i s m = some (f,q,z) ∧
      bank129 (saved129 N u y.val) q ∧ outer117 R k q ∧ RegsBound R B q ∧
      q.getD 16 0 = N+wx89 k+wy89 k+outerN k/256+wq89 k ∧
      q.getD 3 0 = 1 ∧ q.getD 14 0 = r.val ∧ q.getD 18 0 = wx89 k ∧
      q.getD 19 0 = N ∧ q.getD 20 0 = u ∧ q.getD 21 0 = 2 ∧
      q.getD 23 0 = N ∧ q.getD 24 0 = Nat.clog 2 (size57 k) ∧
      (q.getD 40 0 = 3^(k-8) ∧ q.getD 41 0 = 3^(k-8+1) ∧ q.getD 43 0 = wy89 k ∧
       q.getD 54 0 = 3^(7*k) ∧ q.getD 66 0 = 3^k ∧ q.getD 70 0 = wq89 k ∧ q.getD 72 0 = wx89 k) ∧
      MemBits z (N+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
      ∀ j < N, z.getD j false = m.getD j false := by
  subst k
  obtain ⟨_,t,z,e1,lt,bt,kt,lo,pre⟩ :=
    guvRun134_spec R B N hm y r i s m (by omega) out.1 bs cap idx guv
  have two : 2 ≤ B := guv.2.1 ▸ (show s.getD 21 0 ≤ B from bs ⟨21,by omega⟩)
  have e2 := evalRAMB_const (d:=21) (a:=2) (f:=0) (i:=i) (m:=z) (by omega) bt
  let w := t.set 21 2
  have lw : w.length = R+1 := by simp [w,lt]
  have bw : RegsBound R B w := regsBound_set bt 21 _ two
  have kw (j : ℕ) (h : j < 16 ∨ 72 < j) : w.getD j 0 = s.getD j 0 :=
    (getD_set_ne_of_ne t 21 j _ (by omega)).trans (kt j (by omega))
  obtain ⟨q,e3,lq,bq,read,keep⟩ := restore136 i z hr copies136 w lw bw
    ((kw 3 (by decide)).trans guv.1) copyBounds136 (by decide)
  have same (j : ℕ) (h : j < 16 ∨ 72 < j) : q.getD j 0 = s.getD j 0 :=
    (keep j (copyKeep136 j h)).trans (kw j h)
  have cp (j a : ℕ) (h : (j,a) ∈ copies136) : q.getD j 0 = s.getD a 0 :=
    (read j a h).trans (kw a (Or.inr (copyBounds136 (j,a) h).2.2.1))
  have bN : s.getD 237 0 = N := bank.1
  have bu : s.getD 238 0 = u := bank.2.1
  obtain ⟨pa,pa1,pk,p7,wx,wy,wq,j0,width⟩ := stage
  have count : copies136.length = 13 := rfl
  refine ⟨_,q,z,seqBudget50 e1 (seq50 e2 e3) (by omega),
    bank129_keep bank (fun j hj => same j (by omega)),
    ⟨lq,(same 1 (by decide)).trans out.2.1,(same 2 (by decide)).trans out.2.2.1,
      (same 4 (by decide)).trans out.2.2.2.1,(same 15 (by decide)).trans out.2.2.2.2⟩,
    bq,(cp 16 80 (by decide)).trans j0,(same 3 (by decide)).trans guv.1,
    (same 14 (by decide)).trans idx,(cp 18 77 (by decide)).trans wx,
    (cp 19 237 (by decide)).trans bN,(cp 20 238 (by decide)).trans bu,
    (keep 21 (by decide)).trans (getD_set_eq_of_lt _ _ _ (by omega)),
    (cp 23 237 (by decide)).trans bN,(cp 24 81 (by decide)).trans width,
    ⟨(cp 40 73 (by decide)).trans pa,(cp 41 74 (by decide)).trans pa1,
      (cp 43 78 (by decide)).trans wy,(cp 54 76 (by decide)).trans p7,
      (cp 66 75 (by decide)).trans pk,(cp 70 79 (by decide)).trans wq,
      (cp 72 77 (by decide)).trans wx⟩,lo,fun j hj => pre j (by omega)⟩

#print axioms finish136_spec

-- No dependence on the actual row index is needed to initialize the parameters.
def params136 (R : ℕ) (init : RAMProg) (P : Polynomial ℕ) : Prop :=
  ∀ (N u : ℕ) (_hm : 68 ≤ scaleM N)
    (y : Fin (2^guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N)))),
    u < y.val → y.val < N →
    ∀ (i : List Bool) (s : List ℕ) (m : List Bool),
    let B := space108.eval i.length
    N ≤ i.length → bank129 (saved129 N u y.val) s → outer117 R (scaleK N) s →
    RegsBound R B s → s.getD 3 0 = 1 →
    ∃ f t, evalRAMB R B init (P.eval i.length) i s m = some (f,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j, j < 18 ∨ 236 < j → t.getD j 0 = s.getD j 0) ∧
      GUVRegs134 N (scaleK N) y t ∧ staged136 N (scaleK N) t

noncomputable def time136 (P : Polynomial ℕ) := P + X + 64

private theorem row136 {R N k u : ℕ} {init : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (params : params136 R init P) (hm : 68 ≤ scaleM N)
    (ke : k = scaleK N) (hk : 210 ≤ k)
    (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k)))
    (hu : u < y.val) (hy : y.val < N)
    (r : Fin (size57 k)) (i : List Bool) (s : List ℕ) (m : List Bool)
    (len : N ≤ i.length)
    (bank : bank129 (saved129 N u y.val) s) (out : outer117 R k s)
    (bs : RegsBound R (space108.eval i.length) s) (idx : s.getD 14 0 = r.val)
    (one : s.getD 3 0 = 1) :
    ∃ f q z, evalRAMB R (space108.eval i.length) (.seq init finish136) ((time136 P).eval i.length) i s m = some (f,q,z) ∧
      bank129 (saved129 N u y.val) q ∧ outer117 R k q ∧ RegsBound R (space108.eval i.length) q ∧
      q.getD 16 0 = N+wx89 k+wy89 k+outerN k/256+wq89 k ∧
      q.getD 3 0 = 1 ∧ q.getD 14 0 = r.val ∧ q.getD 18 0 = wx89 k ∧
      q.getD 19 0 = N ∧ q.getD 20 0 = u ∧ q.getD 21 0 = 2 ∧
      q.getD 23 0 = N ∧ q.getD 24 0 = Nat.clog 2 (size57 k) ∧
      (q.getD 40 0 = 3^(k-8) ∧ q.getD 41 0 = 3^(k-8+1) ∧ q.getD 43 0 = wy89 k ∧
       q.getD 54 0 = 3^(7*k) ∧ q.getD 66 0 = 3^k ∧ q.getD 70 0 = wq89 k ∧ q.getD 72 0 = wx89 k) ∧
      MemBits z (N+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
      ∀ j < N, z.getD j false = m.getD j false := by
  subst k
  obtain ⟨_,t,e,lt,bt,keep,g,stage⟩ := params N u hm y hu hy i s m len bank out bs one
  have cap : 4*N ≤ space108.eval i.length := by
    simp only [space108,eval_mul,eval_ofNat,eval_X]
    omega
  have outer : outer117 R (scaleK N) t :=
    ⟨lt,(keep 1 (by decide)).trans out.2.1,(keep 2 (by decide)).trans out.2.2.1,
      (keep 4 (by decide)).trans out.2.2.2.1,(keep 15 (by decide)).trans out.2.2.2.2⟩
  obtain ⟨_,q,z,run,post⟩ := finish136_spec R _ N _ hm rfl hk u y r i t m hr cap
    (bank129_keep bank (fun j hj => keep j (Or.inr hj))) outer bt
    ((keep 14 (by decide)).trans idx) g stage
  exact ⟨_,q,z,seqBudget50 e run (by simp only [time136,eval_add,eval_X,eval_ofNat]; omega),post⟩

theorem prepare136 {R : ℕ} {init : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (params : params136 R init P) :
    prepare129 R (.seq init finish136) (time136 P) := by
  intro xs u v N y hm hu hy a k hk x z hx hz r t n bank out bs idx one
  have len : N ≤ (bitEncode (xs,u,v)).length := by
    change xs.length ≤ (delimit (bitEncode xs) ++ bitEncode (u,v)).length
    rw [List.length_append,length_delimit,bitEncode_listBool_length]
    omega
  have ke : k = scaleK N := (scale106 N hm).2.1
  rw [← hz] at bank hu hy ⊢
  have h := row136 hr params hm ke hk z hu hy r _ t n len bank out bs idx one
  have ka : k-8 = a := Nat.add_sub_cancel a 8
  rw [ka] at h
  rw [hx]
  exact h

open Filter Real ComplexityTheory in
theorem cohen136 {R : ℕ} {init : RAMProg} {P : Polynomial ℕ}
    (hr : 242 ≤ R) (params : params136 R init P) :
    ∃ C > (0:ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          adj (List.replicate N true,x.val,y.val) = true
        let m := ⌈(2:ℝ)^(log (log N))^C⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m :=
  cohen129 hr (prepare136 hr params)

-- Match the source clock of the parameter program to an input-length polynomial.
theorem clock136 {R : ℕ} {init : RAMProg} (hr : 242 ≤ R)
    (run : ∀ (B N u : ℕ), 68 ≤ scaleM N →
      ∀ (y : Fin (2^guvInputBits (fullNMin (scaleK N)) (wy89 (scaleK N)) (fullE (scaleK N))))
        (i : List Bool) (s : List ℕ) (m : List Bool),
      242 ≤ R → s.length = R+1 → RegsBound R B s → 4*N ≤ B →
      outer117 R (scaleK N) s → s.getD 3 0 = 1 → bank129 (saved129 N u y.val) s →
      ∃ f t, evalRAMB R B init (64*N+250) i s m = some (f,t,m) ∧
        t.length = R+1 ∧ RegsBound R B t ∧
        (∀ j, j < 18 ∨ 81 < j → t.getD j 0 = s.getD j 0) ∧
        GUVRegs134 N (scaleK N) y t ∧ staged136 N (scaleK N) t) :
    params136 R init (64*X+250) := by
  intro N u hm y _ _ i s m B len bank out bs one
  have cap : 4*N ≤ B := by simp only [B,space108,eval_mul,eval_ofNat,eval_X]; omega
  obtain ⟨_,t,e,lt,bt,keep,g,regs⟩ := run B N u hm y i s m hr out.1 bs cap out one bank
  exact ⟨_,t,budget50 e (by simp only [eval_add,eval_mul,eval_X,eval_ofNat]; omega),
    lt,bt,(fun j hj => keep j (by omega)),g,regs⟩

#print axioms clock136
#print axioms prepare136
#print axioms cohen136
end Erdos78CZ16

end

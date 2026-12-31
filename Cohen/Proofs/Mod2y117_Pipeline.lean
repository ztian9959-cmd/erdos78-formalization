module

public import Mod2y115_Readout

@[expose] public section

/-! Conditional composition: the preparation routine supplies only row data and scale registers. -/
namespace Erdos78CZ16
open Polynomial BitstringEncoding

noncomputable def pipelineTime117 (P : Polynomial ℕ) : Polynomial ℕ :=
  (P+time115+4)*X+1+41*X^4

def outer117 (R k : ℕ) (s : List ℕ) :=
  let p := explicitPrime (fullP k)
  s.length = R+1 ∧ s.getD 1 0 = p ∧ s.getD 2 0 = count57 k ∧
  s.getD 4 0 = p^(fullD k) ∧ s.getD 15 0 = fullD k

theorem pipeline117 (R N u v : ℕ) (s : List ℕ) (m : List Bool)
    (hm : 68 ≤ scaleM N) (hr : 236 ≤ R) (prep : RAMProg) (P : Polynomial ℕ) :
    let a := scaleK N - 8
    let k := a+8
    let hk : 210 ≤ k := (scaleK_ge_210 hm).trans (scale106 N hm).2.1.ge
    let i := bitEncode (List.replicate N true,u,v)
    let B := space108.eval i.length
    let J := N+wx89 k+wy89 k+outerN k/256+wq89 k
    ∀ (x : Fin (2^wx89 k)) (y : Fin (2^guvInputBits (fullNMin k) (wy89 k) (fullE k))),
    outer117 R k s → RegsBound R B s → s.getD 14 0 = size57 k → s.getD 3 0 = 1 →
    (∀ (r : Fin (size57 k)) (t : List ℕ) (n : List Bool),
      outer117 R k t → RegsBound R B t → t.getD 14 0 = r.val → t.getD 3 0 = 1 →
      ∃ f q z, evalRAMB R B prep (P.eval i.length) i t n = some (f,q,z) ∧
        outer117 R k q ∧ RegsBound R B q ∧ q.getD 16 0 = J ∧
        q.getD 3 0 = 1 ∧ q.getD 14 0 = r.val ∧ q.getD 18 0 = wx89 k ∧
        q.getD 19 0 = N ∧ q.getD 20 0 = x.val ∧ q.getD 21 0 = 2 ∧
        q.getD 23 0 = N ∧ q.getD 24 0 = Nat.clog 2 (size57 k) ∧
        (q.getD 40 0 = 3^a ∧ q.getD 41 0 = 3^(a+1) ∧ q.getD 43 0 = wy89 k ∧
          q.getD 54 0 = 3^(7*k) ∧ q.getD 66 0 = 3^k ∧ q.getD 70 0 = wq89 k ∧ q.getD 72 0 = wx89 k) ∧
        MemBits z (N+wx89 k) (wy89 k-Nat.clog 2 (size57 k)) (ext110 k hk y r).val ∧
        ∀ j < N, z.getD j false = n.getD j false) →
    ∃ g t w, evalRAMB R B (pipeline55 (.seq prep readout115))
        ((pipelineTime117 P).eval i.length) i s m = some (g,t,w) ∧
      (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = explicitColorOf a hk x y := by
  intro a k hk i B J x y start bound count one step
  have hN : N ≤ i.length := by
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
    (fun _ => True) a hk ke x y ⟨trivial,start⟩ bound count one ?_
  intro j r n inv br cj o
  have lj : j.val < N := lt_of_lt_of_le j.isLt sz
  have inv' : outer117 R k (r.set 14 j.val) := by
    simp (disch := decide) only [outer117,List.length_set,getD_set_ne_of_ne]
    exact inv.2
  have bb := regsBound_set br 14 j.val (lj.le.trans hB)
  obtain ⟨_,q,z,ep,iq,bq,addr,o3,idx,cnt,ptr,src,two,xx,width,regs,lo,mem⟩ :=
    step j _ n inv' bb (getD_set_eq_of_lt _ _ _ (by have := inv.2.1; omega))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans o)
  obtain ⟨_,t,w,er,lt,bt,out,keep,pre⟩ :=
    readout115_spec R N u v N q z hm hr iq.1 x y j addr hN bq o3 idx cnt ptr src two xx width regs lo
  have it : outer117 R k t := by
    unfold outer117
    simp (disch := unfold protected113; decide) only [keep]
    exact ⟨lt,iq.2⟩
  refine ⟨_,t,w,seq50 ep er,⟨trivial,it⟩,bt,
    (keep 14 (by unfold protected113; decide)).trans idx,
    (keep 3 (by unfold protected113; decide)).trans o3,out,?_⟩
  intro l _
  have ll := lt_of_lt_of_le l.isLt sz
  exact (pre _ ll).trans (mem _ ll)

#print axioms pipeline117
end Erdos78CZ16

end

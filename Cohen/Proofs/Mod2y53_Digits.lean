module

public import Mod2y52_Depth

@[expose] public section

/-! Numeric enumeration of all coefficient vectors, independent of the indexing equivalence. -/
namespace Erdos78CZ16

def digits53 (p d code : ℕ) (i : Fin d) : ZMod p :=
  (((code / p ^ i.val) % p : ℕ) : ZMod p)

theorem covers53 (p d : ℕ) [Fact p.Prime] (c : Fin d → ZMod p) :
    ∃ code < p^d, digits53 p d code = c := by
  have hp := (Fact.out : p.Prime).pos
  induction d with
  | zero => exact ⟨0,by simp,funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨a,ha,he⟩ := ih (fun i => c i.succ)
    let b := (c 0).val
    have hb : b < p := ZMod.val_lt _
    refine ⟨b+p*a,?_,?_⟩
    · rw [pow_succ']
      have := Nat.mul_le_mul_left p ha
      rw [Nat.mul_succ] at this
      omega
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [digits53,Nat.mod_eq_of_lt hb]
        exact ZMod.natCast_zmod_val _
      · have hdiv : (b+p*a)/p = a := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add]
        simp only [digits53,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,hdiv]
        exact congrFun he j

theorem index53 (p d w : ℕ) [Fact p.Prime] (z : Fin (w*p) → Bool) :
    depth3ResilientProp (rsPartIndexed p d w) z ↔
    ∀ code < p^d, ∃ b : Fin p, ∀ x : Fin w,
      z (finProdFinEquiv (x, (ZMod.finEquiv p).symm
        (evalCoeff p d (Fin.cons (ZMod.finEquiv p b) (digits53 p d code)) x.val))) = true := by
  let e : Fin (p^d) ≃ (Fin d → ZMod p) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  simp only [depth3ResilientProp,tribesProp,clauseTrue,rsPartIndexed,rsPartClause,rsClause,
    Finset.forall_mem_image,Finset.mem_univ,true_implies,Equiv.trans_apply,
    Equiv.prodCongr_apply]
  constructor
  · intro h code _
    obtain ⟨r,hr⟩ := e.surjective (digits53 p d code)
    rw [← hr]
    exact h r
  · intro h r
    obtain ⟨code,hc,he⟩ := covers53 p d (e r)
    have a := h code hc
    rw [he] at a
    exact a

open scoped Fin.CommRing in
lemma addr53 (p d code : ℕ) [Fact p.Prime] (b : Fin p) (x : ℕ) :
    ((ZMod.finEquiv p).symm
      (evalCoeff p d (Fin.cons (ZMod.finEquiv p b) (digits53 p d code)) x)).val =
      evalCodeRec p x d code (b.val % p) (x % p) := by
  have hp := (Fact.out : p.Prime).pos
  have h : ∀ k co a t, a < p → evalCodeRec p x k co a t < p := by
    intro k
    induction k with
    | zero => exact fun _ _ _ ha => ha
    | succ k ih => exact fun _ _ _ _ => ih _ _ _ (Nat.mod_lt _ hp)
  have hb : ZMod.finEquiv p b = (b.val : ZMod p) := by
    rw [← map_natCast (ZMod.finEquiv p), Fin.cast_val_eq_self]
  rw [hb]
  unfold digits53
  rw [← evalCodeRec_eq_evalCoeff, ← map_natCast (ZMod.finEquiv p),
    RingEquiv.symm_apply_apply, Fin.val_natCast, Nat.mod_eq_of_lt (h _ _ _ _ (Nat.mod_lt _ hp))]

theorem table53 (p d w : ℕ) [Fact p.Prime] (z : Fin (w*p) → Bool) (m : List Bool)
    (hm : ∀ j, z j = m.getD j.val false) :
    depth3ResilientBool (rsPartIndexed p d w) z = true ↔
    ∀ code < p^d, ∃ b < p, ∀ x < w,
      m.getD (x*p + evalCodeRec p x d code (b%p) (x%p)) false = true := by
  rw [depth3ResilientBool,decide_eq_true_eq,index53]
  simp only [hm]
  constructor
  · intro codeH code hc
    obtain ⟨b,hb⟩ := codeH code hc
    exact ⟨b.val,b.isLt,fun x hx => by simpa [addr53,Nat.mul_comm,Nat.add_comm] using hb ⟨x,hx⟩⟩
  · intro codeH code hc
    obtain ⟨b,hb,hx⟩ := codeH code hc
    exact ⟨⟨b,hb⟩,fun x => by simpa [addr53,Nat.mul_comm,Nat.add_comm] using hx x.val x.isLt⟩

#print axioms table53
#print axioms addr53
#print axioms covers53
#print axioms index53
end Erdos78CZ16

end

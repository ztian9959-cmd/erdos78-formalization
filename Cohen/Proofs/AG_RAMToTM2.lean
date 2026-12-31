module

public import AG_RAMOpSpec
public import FormalConjecturesForMathlib.Computability.Complexity

@[expose] public section


/-!
# AG_RAMToTM2: Full `RAMProg → ComplexityTheory.IsPolyTime` Compiler

Compiles any structured `RAMProg` over `(R + 1)` registers into a `Turing.FinTM2` and proves
`ramProg_to_isPolyTime`: if `evalRAMB R (B.eval L) prog (F.eval L) (bitEncode a) ...` returns
`some (_, rs', _)` with `decide (rs'.getD 0 0 ≠ 0) = f a` for polynomial bounds `B, F : Polynomial ℕ`,
then `ComplexityTheory.IsPolyTime f` holds!
-/

open Turing Function Computability

namespace Erdos78CZ16

section EvalRAMB

/-- Bounded-register, auto-extending-memory `while` loop helper (structural recursion on `iters`). -/
def evalWhileB (R q : ℕ)
    (gb : ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)) :
    ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  | 0, _, _, _, _ => none
  | _ + 1, 0, _, _, _ => none
  | n + 1, k + 1, i, rs, m =>
    if rs.getD (q % (R + 1)) 0 = 0 then some (k, rs, m)
    else match gb k i rs m with
      | some (k' + 1, r', m') => evalWhileB R q gb n k' i r' m'
      | _ => none

/-- Bounded-register (`≤ B`), auto-extending-memory semantics of `RAMProg`. -/
def evalRAMB (R B : ℕ) : RAMProg → ℕ → List Bool → List ℕ → List Bool →
    Option (ℕ × List ℕ × List Bool)
  | .skip, f, _, rs, m => some (f, rs, m)
  | .op o d a b _, f, i, rs, m =>
    match f with
    | 0 => none
    | k + 1 =>
      if (∀ r : Fin (R + 1), rs.getD r.val 0 ≤ B) then
        let res := evalOpExt R o d a b i rs m
        some (k, res.1, res.2)
      else none
  | .seq g1 g2, f, i, rs, m =>
    (evalRAMB R B g1 f i rs m).bind fun (k, r1, m1) => evalRAMB R B g2 k i r1 m1
  | .ite0 q g1 g2, f, i, rs, m =>
    match f with
    | 0 => none
    | k + 1 =>
      if rs.getD (q % (R + 1)) 0 = 0 then evalRAMB R B g1 k i rs m
      else match evalRAMB R B g2 k i rs m with
        | some (k' + 1, r2, m2) => some (k', r2, m2)
        | _ => none
  | .whileNZ q gb, f, i, rs, m =>
    evalWhileB R q (evalRAMB R B gb) (f + 1) f i rs m

lemma evalWhileB_inv {R q : ℕ}
    {gb : ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)}
    (hgb : ∀ f i rs m k r' m', gb f i rs m = some (k, r', m') → k ≤ f ∧ r'.length = rs.length) :
    ∀ n f i rs m k r' m',
      evalWhileB R q gb n f i rs m = some (k, r', m') →
      k + 1 ≤ f ∧ r'.length = rs.length := by
  intro n
  induction n with
  | zero => intro f i rs m k r' m' h; simp [evalWhileB] at h
  | succ n ih =>
    intro f i rs m k r' m' h
    cases f with
    | zero => simp [evalWhileB] at h
    | succ f =>
      simp only [evalWhileB] at h
      split_ifs at h with hq
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨le_rfl, rfl⟩
      · cases hgb_eq : gb f i rs m with
        | none => simp [hgb_eq] at h
        | some val =>
          rcases val with ⟨k1, r1, m1⟩
          cases k1 with
          | zero => simp [hgb_eq] at h
          | succ k1 =>
            simp only [hgb_eq] at h
            have ⟨hk1, hr1⟩ := hgb f i rs m (k1 + 1) r1 m1 hgb_eq
            have ⟨hk2, hr2⟩ := ih k1 i r1 m1 k r' m' h
            exact ⟨by omega, hr2.trans hr1⟩

lemma evalRAMB_inv (R B : ℕ) (prog : RAMProg) :
    ∀ f i rs m k r' m',
      evalRAMB R B prog f i rs m = some (k, r', m') →
      k ≤ f ∧ r'.length = rs.length := by
  induction prog with
  | skip =>
    intro f i rs m k r' m' h
    simp [evalRAMB] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨le_rfl, rfl⟩
  | op o d a b ho =>
    intro f i rs m k r' m' h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      simp only [evalRAMB] at h
      split_ifs at h with hB
      · injection h with h
        have hk : f = k := (Prod.mk.inj h).1
        have hr : (evalOpExt R o d a b i rs m).1 = r' := (Prod.mk.inj (Prod.mk.inj h).2).1
        refine ⟨by omega, ?_⟩
        rw [← hr]
        rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [evalOpExt]
  | seq g1 g2 ih1 ih2 =>
    intro f i rs m k r' m' h
    simp only [evalRAMB, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨k1, r1, m1⟩, h1, h2⟩
    have ⟨hk1, hr1⟩ := ih1 f i rs m k1 r1 m1 h1
    have ⟨hk2, hr2⟩ := ih2 k1 i r1 m1 k r' m' h2
    exact ⟨hk2.trans hk1, hr2.trans hr1⟩
  | ite0 q g1 g2 ih1 ih2 =>
    intro f i rs m k r' m' h
    cases f with
    | zero => simp [evalRAMB] at h
    | succ f =>
      simp only [evalRAMB] at h
      split_ifs at h with hq
      · have ⟨hk, hr⟩ := ih1 f i rs m k r' m' h; exact ⟨by omega, hr⟩
      · cases hg2 : evalRAMB R B g2 f i rs m with
        | none => simp [hg2] at h
        | some val =>
          rcases val with ⟨k1, r1, m1⟩
          cases k1 with
          | zero => simp [hg2] at h
          | succ k1 =>
            simp only [hg2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ⟨hk, hr⟩ := ih2 f i rs m (k1 + 1) r1 m1 hg2
            exact ⟨by omega, hr⟩
  | whileNZ q gb ih =>
    intro f i rs m k r' m' h
    have ⟨hk, hr⟩ := evalWhileB_inv ih (f + 1) f i rs m k r' m' h
    exact ⟨by omega, hr⟩

end EvalRAMB

section CompileProg

/-- Size measure of a `RAMProg` AST (used for clean additive step bounds). -/
def progSize : RAMProg → ℕ
  | .skip => 1
  | .op _ _ _ _ _ => 1
  | .seq g1 g2 => progSize g1 + progSize g2
  | .ite0 _ g1 g2 => progSize g1 + progSize g2 + 1
  | .whileNZ _ gb => progSize gb + 1

lemma progSize_pos (prog : RAMProg) : 1 ≤ progSize prog := by
  induction prog <;> (simp [progSize]; try omega)

/-- Finite label type for compiling a `RAMProg`. -/
def ProgLabel : RAMProg → Type
  | .skip => Unit
  | .op _ _ _ _ _ => OpLabel
  | .seq g1 g2 => ProgLabel g1 ⊕ ProgLabel g2
  | .ite0 _ g1 g2 => Unit ⊕ ProgLabel g1 ⊕ ProgLabel g2
  | .whileNZ _ gb => Unit ⊕ ProgLabel gb

instance instFintypeProgLabel : (prog : RAMProg) → Fintype (ProgLabel prog)
  | .skip => inferInstanceAs (Fintype Unit)
  | .op _ _ _ _ _ => inferInstanceAs (Fintype OpLabel)
  | .seq g1 g2 => @instFintypeSum _ _ (instFintypeProgLabel g1) (instFintypeProgLabel g2)
  | .ite0 _ g1 g2 =>
    @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (instFintypeProgLabel g1) (instFintypeProgLabel g2))
  | .whileNZ _ gb => @instFintypeSum _ _ inferInstance (instFintypeProgLabel gb)

/-- Entry label of a compiled `RAMProg`. -/
def progEntry : (prog : RAMProg) → ProgLabel prog
  | .skip => ()
  | .op _ _ _ _ _ => (0 : OpLabel)
  | .seq g1 _ => Sum.inl (progEntry g1)
  | .ite0 _ _ _ => Sum.inl ()
  | .whileNZ _ _ => Sum.inl ()

/-- Compile a `RAMProg` into `TM2` statements jumping to `ret` on completion. -/
def compileProg (R : ℕ) : (prog : RAMProg) → {Λ : Type} →
    (ProgLabel prog → Λ) → Λ → ProgLabel prog → BStmt (RAMStk R) Λ
  | .skip, _, _, ret, () => .goto fun _ => ret
  | .op o d a b _, _, emb, ret, l => compileOp R o d a b emb ret l
  | .seq g1 g2, _, emb, _, Sum.inl l1 =>
    compileProg R g1 (emb ∘ Sum.inl) (emb (Sum.inr (progEntry g2))) l1
  | .seq _ g2, _, emb, ret, Sum.inr l2 =>
    compileProg R g2 (emb ∘ Sum.inr) ret l2
  | .ite0 q g1 g2, _, emb, _, Sum.inl () =>
    .peek (kReg R q) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => emb (Sum.inr (Sum.inr (progEntry g2))))
        (.goto fun _ => emb (Sum.inr (Sum.inl (progEntry g1)))))
  | .ite0 _ g1 _, _, emb, ret, Sum.inr (Sum.inl l1) =>
    compileProg R g1 (emb ∘ Sum.inr ∘ Sum.inl) ret l1
  | .ite0 _ _ g2, _, emb, ret, Sum.inr (Sum.inr l2) =>
    compileProg R g2 (emb ∘ Sum.inr ∘ Sum.inr) ret l2
  | .whileNZ q gb, _, emb, ret, Sum.inl () =>
    .peek (kReg R q) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => emb (Sum.inr (progEntry gb))) (.goto fun _ => ret))
  | .whileNZ _ gb, _, emb, _, Sum.inr lb =>
    compileProg R gb (emb ∘ Sum.inr) (emb (Sum.inl ())) lb

private lemma getD_of_agree {i1 i2 : List Bool} (h : ∀ j, i1.getD j false = i2.getD j false)
    (R o d a b : ℕ) (rs : List ℕ) {m1 m2 : List Bool}
    (hm : ∀ j, m1.getD j false = m2.getD j false) :
    (evalOpExt R o d a b i1 rs m1).1 = (evalOpExt R o d a b i2 rs m2).1 ∧
    (∀ j, (evalOpExt R o d a b i1 rs m1).2.getD j false =
          (evalOpExt R o d a b i2 rs m2).2.getD j false) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · exact ⟨rfl, hm⟩
  · simp only [evalOpExt]
    exact ⟨by rw [hm], hm⟩
  · refine ⟨rfl, fun j => ?_⟩
    simp only [evalOpExt, memWrite_getD]
    split_ifs <;> [rfl; exact hm j]
  · simp only [evalOpExt]
    exact ⟨by rw [h], hm⟩

/-- Structural correctness & polynomial step bound for `compileProg`. -/
theorem compileProg_spec (R B : ℕ) (prog : RAMProg) :
    ∀ {Λ : Type} (M : Λ → BStmt (RAMStk R) Λ) (emb : ProgLabel prog → Λ) (ret : Λ)
      (_hM : ∀ l, M (emb l) = compileProg R prog emb ret l)
      (f : ℕ) (i i_tm m m_tm : List Bool) (rs : List ℕ) (_hlen : rs.length = R + 1)
      (_hi : ∀ j, i_tm.getD j false = i.getD j false)
      (_hm : ∀ j, m_tm.getD j false = m.getD j false)
      (v : Bool) (C : ℕ) (_hC : 6 * B ^ 2 + 20 * B + 22 + progSize prog ≤ C)
      (k : ℕ) (rs' : List ℕ) (m' : List Bool)
      (_heval : evalRAMB R B prog f i rs m = some (k, rs', m')),
    ∃ (i_tm' m_tm' : List Bool) (v' : Bool) (t : ℕ),
      (∀ j, i_tm'.getD j false = i.getD j false) ∧
      (∀ j, m_tm'.getD j false = m'.getD j false) ∧
      i_tm'.length ≤ max i_tm.length (B + 1) ∧
      m_tm'.length ≤ max m_tm.length (B + 1) ∧
      t ≤ (f - k) * C + progSize prog ∧
      StepTo (TM2.step M) ⟨some (emb (progEntry prog)), v, ramState R i_tm rs m_tm⟩
        ⟨some ret, v', ramState R i_tm' rs' m_tm'⟩ t := by
  induction prog with
  | skip =>
    intro Λ M emb ret hM f i i_tm m m_tm rs _ hi hm v C _ k rs' m' heval
    simp only [evalRAMB, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    refine ⟨i_tm, m_tm, v, 1, hi, hm, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
    · simp [progSize]
    · apply StepTo.single
      simp only [TM2.step, progEntry, hM (), compileProg, TM2.stepAux]
  | op o d a b ho =>
    intro Λ M emb ret hM f i i_tm m m_tm rs hlen hi hm v C hC k rs' m' heval
    cases f with
    | zero => simp [evalRAMB] at heval
    | succ f =>
      simp only [evalRAMB] at heval
      split_ifs at heval with hB
      · simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        have hB' : ∀ r, rs.getD r 0 ≤ B := by
          intro r
          by_cases hr : r < R + 1
          · exact hB ⟨r, hr⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
        obtain ⟨i_tm', m_tm', v', t, hi', hm', hilen, hmlen, ht, hstep⟩ :=
          compileOp_spec R M o d a b emb ret hM i_tm m_tm rs hlen v B hB'
        obtain ⟨hrs_eq, hm_eq⟩ := getD_of_agree hi R o d a b rs hm
        rw [hrs_eq] at hstep
        refine ⟨i_tm', m_tm', v', t, fun j => (hi' j).trans (hi j),
          fun j => (hm' j).trans (hm_eq j), hilen, hmlen, ?_, hstep⟩
        have : f + 1 - f = 1 := by omega
        rw [this, one_mul]; simp only [progSize] at hC ⊢; omega
  | seq g1 g2 ih1 ih2 =>
    intro Λ M emb ret hM f i i_tm m m_tm rs hlen hi hm v C hC k rs' m' heval
    simp only [evalRAMB, Option.bind_eq_some_iff] at heval
    rcases heval with ⟨⟨k1, r1, m1⟩, h1, h2⟩
    have ⟨hk1, hr1⟩ := evalRAMB_inv R B g1 f i rs m k1 r1 m1 h1
    have ⟨hk2, _⟩ := evalRAMB_inv R B g2 k1 i r1 m1 k rs' m' h2
    have hC1 : 6 * B ^ 2 + 20 * B + 22 + progSize g1 ≤ C := by simp [progSize] at hC; omega
    have hC2 : 6 * B ^ 2 + 20 * B + 22 + progSize g2 ≤ C := by simp [progSize] at hC; omega
    obtain ⟨i1, m1_tm, v1, t1, hi1, hm1, hi1_len, hm1_len, ht1, hs1⟩ :=
      ih1 M (emb ∘ Sum.inl) (emb (Sum.inr (progEntry g2))) (fun l => hM (Sum.inl l))
        f i i_tm m m_tm rs hlen hi hm v C hC1 k1 r1 m1 h1
    obtain ⟨i2, m2_tm, v2, t2, hi2, hm2, hi2_len, hm2_len, ht2, hs2⟩ :=
      ih2 M (emb ∘ Sum.inr) ret (fun l => hM (Sum.inr l))
        k1 i i1 m1 m1_tm r1 (hr1.trans hlen) hi1 hm1 v1 C hC2 k rs' m' h2
    refine ⟨i2, m2_tm, v2, t1 + t2, hi2, hm2,
      hi2_len.trans (max_le hi1_len (le_max_right _ _)),
      hm2_len.trans (max_le hm1_len (le_max_right _ _)), ?_, hs1.trans hs2⟩
    have hsub : (f - k1) + (k1 - k) = f - k := by omega
    calc t1 + t2 ≤ ((f - k1) * C + progSize g1) + ((k1 - k) * C + progSize g2) := Nat.add_le_add ht1 ht2
      _ = ((f - k1) + (k1 - k)) * C + (progSize g1 + progSize g2) := by ring
      _ = (f - k) * C + progSize (.seq g1 g2) := by rw [hsub]; rfl
  | ite0 q g1 g2 ih1 ih2 =>
    intro Λ M emb ret hM f i i_tm m m_tm rs hlen hi hm v C hC k rs' m' heval
    cases f with
    | zero => simp [evalRAMB] at heval
    | succ f =>
      simp only [evalRAMB] at heval
      have hC1 : 6 * B ^ 2 + 20 * B + 22 + progSize g1 ≤ C := by simp [progSize] at hC; omega
      have hC2 : 6 * B ^ 2 + 20 * B + 22 + progSize g2 ≤ C := by simp [progSize] at hC; omega
      split_ifs at heval with hq
      · have hs0 : StepTo (TM2.step M)
            ⟨some (emb (Sum.inl ())), v, ramState R i_tm rs m_tm⟩
            ⟨some (emb (Sum.inr (Sum.inl (progEntry g1)))), false, ramState R i_tm rs m_tm⟩ 1 := by
          apply StepTo.single
          simp only [TM2.step, hM (Sum.inl ()), compileProg, TM2.stepAux, ramState_kReg, hq,
            List.replicate_zero, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false]
        have ⟨hk, _⟩ := evalRAMB_inv R B g1 f i rs m k rs' m' heval
        obtain ⟨i', m_tm', v', t1, hi', hm', hi'len, hm'len, ht1, hs1⟩ :=
          ih1 M (emb ∘ Sum.inr ∘ Sum.inl) ret (fun l => hM (Sum.inr (Sum.inl l)))
            f i i_tm m m_tm rs hlen hi hm false C hC1 k rs' m' heval
        refine ⟨i', m_tm', v', 1 + t1, hi', hm', hi'len, hm'len, ?_, hs0.trans hs1⟩
        have hsub : f + 1 - k = (f - k) + 1 := by omega
        rw [hsub, Nat.add_mul, one_mul]
        simp only [progSize] at hC ⊢; omega
      · cases hg2 : evalRAMB R B g2 f i rs m with
        | none => simp [hg2] at heval
        | some val =>
          rcases val with ⟨k1, r1, m1⟩
          cases k1 with
          | zero => simp [hg2] at heval
          | succ k1 =>
            simp only [hg2, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            have hq_pos : 0 < rs.getD (q % (R + 1)) 0 := Nat.pos_of_ne_zero hq
            have hs0 : StepTo (TM2.step M)
                ⟨some (emb (Sum.inl ())), v, ramState R i_tm rs m_tm⟩
                ⟨some (emb (Sum.inr (Sum.inr (progEntry g2)))), true, ramState R i_tm rs m_tm⟩ 1 := by
              apply StepTo.single
              have hrep : List.replicate (rs.getD (q % (R + 1)) 0) true =
                  true :: List.replicate (rs.getD (q % (R + 1)) 0 - 1) true := by
                conv_lhs => rw [← Nat.sub_add_cancel hq_pos, List.replicate_succ]
              simp only [TM2.step, hM (Sum.inl ()), compileProg, TM2.stepAux, ramState_kReg, hrep,
                List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true]
            have ⟨hk, _⟩ := evalRAMB_inv R B g2 f i rs m (k1 + 1) r1 m1 hg2
            obtain ⟨i', m_tm', v', t2, hi', hm', hi'len, hm'len, ht2, hs2⟩ :=
              ih2 M (emb ∘ Sum.inr ∘ Sum.inr) ret (fun l => hM (Sum.inr (Sum.inr l)))
                f i i_tm m m_tm rs hlen hi hm true C hC2 (k1 + 1) r1 m1 hg2
            refine ⟨i', m_tm', v', 1 + t2, hi', hm', hi'len, hm'len, ?_, hs0.trans hs2⟩
            have hsub : f + 1 - k1 = (f - (k1 + 1)) + 2 := by omega
            rw [hsub, Nat.add_mul]
            simp only [progSize] at hC ⊢; omega
  | whileNZ q gb ih =>
    intro Λ M emb ret hM f i i_tm m m_tm rs hlen hi hm v C hC k rs' m' heval
    simp only [evalRAMB] at heval
    have hCb : 6 * B ^ 2 + 20 * B + 22 + progSize gb ≤ C := by simp [progSize] at hC; omega
    -- Generalize iteration count `n` and prove by induction on `n`
    suffices haux : ∀ n f i_tm m m_tm rs (_hlen : rs.length = R + 1)
        (_hi : ∀ j, i_tm.getD j false = i.getD j false)
        (_hm : ∀ j, m_tm.getD j false = m.getD j false) (v : Bool),
        evalWhileB R q (evalRAMB R B gb) n f i rs m = some (k, rs', m') →
        ∃ (i_tm' m_tm' : List Bool) (v' : Bool) (t : ℕ),
          (∀ j, i_tm'.getD j false = i.getD j false) ∧
          (∀ j, m_tm'.getD j false = m'.getD j false) ∧
          i_tm'.length ≤ max i_tm.length (B + 1) ∧
          m_tm'.length ≤ max m_tm.length (B + 1) ∧
          t ≤ (f - k) * C + progSize (.whileNZ q gb) ∧
          StepTo (TM2.step M) ⟨some (emb (Sum.inl ())), v, ramState R i_tm rs m_tm⟩
            ⟨some ret, v', ramState R i_tm' rs' m_tm'⟩ t by
      exact haux (f + 1) f i_tm m m_tm rs hlen hi hm v heval
    intro n
    induction n with
    | zero => intro f i_tm m m_tm rs _ _ _ _ h; simp [evalWhileB] at h
    | succ n ihn =>
      intro f i_tm m m_tm rs hlen hi hm v h
      cases f with
      | zero => simp [evalWhileB] at h
      | succ f =>
        simp only [evalWhileB] at h
        split_ifs at h with hq
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨i_tm, m_tm, false, 1, hi, hm, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
          · have : f + 1 - f = 1 := by omega
            rw [this, one_mul]; simp only [progSize] at hC ⊢; omega
          · apply StepTo.single
            simp only [TM2.step, hM (Sum.inl ()), compileProg, TM2.stepAux, ramState_kReg, hq,
              List.replicate_zero, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false]
        · cases hgb : evalRAMB R B gb f i rs m with
          | none => simp [hgb] at h
          | some val =>
            rcases val with ⟨k1, r1, m1⟩
            cases k1 with
            | zero => simp [hgb] at h
            | succ k1 =>
              simp only [hgb] at h
              have hq_pos : 0 < rs.getD (q % (R + 1)) 0 := Nat.pos_of_ne_zero hq
              have hs0 : StepTo (TM2.step M)
                  ⟨some (emb (Sum.inl ())), v, ramState R i_tm rs m_tm⟩
                  ⟨some (emb (Sum.inr (progEntry gb))), true, ramState R i_tm rs m_tm⟩ 1 := by
                apply StepTo.single
                have hrep : List.replicate (rs.getD (q % (R + 1)) 0) true =
                    true :: List.replicate (rs.getD (q % (R + 1)) 0 - 1) true := by
                  conv_lhs => rw [← Nat.sub_add_cancel hq_pos, List.replicate_succ]
                simp only [TM2.step, hM (Sum.inl ()), compileProg, TM2.stepAux, ramState_kReg, hrep,
                  List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true]
              have ⟨hk1, hr1⟩ := evalRAMB_inv R B gb f i rs m (k1 + 1) r1 m1 hgb
              have ⟨hk2, _⟩ := evalWhileB_inv (evalRAMB_inv R B gb) n k1 i r1 m1 k rs' m' h
              obtain ⟨i1, m1_tm, v1, tb, hi1, hm1, hi1_len, hm1_len, htb, hsb⟩ :=
                ih M (emb ∘ Sum.inr) (emb (Sum.inl ())) (fun l => hM (Sum.inr l))
                  f i i_tm m m_tm rs hlen hi hm true C hCb (k1 + 1) r1 m1 hgb
              obtain ⟨i2, m2_tm, v2, tr, hi2, hm2, hi2_len, hm2_len, htr, hsr⟩ :=
                ihn k1 i1 m1 m1_tm r1 (hr1.trans hlen) hi1 hm1 v1 h
              refine ⟨i2, m2_tm, v2, 1 + tb + tr, hi2, hm2,
                hi2_len.trans (max_le hi1_len (le_max_right _ _)),
                hm2_len.trans (max_le hm1_len (le_max_right _ _)), ?_, (hs0.trans hsb).trans hsr⟩
              have hsub : f + 1 - k = (f - (k1 + 1)) + (k1 - k) + 2 := by omega
              rw [hsub]
              have hC_ge : 1 + progSize gb ≤ 2 * C := by simp [progSize] at hC; omega
              have hmul : ((f - (k1 + 1)) + (k1 - k) + 2) * C =
                  (f - (k1 + 1)) * C + (k1 - k) * C + 2 * C := by ring
              omega

end CompileProg

section FullMachine

/-- Epilogue labels:
- `0`: write `[reg 0 ≠ 0]` to `kOut R`
- `1`: clear `kIn R`
- `2`: clear `kMemR R`
- `3 + r` (`r < R + 1`): clear `kReg R r`
- `R + 4`: set `var := false` and halt. -/
abbrev EpilogueLabel (R : ℕ) := Fin (R + 5)

abbrev FullLabel (R : ℕ) (prog : RAMProg) := ProgLabel prog ⊕ EpilogueLabel R

def compileEpilogue (R : ℕ) {Λ : Type} (emb : EpilogueLabel R → Λ) :
    EpilogueLabel R → BStmt (RAMStk R) Λ := fun l =>
  if h0 : l.val = 0 then
    .peek (kReg R 0) (fun _ o => o.isSome)
      (.push (kOut R) id (.goto fun _ => emb ⟨1, by omega⟩))
  else if h1 : l.val = 1 then
    stmtClear (kIn R) (emb ⟨1, by omega⟩) (emb ⟨2, by omega⟩)
  else if h2 : l.val = 2 then
    stmtClear (kMemR R) (emb ⟨2, by omega⟩) (emb ⟨3, by omega⟩)
  else if h3 : l.val < R + 4 then
    stmtClear (kReg R (l.val - 3)) (emb l) (emb ⟨l.val + 1, by omega⟩)
  else
    .load (fun _ => false) .halt

abbrev ramToFinTM2 (R : ℕ) (prog : RAMProg) : FinTM2 where
  K := RAMStk R
  k₀ := kIn R
  k₁ := kOut R
  Γ := fun _ => Bool
  Λ := FullLabel R prog
  main := Sum.inl (progEntry prog)
  σ := Bool
  initialState := false
  m := fun l => match l with
    | Sum.inl lp => compileProg R prog Sum.inl (Sum.inr ⟨0, by omega⟩) lp
    | Sum.inr le => compileEpilogue R Sum.inr le

private lemma kReg_zero_ne_kOut (R : ℕ) : kReg R 0 ≠ kOut R :=
  Fin.ne_of_val_ne (by simp [kReg, kOut])

private lemma kIn_ne_kOut (R : ℕ) : kIn R ≠ kOut R :=
  Fin.ne_of_val_ne (by simp [kIn, kOut])

private lemma kMemR_ne_kOut (R : ℕ) : kMemR R ≠ kOut R :=
  Fin.ne_of_val_ne (by simp [kMemR, kOut])

private lemma kMemR_ne_kIn (R : ℕ) : kMemR R ≠ kIn R :=
  Fin.ne_of_val_ne (by simp [kMemR, kIn])

private lemma kReg_ne_kOut (R r : ℕ) : kReg R r ≠ kOut R :=
  Fin.ne_of_val_ne (by simp [kReg, kOut]; omega)

private lemma epilogue_clearRegs (R : ℕ) (prog : RAMProg) (out : List Bool) (rs : List ℕ)
    (hlen : rs.length = R + 1) :
    ∀ (r : ℕ) (hr : r ≤ R + 1) (v : Bool) (S : RAMStk R → List Bool),
      (∀ k : RAMStk R, S k = if k.val = 1 then out
        else if 9 + r ≤ k.val then List.replicate (rs.getD (k.val - 9) 0) true
        else []) →
      ∃ t ≤ (R + 1 - r) * (rs.foldl max 0 + 1),
        StepTo (ramToFinTM2 R prog).step
          ⟨some (Sum.inr ⟨3 + r, by omega⟩), v, S⟩
          ⟨some (Sum.inr ⟨R + 4, by omega⟩), if r = R + 1 then v else false,
            fun k : RAMStk R => if k.val = 1 then out else []⟩ t := by
  intro r
  induction hrem : R + 1 - r generalizing r with
  | zero =>
    intro hr v S hS
    have hr_eq : r = R + 1 := by omega
    subst hr_eq
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hSeq : S = fun k : RAMStk R => if k.val = 1 then out else [] := by
      funext k; rw [hS k]
      have hno : ¬ (9 + (R + 1) ≤ k.val) := by omega
      simp [hno]
    have hfin : (⟨3 + (R + 1), by omega⟩ : EpilogueLabel R) = ⟨R + 4, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have hcfg : ({ l := some (Sum.inr ⟨3 + (R + 1), by omega⟩), var := v, stk := S } :
        TM2.Cfg (ramToFinTM2 R prog).Γ (ramToFinTM2 R prog).Λ (ramToFinTM2 R prog).σ) =
        { l := some (Sum.inr ⟨R + 4, by omega⟩), var := if R + 1 = R + 1 then v else false,
          stk := fun k : RAMStk R => if k.val = 1 then out else [] } := by
      simp [hSeq, hfin]
    rw [hcfg]
    exact StepTo.refl _
  | succ rem ih =>
    intro hr v S hS
    have hr_lt : r < R + 1 := by omega
    have hS_r : S (kReg R r) = List.replicate (rs.getD r 0) true := by
      rw [hS (kReg R r)]
      have hval : (kReg R r).val = 9 + r := by
        simp only [kReg, Nat.mod_eq_of_lt hr_lt]
      rw [hval]
      have hne1 : ¬ (9 + r = 1) := by omega
      rw [if_neg hne1, if_pos (le_rfl)]
      have hsub : 9 + r - 9 = r := by omega
      rw [hsub]
    have hM_r : (ramToFinTM2 R prog).m (Sum.inr ⟨3 + r, by omega⟩) =
        stmtClear (kReg R r) (Sum.inr ⟨3 + r, by omega⟩) (Sum.inr ⟨3 + r + 1, by omega⟩) := by
      simp only [ramToFinTM2, compileEpilogue]
      have h0 : ¬ (3 + r = 0) := by omega
      have h1 : ¬ (3 + r = 1) := by omega
      have h2 : ¬ (3 + r = 2) := by omega
      have h3 : 3 + r < R + 4 := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte]
      have hsub : 3 + r - 3 = r := by omega
      rw [hsub]
    have hs0 := stmtClear_steps (ramToFinTM2 R prog).m (kReg R r)
      (Sum.inr ⟨3 + r, by omega⟩) (Sum.inr ⟨3 + r + 1, by omega⟩) hM_r
      (List.replicate (rs.getD r 0) true) v S hS_r
    let S' := update S (kReg R r) []
    have hS' : ∀ k : RAMStk R, S' k = if k.val = 1 then out
        else if 9 + (r + 1) ≤ k.val then List.replicate (rs.getD (k.val - 9) 0) true
        else [] := by
      intro k
      by_cases hk : k = kReg R r
      · subst hk
        have hval : (kReg R r).val = 9 + r := by
          simp only [kReg, Nat.mod_eq_of_lt hr_lt]
        simp only [S', update_self, hval]
        have hne1 : ¬ (9 + r = 1) := by omega
        have hlt : ¬ (9 + (r + 1) ≤ 9 + r) := by omega
        simp [hne1, hlt]
      · simp only [S', update_of_ne hk, hS k]
        have hne_val : k.val ≠ 9 + r := by
          intro hv; apply hk; apply Fin.ext
          simp only [kReg, Nat.mod_eq_of_lt hr_lt]; exact hv
        by_cases h1 : k.val = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have hiff : (9 + r ≤ k.val) ↔ (9 + (r + 1) ≤ k.val) := by omega
          simp [hiff]
    obtain ⟨t', ht', hs1⟩ := ih (r + 1) (by omega) (by omega) false S' hS'
    have hfin_eq : (⟨3 + r + 1, by omega⟩ : EpilogueLabel R) = ⟨3 + (r + 1), by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hfin_eq] at hs0
    have hget_le : rs.getD r 0 ≤ rs.foldl max 0 := by
      have hfold : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
        intro l
        induction l with
        | nil => intro a; exact ⟨le_rfl, fun _ h => nomatch h⟩
        | cons hd tl ihl =>
          intro a
          have ⟨h1, h2⟩ := ihl (max a hd)
          refine ⟨(le_max_left a hd).trans h1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | htl
          · exact (le_max_right a x).trans h1
          · exact h2 x htl
      have hr_len : r < rs.length := by omega
      rw [List.getD_eq_getElem _ _ hr_len]
      exact (hfold rs 0).2 _ (List.getElem_mem hr_len)
    refine ⟨(List.replicate (rs.getD r 0) true).length + 1 + t', ?_, ?_⟩
    · simp only [List.length_replicate]
      calc rs.getD r 0 + 1 + t'
          ≤ (rs.foldl max 0 + 1) + rem * (rs.foldl max 0 + 1) := Nat.add_le_add (by omega) ht'
        _ = (rem + 1) * (rs.foldl max 0 + 1) := by ring
    · have h1 : (if r = R + 1 then v else false) = false := if_neg (by omega)
      have h2 : (if r + 1 = R + 1 then false else false) = false := by split_ifs <;> rfl
      have hcfg : TM2.Cfg.mk (Γ := (ramToFinTM2 R prog).Γ) (Λ := (ramToFinTM2 R prog).Λ)
          (σ := (ramToFinTM2 R prog).σ)
          (some (Sum.inr ⟨R + 4, by omega⟩)) (if r = R + 1 then v else false)
          (fun k : RAMStk R => if k.val = 1 then out else []) =
          TM2.Cfg.mk (some (Sum.inr ⟨R + 4, by omega⟩)) (if r + 1 = R + 1 then false else false)
          (fun k : RAMStk R => if k.val = 1 then out else []) := by
        rw [h1, h2]
      rw [hcfg]
      exact hs0.trans hs1

/-- Full epilogue: writes `[rs.getD 0 0 ≠ 0]` to `kOut R`, clears all other stacks, halts. -/
theorem epilogue_spec (R : ℕ) (prog : RAMProg) (i_tm m_tm : List Bool) (rs : List ℕ)
    (hlen : rs.length = R + 1) (v : Bool) (B : ℕ) (hB : ∀ r, rs.getD r 0 ≤ B) :
    let out := [decide (rs.getD 0 0 ≠ 0)]
    ∃ t ≤ i_tm.length + m_tm.length + (R + 1) * (B + 1) + 4,
      StepTo (ramToFinTM2 R prog).step
        ⟨some (Sum.inr ⟨0, by omega⟩), v, ramState R i_tm rs m_tm⟩
        (haltList (ramToFinTM2 R prog) out) t := by
  let tm := ramToFinTM2 R prog
  let S0 := ramState R i_tm rs m_tm
  let outBit : Bool := decide (rs.getD 0 0 ≠ 0)
  let out := [outBit]
  -- Step 0: write outBit to kOut R
  have hs0 : StepTo tm.step ⟨some (Sum.inr ⟨0, by omega⟩), v, S0⟩
      ⟨some (Sum.inr ⟨1, by omega⟩), outBit, update S0 (kOut R) out⟩ 1 := by
    apply StepTo.single
    have hM0 : tm.m (Sum.inr ⟨0, by omega⟩) =
        TM2.Stmt.peek (kReg R 0) (fun _ o => o.isSome)
          (TM2.Stmt.push (kOut R) id (TM2.Stmt.goto fun _ => Sum.inr ⟨1, by omega⟩)) := by
      simp [tm, ramToFinTM2, compileEpilogue]
    have h0 : (S0 (kReg R 0)).head?.isSome = outBit := by
      simp only [S0, ramState_kReg, Nat.zero_mod, outBit]
      cases hval : rs.getD 0 0 <;> simp
    have hout0 : S0 (kOut R) = [] := ramState_kOut R i_tm rs m_tm
    change TM2.step tm.m ⟨some (Sum.inr ⟨0, by omega⟩), v, S0⟩ = _
    simp only [TM2.step, hM0, TM2.stepAux, id_eq, hout0, out]
    rw [h0]; rfl
  let S1 := update S0 (kOut R) out
  -- Step 1: clear kIn R
  have hM1 : tm.m (Sum.inr ⟨1, by omega⟩) =
      stmtClear (kIn R) (Sum.inr ⟨1, by omega⟩) (Sum.inr ⟨2, by omega⟩) := by
    simp [tm, ramToFinTM2, compileEpilogue]
  have hs1 := stmtClear_steps tm.m (kIn R) (Sum.inr ⟨1, by omega⟩) (Sum.inr ⟨2, by omega⟩) hM1
    i_tm outBit S1 (by dsimp only [S1, S0]; rw [update_of_ne (kIn_ne_kOut R), ramState_kIn])
  let S2 := update S1 (kIn R) []
  -- Step 2: clear kMemR R
  have hM2 : tm.m (Sum.inr ⟨2, by omega⟩) =
      stmtClear (kMemR R) (Sum.inr ⟨2, by omega⟩) (Sum.inr ⟨3, by omega⟩) := by
    simp [tm, ramToFinTM2, compileEpilogue]
  have hs2 := stmtClear_steps tm.m (kMemR R) (Sum.inr ⟨2, by omega⟩) (Sum.inr ⟨3, by omega⟩) hM2
    m_tm false S2 (by simp [S2, S1, S0, kMemR_ne_kIn R, kMemR_ne_kOut R, ramState_kMemR])
  let S3 := update S2 (kMemR R) []
  -- Step 3: clear all registers kReg R 0 .. kReg R R
  have hS3 : ∀ k : RAMStk R, S3 k = if k.val = 1 then out
      else if 9 + 0 ≤ k.val then List.replicate (rs.getD (k.val - 9) 0) true
      else [] := by
    intro k
    by_cases hko : k = kOut R
    · subst hko
      have hval : S3 (kOut R) = out := by
        dsimp only [S3, S2, S1]
        rw [update_of_ne (kMemR_ne_kOut R).symm, update_of_ne (kIn_ne_kOut R).symm, update_self]
      rw [hval]; simp [kOut]
    · have hk1 : k.val ≠ 1 := fun hv => hko (Fin.ext hv)
      simp only [hk1, ↓reduceIte]
      by_cases hkm : k = kMemR R
      · subst hkm; simp [S3, kMemR]
      · by_cases hki : k = kIn R
        · subst hki
          have hval : S3 (kIn R) = [] := by
            dsimp only [S3, S2]
            rw [update_of_ne hkm, update_self]
          rw [hval]; simp [kIn]
        · simp only [S3, S2, S1, update_of_ne hkm, update_of_ne hki, update_of_ne hko, S0, ramState]
          have hk0 : k.val ≠ 0 := fun hv => hki (Fin.ext hv)
          have hk4 : k.val ≠ 4 := fun hv => hkm (Fin.ext hv)
          simp only [hk0, hk4, ↓reduceIte, Nat.add_zero]
  obtain ⟨t_regs, ht_regs, hs3⟩ := epilogue_clearRegs R prog out rs hlen 0 (Nat.zero_le _) false S3 hS3
  -- Step 4: halt with var = false
  have hS_halt : (fun k : RAMStk R => if k.val = 1 then out else []) =
      (haltList tm out).stk := by
    funext k
    simp only [haltList, tm, ramToFinTM2]
    by_cases h : k = kOut R
    · subst h; simp only [kOut, ↓reduceIte, ↓reduceDIte]; rfl
    · have hk1 : k.val ≠ 1 := fun hv => h (Fin.ext hv)
      simp [h, hk1]
  have hs4 : StepTo tm.step
      ⟨some (Sum.inr ⟨R + 4, by omega⟩), if 0 = R + 1 then false else false,
        fun k : RAMStk R => if k.val = 1 then out else []⟩
      (haltList tm out) 1 := by
    apply StepTo.single
    have hM_halt : tm.m (Sum.inr ⟨R + 4, by omega⟩) = TM2.Stmt.load (fun _ => false) TM2.Stmt.halt := by
      simp only [tm, ramToFinTM2, compileEpilogue]
      have h1 : ¬ (R + 4 = 1) := by omega
      have h2 : ¬ (R + 4 = 2) := by omega
      simp [h1, h2]
    change some (TM2.stepAux (tm.m (Sum.inr ⟨R + 4, by omega⟩)) _ _) = _
    rw [hM_halt]
    simp only [TM2.stepAux]
    rw [hS_halt]
    rfl
  have hfold_le : rs.foldl max 0 ≤ B := by
    have haux : ∀ (l : List ℕ) (a : ℕ), a ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max a ≤ B := by
      intro l
      induction l with
      | nil => intro a ha _; exact ha
      | cons hd tl ihl =>
        intro a ha hl
        exact ihl (max a hd) (max_le ha (hl hd (List.mem_cons_self ..)))
          (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    refine haux rs 0 (Nat.zero_le _) fun x hx => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    rw [← List.getD_eq_getElem rs 0 hidx]
    exact hB idx
  refine ⟨1 + (i_tm.length + 1) + (m_tm.length + 1) + t_regs + 1, ?_,
    (((hs0.trans hs1).trans hs2).trans hs3).trans hs4⟩
  have hmul : (R + 1 - 0) * (rs.foldl max 0 + 1) ≤ (R + 1) * (B + 1) := by
    rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hfold_le 1)
  omega

/-- **Main Compiler Theorem (`ramProg_to_isPolyTime`)**:
Any `RAMProg` computing `f : α → Bool` under `evalRAMB` within polynomial fuel `pF` and polynomial
register bound `pB` yields `ComplexityTheory.IsPolyTime f`! -/
theorem ramProg_to_isPolyTime {α : Type} [BitstringEncoding α] (f : α → Bool)
    (R : ℕ) (prog : RAMProg) (pF pB : Polynomial ℕ)
    (hspec : ∀ a : α,
      let inp := BitstringEncoding.bitEncode a
      let L := inp.length
      ∃ k rs' m',
        evalRAMB R (pB.eval L) prog (pF.eval L) inp (List.replicate (R + 1) 0) [] = some (k, rs', m') ∧
        (∀ r, rs'.getD r 0 ≤ pB.eval L) ∧
        decide (rs'.getD 0 0 ≠ 0) = f a) :
    ComplexityTheory.IsPolyTime f := by
  let tm := ramToFinTM2 R prog
  let C_poly : Polynomial ℕ :=
    Polynomial.C 6 * pB ^ 2 + Polynomial.C 20 * pB + Polynomial.C (22 + progSize prog)
  let timePoly : Polynomial ℕ :=
    pF * C_poly + Polynomial.C (progSize prog) + Polynomial.X +
      Polynomial.C (R + 3) * (pB + Polynomial.C 1) + Polynomial.C 4
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun a => ?_
  }⟩
  let inp := BitstringEncoding.bitEncode a
  let L := inp.length
  have h_exists : ∃ t ≤ timePoly.eval L, StepTo tm.step (initList tm inp) (haltList tm [f a]) t := by
    obtain ⟨k, rs', m', heval, hrs'_B, hout⟩ := hspec a
    have ⟨_, hlen'⟩ := evalRAMB_inv R (pB.eval L) prog (pF.eval L) inp
      (List.replicate (R + 1) 0) [] k rs' m' heval
    rw [List.length_replicate] at hlen'
    have hinit : initList tm inp =
        ⟨some (Sum.inl (progEntry prog)), false, ramState R inp (List.replicate (R + 1) 0) []⟩ := by
      simp only [initList, tm, ramToFinTM2]
      congr 1; funext j
      by_cases hj : j = kIn R
      · subst hj; simp only [ramState_kIn, ↓reduceDIte]; rfl
      · simp only [hj, ↓reduceDIte, ramState]
        have hj0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
        simp only [hj0, ↓reduceIte]
        split_ifs with h4 h9
        · rfl
        · simp
        · rfl
    obtain ⟨i_tm', m_tm', v', t_prog, _, _, hi_len, hm_len, ht_prog, hs_prog⟩ :=
      compileProg_spec R (pB.eval L) prog tm.m Sum.inl (Sum.inr ⟨0, by omega⟩)
        (fun _ => rfl) (pF.eval L) inp inp [] [] (List.replicate (R + 1) 0)
        (List.length_replicate ..) (fun _ => rfl) (fun _ => rfl) false
        (C_poly.eval L) (by simp [C_poly]; omega) k rs' m' heval
    obtain ⟨t_epi, ht_epi, hs_epi⟩ :=
      epilogue_spec R prog i_tm' m_tm' rs' hlen' v' (pB.eval L) hrs'_B
    have hstep : StepTo tm.step (initList tm inp) (haltList tm [f a]) (t_prog + t_epi) := by
      rw [hinit]
      have h1 := hs_prog.trans hs_epi
      rwa [hout] at h1
    have htime : t_prog + t_epi ≤ timePoly.eval L := by
      have hB_le : i_tm'.length ≤ L + (pB.eval L + 1) := by
        have : max L (pB.eval L + 1) ≤ L + (pB.eval L + 1) := max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
        exact hi_len.trans this
      have hm_le : m_tm'.length ≤ pB.eval L + 1 := by
        simpa using hm_len
      have hfk : pF.eval L - k ≤ pF.eval L := Nat.sub_le _ _
      have h1 : (pF.eval L - k) * C_poly.eval L ≤ pF.eval L * C_poly.eval L :=
        Nat.mul_le_mul_right _ hfk
      have htime_eq : timePoly.eval L =
          pF.eval L * C_poly.eval L + progSize prog + L + (R + 3) * (pB.eval L + 1) + 4 := by
        simp [timePoly]
      rw [htime_eq]
      have hR3 : (R + 3) * (pB.eval L + 1) =
          (pB.eval L + 1) + (pB.eval L + 1) + (R + 1) * (pB.eval L + 1) := by ring
      omega
    exact ⟨t_prog + t_epi, htime, hstep⟩
  have hres : TM2OutputsInTime tm inp (some [f a]) (timePoly.eval L) :=
    (Classical.choose_spec h_exists).2.toTM2OutputsInTime (Classical.choose_spec h_exists).1
  have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
  change TM2OutputsInTime tm (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun [f a])) (timePoly.eval L)
  rw [hmap, hmap]
  exact hres

end FullMachine

end Erdos78CZ16

end

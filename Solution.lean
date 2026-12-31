module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import VerifyUpstream
public import Li.Complete

@[expose] public section

open Filter Real Computability Turing

namespace Erdos78Formalization

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def encodeBool (b : Bool) : List Bool := [b]

def encodeBitList (l : List Bool) : List Bool :=
  ((l.map encodeBool).map delimit).flatten

def encodeNatTriple (p : ℕ × ℕ × ℕ) : List Bool :=
  delimit (Computability.encodeNat p.1) ++
    (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)

def encodeUnaryTriple (p : List Bool × ℕ × ℕ) : List Bool :=
  delimit (encodeBitList p.1) ++
    (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)

def IsPolyTimeWeak (adj : List Bool × ℕ × ℕ → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime encodeUnaryTriple encodeBool adj)

def IsPolyTimeStrong (adj : ℕ × ℕ × ℕ → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime encodeNatTriple encodeBool adj)

def explicitGraph (adj : List Bool × ℕ × ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ adj (List.replicate n true, u, v)

def stronglyExplicitGraph (adj : ℕ × ℕ × ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v ↦ adj (n, u, v)

def NoHomogeneousSet {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  G.CliqueFree m ∧ Gᶜ.CliqueFree m

private theorem delimit_eq (l : List Bool) :
    delimit l = BitstringEncoding.delimit l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, BitstringEncoding.delimit, ih]

private theorem encodeBitList_eq (l : List Bool) :
    encodeBitList l = BitstringEncoding.bitEncode l := by
  have hmap : (l.map encodeBool).map delimit =
      (l.map (BitstringEncoding.bitEncode (α := Bool))).map BitstringEncoding.delimit := by
    have h1 : l.map encodeBool = l.map (BitstringEncoding.bitEncode (α := Bool)) := rfl
    rw [h1]
    exact List.map_congr_left fun x _ => delimit_eq x
  exact congrArg List.flatten hmap

private theorem encodeNatTriple_eq :
    encodeNatTriple = BitstringEncoding.toEncoding.encode (α := ℕ × ℕ × ℕ) := by
  funext p
  change delimit (Computability.encodeNat p.1) ++
      (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2) =
    BitstringEncoding.delimit (Computability.encodeNat p.1) ++
      (BitstringEncoding.delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)
  rw [delimit_eq, delimit_eq]

private theorem encodeUnaryTriple_eq :
    encodeUnaryTriple = BitstringEncoding.toEncoding.encode (α := List Bool × ℕ × ℕ) := by
  funext p
  change delimit (encodeBitList p.1) ++
      (delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2) =
    BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
      (BitstringEncoding.delimit (Computability.encodeNat p.2.1) ++ Computability.encodeNat p.2.2)
  rw [encodeBitList_eq, delimit_eq, delimit_eq]

theorem cohen :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTimeWeak adj ∧
      ∀ᶠ n in atTop,
        NoHomogeneousSet (explicitGraph adj n) ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊ := by
  rcases Audit78.cohenProof with ⟨C, hC, adj, hpt, hgraph⟩
  refine ⟨C, hC, adj, ?_, hgraph⟩
  unfold IsPolyTimeWeak
  rw [encodeUnaryTriple_eq]
  exact hpt

theorem li :
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTimeWeak adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (explicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  rcases Audit78.ordinaryProof with ⟨C, hC, adj, hpt, hgraph⟩
  refine ⟨C, hC, adj, ?_, hgraph⟩
  unfold IsPolyTimeWeak
  rw [encodeUnaryTriple_eq]
  exact hpt

theorem li_strongly_explicit :
    ∃ C > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTimeStrong adj ∧
      ∀ᶠ n in atTop, NoHomogeneousSet (stronglyExplicitGraph adj n) ⌈(log n) ^ C⌉₊ := by
  rcases Audit78.strongProof with ⟨C, hC, adj, hpt, hgraph⟩
  refine ⟨C, hC, adj, ?_, hgraph⟩
  unfold IsPolyTimeStrong
  rw [encodeNatTriple_eq]
  exact hpt

end Erdos78Formalization

end

module

public import Overlap

@[expose] public section

/-! A finite lower bound for quarter-balanced binary matrices. -/
namespace Overlap78
open Finset
variable {f : Cell → Bool} {S : Finset ℕ} {c : Bool}
def dense (f : Cell → Bool) (S : Finset ℕ) (c : Bool) (x : ℕ) :=
  S.card ≤ 2*(S.filter fun y => f (x,y) = c).card

theorem majority (f : Cell → Bool) (S : Finset ℕ) :
    ∃ c : Bool, ∃ X ⊆ S, S.card ≤ 2*X.card ∧ ∀ x ∈ X, dense f S c x := by
  classical
  have h := card_filter_add_card_filter_not (s:=S) (dense f S true)
  by_cases hh : S.card ≤ 2*(S.filter (dense f S true)).card
  · exact ⟨true,_,filter_subset _ _,hh,fun _ hm => (mem_filter.mp hm).2⟩
  refine ⟨false,S.filter (fun x => ¬dense f S true x),filter_subset _ _,by omega,?_⟩
  intro x hx
  have hn := (mem_filter.mp hx).2
  unfold dense at *
  have hsum := card_filter_add_card_filter_not (s:=S) (fun y => f (x,y) = true)
  simp only [Bool.not_eq_true] at hsum
  omega

theorem column {X B : Finset ℕ} (hB : B.card < S.card)
    (hd : ∀ x ∈ X, dense f S c x) :
    ∃ y ∈ S \ B, S.card*X.card ≤
      2*S.card*(X.filter fun x => f (x,y) = c).card + 2*B.card*X.card := by
  have ne : (S \ B).Nonempty := by
    apply card_pos.mp
    have := card_le_card_sdiff_add_card (s:=S) (t:=B)
    omega
  obtain ⟨y,hy,hmax⟩ := exists_max_image (S \ B)
    (fun y => (X.filter fun x => f (x,y) = c).card) ne
  refine ⟨y,hy,?_⟩
  have row (x : ℕ) (hx : x ∈ X) :
      S.card ≤ 2*((S \ B).filter fun y => f (x,y) = c).card + 2*B.card := by
    have hs : (S.filter fun y => f (x,y) = c) \ B ⊆
        (S \ B).filter fun y => f (x,y) = c := by
      intro z hz
      simp only [mem_sdiff,mem_filter] at *
      tauto
    have ha := card_le_card_sdiff_add_card (s:=S.filter fun y => f (x,y) = c) (t:=B)
    have hb := card_le_card hs
    have hc := hd x hx
    unfold dense at hc
    omega
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at tot
  have up := sum_le_sum hmax
  rw [sum_const,smul_eq_mul] at up
  have hu := up.trans (Nat.mul_le_mul_right _ (card_le_card (show S \ B ⊆ S from sdiff_subset)))
  simp only [card_filter] at tot hu ⊢
  rw [sum_comm] at tot
  nlinarith

theorem rectangle {l r : ℕ} (hl : l ≤ r) (hn : 2^(l+1)*(3*r) ≤ S.card) (hr : 0 < r)
    (f : Cell → Bool) :
    ∃ c : Bool, ∃ A ⊆ S, A.card = r ∧ (∀ x ∈ A, dense f S c x) ∧
      ∃ B ⊆ S, B.card = l ∧ ∀ x ∈ A, ∀ y ∈ B, f (x,y) = c := by
  obtain ⟨c,X,hX,hsize,hd⟩ := majority f S
  have build (i : ℕ) (hi : i ≤ l) : ∃ A ⊆ X, ∃ B ⊆ S, B.card = i ∧
      X.card + 2*r ≤ 2^i*(A.card + 2*r) ∧ ∀ x ∈ A, ∀ y ∈ B, f (x,y) = c := by
    induction i with
    | zero => exact ⟨X,Subset.rfl,∅,empty_subset _,by simp⟩
    | succ i ih =>
      obtain ⟨A,ha,B,hb,hc,hs,hm⟩ := ih (by omega)
      have hS : r < S.card := by
        have := Nat.mul_le_mul_right (3*r) (show 1 ≤ 2^(l+1) by exact Nat.one_le_pow _ _ (by decide))
        omega
      obtain ⟨y,hy,h⟩ := column (X:=A) (show B.card < S.card by omega)
        (fun x hx => hd x (ha hx))
      let U := A.filter fun x => f (x,y) = c
      have ub : A.card ≤ 2*U.card + 2*r := by
        have h1 := Nat.mul_le_mul (show 2*B.card ≤ 2*r by omega) (card_le_card (ha.trans hX))
        apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card by omega)
        unfold U
        nlinarith
      refine ⟨U,(filter_subset _ _).trans ha,insert y B,insert_subset (mem_sdiff.mp hy).1 hb,
        by rw [card_insert_of_notMem (mem_sdiff.mp hy).2,hc],?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact hs.trans (Nat.mul_le_mul_left _ (by omega))
      · intro x hx z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact (mem_filter.mp hx).2
        · exact hm x (mem_filter.mp hx).1 z hz
  obtain ⟨A,ha,B,hb,bc,sz,h⟩ := build l le_rfl
  have low : r ≤ A.card := by
    rw [pow_succ] at hn
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^l by positivity)
    nlinarith
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq low
  exact ⟨c,R,hR.trans (ha.trans hX),hc,fun x hx => hd x (ha (hR hx)),
    B,hb,bc,fun x hx => h x (hR hx)⟩

def score (f : Cell → Bool) (c : Bool) (A B : Finset ℕ) :=
  ∑ y ∈ B, (A.filter fun x => f (x,y) = c).card

theorem fill {A B : Finset ℕ} {r : ℕ} (ha : A.card = r) (hd : ∀ x ∈ A, dense f S c x)
    (hb : B ⊆ S) (hbr : B.card ≤ r) (hS : 2*r*r < S.card)
    (hr : 0 < r) (hm : ∀ x ∈ A, ∀ y ∈ B, f (x,y) = c) :
    ∃ T ⊆ S, T.card = r ∧ (r+B.card)*r ≤ 2*score f c A T := by
  have go (i : ℕ) (hi : B.card+i ≤ r) :
      ∃ T ⊆ S, T.card = B.card+i ∧ (T.card+B.card)*r ≤ 2*score f c A T := by
    induction i with
    | zero =>
      have z : score f c A B = B.card*r := by
        unfold score
        have h (y : ℕ) (hy : y ∈ B) : (A.filter fun x => f (x,y) = c).card = r :=
          (congrArg card (filter_true_of_mem (fun x hx => hm x hx y hy))).trans ha
        rw [sum_congr rfl h,sum_const,smul_eq_mul]
      exact ⟨B,hb,by simp,by rw [z]; nlinarith⟩
    | succ i ih =>
      obtain ⟨T,ht,hc,hs⟩ := ih (by omega)
      obtain ⟨y,hy,hyc⟩ := column (show T.card < S.card by nlinarith) hd
      rw [ha] at hyc
      have gain : r ≤ 2*(A.filter fun x => f (x,y) = c).card := by
        by_contra! h
        have := Nat.mul_le_mul_left S.card (Nat.succ_le_of_lt h)
        nlinarith
      refine ⟨insert y T,insert_subset (mem_sdiff.mp hy).1 ht,?_,?_⟩
      · rw [card_insert_of_notMem (mem_sdiff.mp hy).2,hc]; omega
      · unfold score at *
        rw [card_insert_of_notMem (mem_sdiff.mp hy).2,sum_insert (mem_sdiff.mp hy).2]
        nlinarith
  obtain ⟨T,ht,hc,hs⟩ := go (r-B.card) (by omega)
  rw [Nat.add_sub_of_le hbr] at hc
  exact ⟨T,ht,hc,by rwa [hc] at hs⟩

theorem forbidden {r l : ℕ} (hl : l ≤ r) (hl2 : r < 2*l)
    (hn : 2^(l+1)*(3*r) ≤ S.card) (hS : 2*r*r < S.card) :
    ¬ balance f S r := by
  intro hb
  have hr : 0 < r := by omega
  obtain ⟨c,A,ha,ca,hd,B,hB,hc,hm⟩ := rectangle hl hn hr f
  obtain ⟨T,ht,ct,high⟩ := fill ca hd hB (hc.trans_le hl) hS hr hm
  have low := hb A ha T ht ca ct (!c)
  have eq : score f c A T = ((A ×ˢ T).filter fun z => f z = c).card := by
    unfold score
    simp only [card_filter,sum_product]
    rw [sum_comm]
  have sum := card_filter_add_card_filter_not (s:=A ×ˢ T) (fun z => f z = c)
  rw [card_product,ca,ct] at sum
  rw [eq,hc] at high
  have same : ((A ×ˢ T).filter fun z => ¬ f z = c) =
      ((A ×ˢ T).filter fun z => f z = !c) := by
    ext z; simp only [mem_filter]; cases c <;> cases f z <;> simp
  rw [same] at sum
  nlinarith
#print axioms forbidden
end Overlap78

end

module

public import Mod2y68_Address

@[expose] public section

/-! One complete modular square, with disjoint input, output and scratch buffers. -/
namespace Erdos78CZ16

def round69 := RAMProg.whileNZ 36 (.seq addr68 cell67)
def keep69 (q : ℕ) := q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ 36 < q

theorem round69_spec (R B A Z U k r n f : ℕ) (c : Fin (3^r) → BinField k)
    (i : List Bool) (s : List ℕ) (m : List Bool)
    (hR : 40 ≤ R) (hl : s.length = R+1) (hr : RegsBound R B s)
    (h3 : s.getD 3 0 = 1) (h21 : s.getD 21 0 = 2)
    (h26 : s.getD 26 0 = U) (h27 : s.getD 27 0 = 3^k) (h28 : s.getD 28 0 = 0)
    (h36 : s.getD 36 0 = 3^r) (h37 : s.getD 37 0 = 3^r)
    (h38 : s.getD 38 0 = 2*3^k) (h39 : s.getD 39 0 = A) (h40 : s.getD 40 0 = Z) :
    let D := 3^r
    let W := 2*3^k
    (A+D*W ≤ Z ∨ Z+D*W ≤ A) → A+D*W ≤ U → Z+D*W ≤ U → U+W ≤ B →
    (∀ j : Fin D, MemBinField m (A+j.val*W) k (array66 k r c n j)) →
    (cost67 k+11)*D+1 ≤ f →
    ∃ g t u, evalRAMB R B round69 f i s m = some (g,t,u) ∧
      t.length = R+1 ∧ RegsBound R B t ∧ t.getD 36 0 = 0 ∧
      (∀ q, keep69 q → t.getD q 0 = s.getD q 0) ∧
      (∀ j : Fin D, MemBinField u (Z+j.val*W) k (array66 k r c (n+1) j)) ∧
      ∀ a, (a < Z ∨ Z+D*W ≤ a) → (a < U ∨ U+W ≤ a) → u.getD a false = m.getD a false := by
  intro D W sep ha hz hu src fuel
  have hw : 2 ≤ W := by
    have : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    unfold W; omega
  have bound (j : Fin D) : j.val*W+W ≤ D*W := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right W j.isLt
  let I := fun (l g : ℕ) (t : List ℕ) (u : List Bool) =>
    l ≤ D ∧ (cost67 k+11)*l+1 ≤ g ∧ t.length = R+1 ∧ RegsBound R B t ∧
    t.getD 36 0 = l ∧ (∀ q, keep69 q → t.getD q 0 = s.getD q 0) ∧
    (∀ j : Fin D, l ≤ j.val → MemBinField u (Z+(slot65 j).val*W) k
      (array66 k r c (n+1) (slot65 j))) ∧
    ∀ a, (a < Z ∨ Z+D*W ≤ a) → (a < U ∨ U+W ≤ a) → u.getD a false = m.getD a false
  have init : I D f s m := ⟨le_rfl,fuel,hl,hr,h36,fun _ _ => rfl,
    fun j h => False.elim (j.isLt.not_ge h),fun _ _ _ => rfl⟩
  suffices h : ∃ g t u, evalRAMB R B round69 f i s m = some (g,t,u) ∧ I 0 (g+1) t u by
    obtain ⟨g,t,u,e,_,_,l,b,c0,keep,done,out⟩ := h
    refine ⟨g,t,u,e,l,b,c0,keep,?_,out⟩
    intro j
    obtain ⟨q,hq⟩ := (slots66 r).surjective j
    subst j
    exact done q (Nat.zero_le _)
  refine evalRAMB_whileNZ_bounded R B 36 (.seq addr68 cell67) i I ?_ ?_ D f s m init
  · rintro g t u ⟨_,hg,_,_,cnt,_⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 36 < R+1)],by omega⟩
  · rintro l g t u ⟨hld,hg,len,br,cnt,keep,done,out⟩
    rw [Nat.mul_succ] at hg
    let j : Fin D := ⟨l,hld⟩
    have bj := bound j
    have bz := bound (slot65 j)
    change l*W+W ≤ D*W at bj
    have kp (q : ℕ) (hq : keep69 q) := keep q hq
    obtain ⟨v,e,lv,bv,cv,av,av2,zv,flag,kv⟩ :=
      addr68_spec R B A Z D W l t i u hR len br hld hw (by omega) (by omega)
        ((kp 3 (by unfold keep69; omega)).trans h3) ((kp 28 (by unfold keep69; omega)).trans h28)
        cnt ((kp 37 (by unfold keep69; omega)).trans h37) ((kp 38 (by unfold keep69; omega)).trans h38)
        ((kp 39 (by unfold keep69; omega)).trans h39) ((kp 40 (by unfold keep69; omega)).trans h40)
    have pres (q : ℕ) (hq : keep69 q) : v.getD q 0 = s.getD q 0 := by
      rw [kv q (by unfold keep69 at hq; omega) (by unfold keep69 at hq; omega)
        (by unfold keep69 at hq; omega) (by unfold keep69 at hq; omega) (by unfold keep69 at hq; omega),keep q hq]
    have read : MemBinField u (A+l*W) k (array66 k r c n j) := by
      intro b
      have bl : b.val < W := b.isLt
      rw [out _ (by omega) (by omega)]
      exact src j b
    have eqW : 2*3^k = W := rfl
    obtain ⟨p,w,y,ec,lw,bw,kw,write,frame⟩ :=
      cell67_spec R B (Z+(slot65 j).val*W) (A+l*W) U k D (array66 k r c n) j i v u
        (by omega) lv bv (by omega) (by omega) hu (by omega) (by omega) (by omega) (by omega)
        zv av av2 ((pres 26 (by unfold keep69; omega)).trans h26)
        ((pres 27 (by unfold keep69; omega)).trans h27) ((pres 28 (by unfold keep69; omega)).trans h28)
        ((pres 21 (by unfold keep69; omega)).trans h21) ((pres 3 (by unfold keep69; omega)).trans h3) flag read
    let rem := p+0+(g-1-(9+cost67 k))
    have run := budget50 (seq50 e ec) (show 9+cost67 k ≤ g-1 by omega)
    refine ⟨by rw [Nat.mod_eq_of_lt (by omega : 36 < R+1),cnt]; omega,by omega,rem-1,w,y,
      by rw [show rem-1+1 = rem by unfold rem; omega]; exact run,by omega,by unfold rem; omega,
      lw,bw,(kw 36 (by unfold keep67; omega)).trans cv,?_,?_,?_⟩
    · intro q hq
      exact (kw q (by unfold keep67; unfold keep69 at hq; omega)).trans (pres q hq)
    · intro q hq
      by_cases he : q = j
      · subst q
        rw [write66]
        exact write
      have ne : (slot65 q).val ≠ (slot65 j).val :=
        fun h => he ((slots66 r).injective (Fin.ext h))
      have bq := bound (slot65 q)
      have gap : (slot65 q).val*W+W ≤ (slot65 j).val*W ∨
          (slot65 j).val*W+W ≤ (slot65 q).val*W := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact Or.inl (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right W h)
        · exact Or.inr (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right W h)
      intro b
      have bl : b.val < W := b.isLt
      rw [frame _ (by omega) (by omega)]
      exact done q (by have : q.val ≠ l := fun h => he (Fin.ext h); omega) b
    · intro a h1 h2
      rw [frame _ (by omega) h2,out _ h1 h2]

#print axioms round69_spec
end Erdos78CZ16


end

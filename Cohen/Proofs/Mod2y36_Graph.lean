module

public import FormalConjecturesUtil
public import Mod2y35_Joint
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort

@[expose] public section


/-! Conditional reduction from rectangular dispersion to the Cohen graph bound. -/
namespace Erdos78CZ16

theorem ordered_rectangle {N m a b : ℕ} (h : a+b ≤ m)
    (s : Finset (Fin N)) (hs : s.card = m) :
    ∃ A B : Finset (Fin N), A.card = a ∧ B.card = b ∧
      (∀ x ∈ A, x ∈ s) ∧ (∀ y ∈ B, y ∈ s) ∧ ∀ x ∈ A, ∀ y ∈ B, x < y := by
  let f := s.orderEmbOfFin hs
  let i : Fin a ↪ Fin m := ⟨fun x => ⟨x.val,by omega⟩,by
    intro x y e; exact Fin.ext (congrArg (@Fin.val m) e)⟩
  let j : Fin b ↪ Fin m := ⟨fun x => ⟨a+x.val,by omega⟩,by
    intro x y e; exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val m) e))⟩
  refine ⟨Finset.univ.map (i.trans f.toEmbedding),Finset.univ.map (j.trans f.toEmbedding),
    by simp,by simp,?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem hs (i z)
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    exact s.orderEmbOfFin_mem hs (j z)
  · intro x hx y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    apply f.strictMono (show i z < j v from ?_)
    change z.val < a+v.val
    omega

theorem rectangle_to_graph {N m a b : ℕ} {X Z : Type} [DecidableEq X] [DecidableEq Z]
    (left : Fin N ↪ X) (right : Fin N ↪ Z) (color : X → Z → Bool)
    (h : a+b ≤ m)
    (hd : ∀ A : Finset X, A.card = a → ∀ B : Finset Z, B.card = b →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, color x y = c)
    (adj : List Bool × ℕ × ℕ → Bool)
    (horacle : ∀ x y : Fin N, x < y →
      adj (List.replicate N true,x.val,y.val) = color (left x) (right y) ∧
      adj (List.replicate N true,y.val,x.val) = color (left x) (right y)) :
    let G := SimpleGraph.fromRel fun x y : Fin N =>
      adj (List.replicate N true,x.val,y.val) = true
    G.CliqueFree m ∧ Gᶜ.CliqueFree m := by
  intro G
  have both (s : Finset (Fin N)) (hs : s.card = m) (c : Bool) :
      ∃ x ∈ s, ∃ y ∈ s, x < y ∧ (G.Adj x y ↔ c = true) := by
    obtain ⟨A,B,ha,hb,hA,hB,lt⟩ := ordered_rectangle h s hs
    obtain ⟨u,hu,v,hv,hc⟩ := hd (A.map left) (by simpa using ha)
      (B.map right) (by simpa using hb) c
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    have hxy := lt x hx y hy
    obtain ⟨h1,h2⟩ := horacle x y hxy
    refine ⟨x,hA x hx,y,hB y hy,hxy,?_⟩
    simp only [G,SimpleGraph.fromRel_adj,h1,h2,hc,or_self]
    exact and_iff_right (ne_of_lt hxy)
  constructor
  · intro s hs
    obtain ⟨hc,he⟩ := hs
    obtain ⟨x,hx,y,hy,lt,hxy⟩ := both s he false
    exact Bool.false_ne_true (hxy.mp (hc hx hy lt.ne))
  · intro s hs
    obtain ⟨hc,he⟩ := hs
    obtain ⟨x,hx,y,hy,lt,hxy⟩ := both s he true
    exact (hc hx hy lt.ne).2 (hxy.mpr rfl)


open Filter Real ComplexityTheory

structure GraphInstance (N m : ℕ) (adj : List Bool × ℕ × ℕ → Bool) where
  X : Type
  Z : Type
  left : Fin N ↪ X
  right : Fin N ↪ Z
  color : X → Z → Bool
  a : ℕ
  b : ℕ
  size : a+b ≤ m
  disperses : ∀ A : Finset X, A.card = a → ∀ B : Finset Z, B.card = b →
    ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, color x y = c
  computes : ∀ x y : Fin N, x < y →
    adj (List.replicate N true,x.val,y.val) = color (left x) (right y) ∧
    adj (List.replicate N true,y.val,x.val) = color (left x) (right y)

theorem cohen_of_instances (C : ℝ) (hC : 0 < C)
    (adj : List Bool × ℕ × ℕ → Bool) (ht : IsPolyTime adj)
    (hi : ∀ᶠ N : ℕ in atTop, Nonempty (GraphInstance N
      ⌈(2 : ℝ) ^ (log (log N)) ^ C⌉₊ adj)) :
    ∃ D > (0 : ℝ), ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          f (List.replicate N true,x.val,y.val) = true
        let m := ⌈(2 : ℝ) ^ (log (log N)) ^ D⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m := by
  classical
  refine ⟨C,hC,adj,ht,?_⟩
  filter_upwards [hi] with N h
  obtain ⟨I⟩ := h
  exact rectangle_to_graph I.left I.right I.color I.size I.disperses adj I.computes

end Erdos78CZ16

end

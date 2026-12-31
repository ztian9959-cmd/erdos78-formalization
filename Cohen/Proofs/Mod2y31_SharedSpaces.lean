module

public import Mod2y30_InnerBits

@[expose] public section

namespace Erdos78CZ16

noncomputable def bitError (m g : ℕ) := 2*(m:ℝ)*(2:ℝ)^(-(g:ℝ))

theorem transport_native {S X O : Type} [Fintype S] [Fintype X] [Fintype O]
    [Nonempty S] [Nonempty O] [DecidableEq S] [DecidableEq O]
    {i w m K g bound : ℕ}
    (hs : Fintype.card S = 2^seedWidth (2*3^i))
    (hx : Fintype.card X = 2^w) (ho : Fintype.card O = 2^m)
    (hw : 0 < w) (hd : 2*3^i ∣ w) (hb : w ≤ bound)
    (h : ∀ d ≤ bound, BitsExtBound i d m K g) :
    ∃ E : S → X → O, IsStrongSeededExt E K (bitError m g) := by
  obtain ⟨d,hd⟩ := hd
  cases d with
  | zero => simp [hd] at hw
  | succ d =>
    have hle : d ≤ bound := by
      have h1 : d+1 ≤ w := hd.symm ▸ Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨E,hE⟩ := h d hle
    let s : S ≃ (Fin (seedWidth (2*3^i)) → ZMod 2) :=
      Fintype.equivOfCardEq (by rw [hs,Fintype.card_fun,Fintype.card_fin,ZMod.card])
    let x : X ≃ (Fin (d+1) → BinField i) :=
      Fintype.equivOfCardEq (by rw [hx,hd,Fintype.card_fun,Fintype.card_fin,binField_card,pow_mul])
    let o : (Fin m → Bool) ≃ O :=
      Fintype.equivOfCardEq (by rw [ho,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
    exact ⟨_, strong_relabel s x o hE⟩

theorem inner_spaces (k : ℕ) (hk : 46 ≤ k) :
    let n := outerN k
    let a := seedWidth (wideField k)
    let w := wideField k * 2^(outerDx k)
    a ≤ n^32 ∧ n ∣ w ∧ n ∣ n^32 ∧ n ∣ n^40 := by
  intro n a w
  have hn : 2^33 ≤ n := inner_large k hk
  have hp : 0 < n := by omega
  have hdiv : n ∣ wideField k :=
    Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (show k ≤ 7*k by omega))
  refine ⟨?_,dvd_mul_of_dvd_left hdiv _,dvd_pow_self _ (by decide),dvd_pow_self _ (by decide)⟩
  have hh : 16*n^28 ≤ n^29 := by
    rw [show 29=28+1 by decide,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (inner_seed_sizes k).1.trans (hh.trans (Nat.pow_le_pow_right hp (by decide)))

theorem four_shared_extractors {X Y P D R : Type}
    [Fintype X] [Fintype Y] [Fintype P] [Fintype D] [Fintype R]
    [Nonempty P] [Nonempty D] [Nonempty R] [DecidableEq P] [DecidableEq D] [DecidableEq R]
    (k : ℕ) (hk : 46 ≤ k)
    (hx : Fintype.card X = 2^(wideField k * 2^(outerDx k)))
    (hy : Fintype.card Y = 2^((outerN k)^40))
    (hp : Fintype.card P = 2^seedWidth (wideField k))
    (hd : Fintype.card D = 2^((outerN k)^32-seedWidth (wideField k)))
    (hr : Fintype.card R = 2^seedWidth (outerN k)) :
    let n := outerN k
    let r := seedWidth n
    let g := n/10
    ∃ (W : P → X → R) (Q : R → P × D → R) (V : R → X → R) (G : R → Y → P × D),
      IsStrongSeededExt W ((n^38:ℕ):ℝ) (bitError r (g+r*n+2)) ∧
      IsStrongSeededExt Q ((n^10:ℕ):ℝ) (bitError r g) ∧
      IsStrongSeededExt V ((n^38:ℕ):ℝ) (bitError r g) ∧
      IsStrongSeededExt G ((n^38:ℕ):ℝ) (bitError (n^32) g) := by
  intro n r g
  obtain ⟨ha,hxdiv,hqdiv,hydiv⟩ := inner_spaces k hk
  have hc : Fintype.card (P × D) = 2^(n^32) := by
    rw [Fintype.card_prod,hp,hd,← pow_add,Nat.add_sub_of_le ha]
  have hn : 0 < n := by unfold n outerN; positivity
  have hw : 0 < wideField k * 2^(outerDx k) := by unfold wideField; positivity
  have h1 := (le_max_left _ _).trans (degree_envelope k hk)
  have h2 := (le_max_right _ _).trans (degree_envelope k hk)
  have h3 := (Nat.pow_le_pow_right hn (by decide : 32 ≤ 40)).trans h2
  have h := four_native_extractors k hk
  obtain ⟨W,hW⟩ := transport_native (i := 7*k) hp hx hr hw (dvd_mul_right _ _) h1
    (fun d hD => (h d hD).1)
  obtain ⟨Q,hQ⟩ := transport_native (i := k) hr hc hr (by positivity) hqdiv h3
    (fun d hD => (h d hD).2.2.1)
  obtain ⟨V,hV⟩ := transport_native (i := k) hr hx hr hw hxdiv h1
    (fun d hD => (h d hD).2.1)
  obtain ⟨G,hG⟩ := transport_native (i := k) hr hy hc (by change 0 < n^40; positivity) hydiv h2
    (fun d hD => (h d hD).2.2.2)
  exact ⟨W,Q,V,G,hW,hQ,hV,hG⟩

end Erdos78CZ16

end

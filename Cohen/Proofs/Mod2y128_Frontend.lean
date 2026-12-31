module

public import Mod2y127_Ordered

@[expose] public section

/-! Reduce both obligations of cohen49 to one ordered, initialized RAM computation. -/
namespace Erdos78CZ16
open BitstringEncoding Polynomial Filter ComplexityTheory

def front128 (p : RAMProg) := dispatch125 (.seq vertices126 (ordered127 p))
noncomputable def cost128 (P : Polynomial ℕ) := 30*space108+29+P

def core128 (R : ℕ) (p : RAMProg) (P : Polynomial ℕ) : Prop :=
  ∀ (xs : List Bool) (u v : ℕ),
    let i := bitEncode (xs,u,v)
    let N := xs.length
    let y := v % 2^Nat.clog 2 N
    let B := space108.eval i.length
    68 ≤ scaleM N → u < y → y < N →
    ∀ s : List ℕ, outer117 R (scaleK N) s → RegsBound R B s →
      s.getD 14 0 = size57 (scaleK N) → s.getD 3 0 = 1 →
      s.getD 7 0 = scaleK N → s.getD 8 0 = outerDx (scaleK N) →
      s.getD 13 0 = scaleM N → s.getD 10 0 = N →
      s.getD 16 0 = u → s.getD 18 0 = y →
      ∃ f t m, evalRAMB R B p (P.eval i.length) i s [] = some (f,t,m) ∧
        (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = explicitAdjCore N u y

theorem front128_spec {R : ℕ} {p : RAMProg} {P : Polynomial ℕ}
    (hr : 22 ≤ R) (core : core128 R p P) (xs : List Bool) (u v : ℕ) :
    let N := xs.length
    let y := v % 2^Nat.clog 2 N
    ∃ f t m, run49 R (front128 p) (time125 (cost128 P)) space108 (xs,u,v) = some (f,t,m) ∧
      (∀ j, t.getD j 0 ≤ space108.eval (bitEncode (xs,u,v)).length) ∧
      decide (t.getD 0 0 ≠ 0) =
        if 68 ≤ scaleM N then (if u < y ∧ y < N then explicitAdjCore N u y else false) else false := by
  intro N y
  let i := bitEncode (xs,u,v)
  let B := space108.eval i.length
  apply dispatch125_spec R (.seq vertices126 (ordered127 p)) (cost128 P) xs u v (by omega)
  intro hm s out bs sz one k d a cur n
  obtain ⟨_,q,e,lq,bq,ok,left,right,kq⟩ :=
    vertices126_spec R xs u v s hr out.1 bs cur n one
  have go : ∀ z : List ℕ, z.length = R+1 → RegsBound R B z →
      z.getD 16 0 = u → z.getD 18 0 = y →
      (∀ j, stable127 j → z.getD j 0 = q.getD j 0) →
      u < y → y < N →
      ∃ f t m, evalRAMB R B p (P.eval i.length) i z [] = some (f,t,m) ∧
        (∀ j, t.getD j 0 ≤ B) ∧ decide (t.getD 0 0 ≠ 0) = explicitAdjCore N u y := by
    intro z lz bz xz yz kz hxy hy
    have keep (j : ℕ) (lo : 1 ≤ j) (hi : j < 16) (ne : j ≠ 9) :
        z.getD j 0 = s.getD j 0 :=
      (kz j ⟨by omega,by omega⟩).trans (kq j ⟨ne,Or.inl hi⟩)
    rcases out with ⟨_,h1,h2,h4,h15⟩
    apply core xs u v hm hxy hy z _ bz _ _ _ _ _ _ xz yz
    · exact ⟨lz,
        (keep 1 (by decide) (by decide) (by decide)).trans h1,
        (keep 2 (by decide) (by decide) (by decide)).trans h2,
        (keep 4 (by decide) (by decide) (by decide)).trans h4,
        (keep 15 (by decide) (by decide) (by decide)).trans h15⟩
    · exact (keep 14 (by decide) (by decide) (by decide)).trans sz
    · exact (keep 3 (by decide) (by decide) (by decide)).trans one
    · exact (keep 7 (by decide) (by decide) (by decide)).trans k
    · exact (keep 8 (by decide) (by decide) (by decide)).trans d
    · exact (keep 13 (by decide) (by decide) (by decide)).trans a
    · exact (keep 10 (by decide) (by decide) (by decide)).trans n
  obtain ⟨_,t,m,r,bt,ans⟩ := ordered127_spec (F:=P.eval i.length) p q i (by omega) lq bq
    ((kq 3 (by unfold keep126; decide)).trans one)
    ((kq 10 (by unfold keep126; decide)).trans n) ok left right (explicitAdjCore N u y)
    (fun hxy hy z l b x y' keep => go z l b x y' keep hxy hy)
  have fuel : 30*B+23+(P.eval i.length+6) ≤ (cost128 P).eval i.length := by
    simp only [cost128,eval_add,eval_mul,eval_ofNat,B]
    omega
  exact ⟨_,t,m,seqBudget50 e r fuel,bt,ans⟩

open Real in
theorem cohen128 {R : ℕ} {p : RAMProg} {P : Polynomial ℕ}
    (hr : 22 ≤ R) (core : core128 R p P) :
    ∃ C > (0:ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ N : ℕ in atTop,
        let G := SimpleGraph.fromRel fun x y : Fin N =>
          adj (List.replicate N true,x.val,y.val) = true
        let m := ⌈(2:ℝ)^(log (log N))^C⌉₊
        G.CliqueFree m ∧ Gᶜ.CliqueFree m := by
  apply cohen49 R (front128 p) (time125 (cost128 P)) space108
  · rintro ⟨xs,u,v⟩
    obtain ⟨f,t,m,e,b,_⟩ := front128_spec hr core xs u v
    exact ⟨f,t,m,e,b⟩
  · filter_upwards [eventually_scaleM_ge_68] with N hm
    intro x y _
    obtain ⟨_,_,_,e,_,ans⟩ := front128_spec hr core (List.replicate N true) x.val y.val
    rw [out49,e]
    have hy := y.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) N)
    simp only [List.length_replicate,Nat.mod_eq_of_lt hy,if_pos hm,y.isLt,and_true] at ans
    exact ans

#print axioms front128_spec
#print axioms cohen128
end Erdos78CZ16

end

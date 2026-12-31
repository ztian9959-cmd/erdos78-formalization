module

public import Mod2y131_TowerEval
public import Mod2y74_Next

@[expose] public section

/-! Collect all `M` PV coordinates into a contiguous memory array `[dst, dst + M * (2 * 3^k))`,
combining `advance73` (j = 0), `next74` (j = 1 .. M - 1), and `progMemCopy`.
Connects directly to `coords114_towerMem118` and `tower114_eval131`. -/
namespace Erdos78CZ16

def pvCopy132 : RAMProg :=
  .seq (progAdd 23 38 28)
  (.seq (progMemCopy 46 42 23 24 25 3)
        (progAdd 46 46 38))

def pvLoopBody132 : RAMProg :=
  .seq next74 (.seq pvCopy132 (progSub 47 47 3))

/-- Collect all `M ≥ 1` PV coordinates into `[dst, dst + M * (2 * 3^k))`.
Input registers match `eval72`/`next74` (`r3=1, r21=2, r26=U, r27=3^k, r28=0,
r36=3^r, r37=3^r, r38=2*3^k, r39/r40=buf71, r41=0, r42=U+2*3^k, r43=X0, r44=U+4*3^k, r45=d`),
plus `r46 = dst` and `r47 = M - 1`.
Preserves all registers `q < 23`, `q ∈ {26,27,28,37,38,42,43,44,45}`, and `q > 47`,
and all memory outside `[L, U + 3*(2*3^k)) ∪ [dst, dst + M*(2*3^k))`. -/
def pvCollect132 : RAMProg :=
  .seq eval72 (.seq pvCopy132 (.whileNZ 47 pvLoopBody132))

def pvCopyCost132 (k : ℕ) : ℕ := 7 * (2 * 3 ^ k) + 3

def pvCollectCost132 (k r d M : ℕ) : ℕ :=
  cost72 k r 0 + pvCopyCost132 k + (M - 1) * (2 + cost72 k r d + pvCopyCost132 k + 3) + 1

private theorem pvCopy132_spec (R B dst U k : ℕ) (z : BinField k)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 47 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs) (hB1 : 1 ≤ B)
    (h3 : rs.getD 3 0 = 1) (h28 : rs.getD 28 0 = 0) (h38 : rs.getD 38 0 = 2 * 3 ^ k)
    (h42 : rs.getD 42 0 = U + 2 * 3 ^ k) (h46 : rs.getD 46 0 = dst)
    (hdisj : dst + 2 * 3 ^ k ≤ U + 2 * 3 ^ k ∨ U + 2 * 3 ^ k + 2 * 3 ^ k ≤ dst)
    (hcap_d : dst + 2 * 3 ^ k ≤ B) (hcap_u : U + 2 * 3 ^ k + 2 * 3 ^ k ≤ B)
    (hm_z : MemBinField m (U + 2 * 3 ^ k) k z) :
    ∃ rem rs' m',
      evalRAMB R B pvCopy132 (pvCopyCost132 k) i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      rs'.getD 46 0 = dst + 2 * 3 ^ k ∧
      (∀ q, q < 23 ∨ (25 < q ∧ q < 46) ∨ 46 < q → rs'.getD q 0 = rs.getD q 0) ∧
      MemBinField m' dst k z ∧
      ∀ addr, addr < dst ∨ dst + 2 * 3 ^ k ≤ addr → m'.getD addr false = m.getD addr false := by
  set W := 2 * 3 ^ k
  have e1 := evalRAMB_add (d:=23) (a:=38) (b:=28) (f:=0) (i:=i) (m:=m)
    (by omega) (by omega) (by omega) hb
  rw [h38, h28, Nat.add_zero] at e1
  let s1 := rs.set 23 W
  have l1 : s1.length = R + 1 := by simp [s1, hl]
  have b1 : RegsBound R B s1 := regsBound_set hb 23 W (by omega)
  obtain ⟨_, s2, m2, e2, _, l2, b2, _, k2, hm2_cp, hm2_fr⟩ :=
    progMemCopy_spec R B 46 42 23 24 25 3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun q => q < 23 ∨ 25 < q) (by decide) (by decide) (by decide)
      dst (U + W) W (7 * W + 1) hdisj i s1 m l1 b1 (by omega) hB1
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h46)
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h42)
      (getD_set_eq_of_lt _ _ _ (by omega))
      ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h3) le_rfl
  have hs2_46 : s2.getD 46 0 = dst := (k2 46 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h46)
  have hs2_38 : s2.getD 38 0 = W := (k2 38 (by omega)).trans ((getD_set_ne_of_ne _ _ _ _ (by decide)).trans h38)
  have e3 := evalRAMB_add (d:=46) (a:=46) (b:=38) (f:=0) (i:=i) (m:=m2)
    (by omega) (by omega) (by omega) b2
  rw [hs2_46, hs2_38] at e3
  let s3 := s2.set 46 (dst + W)
  have l3 : s3.length = R + 1 := by simp [s3, l2]
  have b3 : RegsBound R B s3 := regsBound_set b2 46 (dst + W) hcap_d
  have hrun := budget50 (F := pvCopyCost132 k) (seq50 e1 (seq50 e2 e3)) (by unfold pvCopyCost132; dsimp only [W]; omega)
  refine ⟨_, s3, m2, hrun, l3, b3, getD_set_eq_of_lt _ _ _ (by omega), ?_, ?_, hm2_fr⟩
  · intro q hq
    exact (getD_set_ne_of_ne _ _ _ _ (by omega)).trans <|
      (k2 q (by omega)).trans (getD_set_ne_of_ne _ _ _ _ (by omega))
  · intro idx
    rw [hm2_cp idx.val idx.isLt]
    exact hm_z idx

theorem pvCollect132_spec (R B L U X0 dst k r d M f : ℕ) (hM : 1 ≤ M)
    (c : Fin (3 ^ r) → BinField k) (x : BinField k)
    (i : List Bool) (rs : List ℕ) (m : List Bool)
    (hR : 47 ≤ R) (hl : rs.length = R + 1) (hb : RegsBound R B rs)
    (h3 : rs.getD 3 0 = 1) (h21 : rs.getD 21 0 = 2)
    (h26 : rs.getD 26 0 = U) (h27 : rs.getD 27 0 = 3 ^ k) (h28 : rs.getD 28 0 = 0)
    (h36 : rs.getD 36 0 = 3 ^ r) (h37 : rs.getD 37 0 = 3 ^ r)
    (h38 : rs.getD 38 0 = 2 * 3 ^ k) (h41 : rs.getD 41 0 = 0)
    (h42 : rs.getD 42 0 = U + 2 * 3 ^ k) (h43 : rs.getD 43 0 = X0)
    (h44 : rs.getD 44 0 = U + 2 * 3 ^ k + 2 * 3 ^ k) (h45 : rs.getD 45 0 = d)
    (h46 : rs.getD 46 0 = dst) (h47 : rs.getD 47 0 = M - 1)
    (buf : buf71 L U (3 ^ r) (2 * 3 ^ k) rs)
    (hu : U + 3 * (2 * 3 ^ k) ≤ B) (hdst_B : dst + M * (2 * 3 ^ k) ≤ B)
    (hx : X0 + 2 * 3 ^ k ≤ L)
    (hdisj_dL : dst + M * (2 * 3 ^ k) ≤ L ∨ U + 3 * (2 * 3 ^ k) ≤ dst)
    (hdisj_dX : dst + M * (2 * 3 ^ k) ≤ X0 ∨ X0 + 2 * 3 ^ k ≤ dst)
    (mx : MemBinField m X0 k x)
    (src : arr71 k r 0 c rs m)
    (hf : pvCollectCost132 k r d M ≤ f) :
    ∃ rem rs' m',
      evalRAMB R B pvCollect132 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (∀ q, q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ q = 37 ∨ q = 38 ∨ (42 ≤ q ∧ q ≤ 45) ∨ 47 < q →
        rs'.getD q 0 = rs.getD q 0) ∧
      (∀ j : Fin M, MemBinField m' (dst + j.val * (2 * 3 ^ k)) k
        ((pvEval (binFieldBinomial k r) (2 ^ d) M
          (∑ l, Polynomial.C (c l) * Polynomial.X ^ l.val) x).2 j)) ∧
      ∀ addr, (addr < L ∨ U + 3 * (2 * 3 ^ k) ≤ addr) →
              (addr < dst ∨ dst + M * (2 * 3 ^ k) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  set W := 2 * 3 ^ k
  have hW_pos : 2 ≤ W := by
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    dsimp only [W]; omega
  have hB1 : 1 ≤ B := by omega
  have h1W_le : W ≤ M * W := by
    have := Nat.mul_le_mul_right W hM; simpa using this
  have hLU : L ≤ U := by obtain ⟨h1, _, _, h4, _⟩ := buf; omega
  have hkeep71 : ∀ q, q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ q = 37 ∨ q = 38 ∨ 42 ≤ q → keep71 q := by
    intro q hq; unfold keep71 keep69; omega
  -- 1. Evaluate coordinate j = 0 via advance73
  obtain ⟨_, s1, m1, e1, l1, b1, k1, buf1, arr1, hm1_0, hm1_fr⟩ :=
    advance73 R B L U X0 k r d M (cost72 k r 0) 0 0 ⟨0, hM⟩ (by simp) c x i rs m
      (by omega) hl hb h3 h21 h26 h27 h28 h36 h37 h38 h41 h42 h43 h44 buf hu hx mx src le_rfl
  -- 2. Copy coordinate 0 to dst
  obtain ⟨_, s2, m2, e2, l2, b2, hs2_46, k2, hm2_0, hm2_fr⟩ :=
    pvCopy132_spec R B dst U k _ i s1 m1 hR l1 b1 hB1
      ((k1 3 (hkeep71 _ (by omega))).trans h3)
      ((k1 28 (hkeep71 _ (by omega))).trans h28)
      ((k1 38 (hkeep71 _ (by omega))).trans h38)
      ((k1 42 (hkeep71 _ (by omega))).trans h42)
      ((k1 46 (hkeep71 _ (by omega))).trans h46)
      (by rcases hdisj_dL with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by omega) (by omega) hm1_0
  have ks2 : ∀ q, q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ q = 37 ∨ q = 38 ∨ (42 ≤ q ∧ q ≤ 45) ∨ 47 ≤ q →
      s2.getD q 0 = rs.getD q 0 := by
    intro q hq
    exact (k2 q (by omega)).trans (k1 q (hkeep71 q (by omega)))
  have buf2 : buf71 L U (3 ^ r) W s2 := by
    unfold buf71 at buf1 ⊢
    rw [k2 39 (by omega), k2 40 (by omega)]
    exact buf1
  have arr2 : arr71 k r (d * 0) c s2 m2 := by
    intro l idx
    rw [k2 39 (by omega)]
    obtain ⟨la, _, _, ha, _⟩ := buf1
    have hl_le : (l.val + 1) * (2 * 3 ^ k) ≤ 3 ^ r * (2 * 3 ^ k) := Nat.mul_le_mul_right (2 * 3 ^ k) l.isLt
    have hl_mul : l.val * (2 * 3 ^ k) + 2 * 3 ^ k = (l.val + 1) * (2 * 3 ^ k) := by ring
    have hpos1 : L ≤ s1.getD 39 0 + l.val * (2 * 3 ^ k) + idx.val := by omega
    have hpos2 : s1.getD 39 0 + l.val * (2 * 3 ^ k) + idx.val < U := by omega
    rw [hm2_fr _ (by rcases hdisj_dL with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
    exact arr1 l idx
  -- 3. Loop for remaining M - 1 coordinates (j = 1 .. M - 1)
  set C := 2 + cost72 k r d + pvCopyCost132 k
  let I : ℕ → ℕ → List ℕ → List Bool → Prop := fun rem_n g t u =>
    rem_n ≤ M - 1 ∧ rem_n * (C + 3) + 1 ≤ g ∧
    t.length = R + 1 ∧ RegsBound R B t ∧
    t.getD 46 0 = dst + (M - rem_n) * W ∧
    t.getD 47 0 = rem_n ∧
    (∀ q, q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ q = 37 ∨ q = 38 ∨ (42 ≤ q ∧ q ≤ 45) ∨ 47 < q →
      t.getD q 0 = rs.getD q 0) ∧
    buf71 L U (3 ^ r) W t ∧
    arr71 k r (d * (M - rem_n - 1)) c t u ∧
    (∀ (j : Fin M), j.val < M - rem_n →
      MemBinField u (dst + j.val * W) k
        ((pvEval (binFieldBinomial k r) (2 ^ d) M
          (∑ l, Polynomial.C (c l) * Polynomial.X ^ l.val) x).2 j)) ∧
    (∀ addr, (addr < L ∨ U + 3 * W ≤ addr) →
             (addr < dst ∨ dst + (M - rem_n) * W ≤ addr) →
             u.getD addr false = m.getD addr false)
  have hinit : I (M - 1) ((M - 1) * (C + 3) + 1) s2 m2 := by
    have hsub1 : M - (M - 1) = 1 := by omega
    refine ⟨le_rfl, le_rfl, l2, b2, by rw [hsub1, one_mul]; exact hs2_46,
      (ks2 47 (by omega)).trans h47, fun q hq => ks2 q (by omega), buf2,
      by rw [hsub1]; exact arr2, ?_, ?_⟩
    · intro j hj
      rw [hsub1] at hj
      have hj0 : j = ⟨0, hM⟩ := Fin.ext (by dsimp only; omega)
      subst hj0
      simpa using hm2_0
    · intro addr hLU' hd'
      rw [hsub1, one_mul] at hd'
      rw [hm2_fr addr hd', hm1_fr addr hLU']
  have hloop := evalRAMB_whileNZ_bounded R B 47 pvLoopBody132 i I ?_ ?_ (M - 1) ((M - 1) * (C + 3) + 1) s2 m2 hinit
  · obtain ⟨rem, rs', m', eloop, _, _, l', b', _, _, k', _, _, hcoords', hfr'⟩ := hloop
    have hrun := budget50 (F := f) (seq50 e1 (seq50 e2 eloop)) (by
      unfold pvCollectCost132 at hf; dsimp only [C]; omega)
    refine ⟨_, rs', m', hrun, l', b', k', ?_, ?_⟩
    · intro j; exact hcoords' j (by omega)
    · intro addr h1 h2; exact hfr' addr h1 (by simpa using h2)
  · rintro g t u ⟨_, hg, _, _, _, r47, _⟩
    exact ⟨by rwa [Nat.mod_eq_of_lt (by omega : 47 < R + 1)], by omega⟩
  · rintro rem_n g t u ⟨hrem, hg, lt, bt, r46, r47, kt, buft, arrt, hcoords, hfr⟩
    set done := M - (rem_n + 1)
    have hdone_pos : 1 ≤ done := by omega
    have hdone_lt : done < M := by omega
    have hdone_succ : M - rem_n = done + 1 := by omega
    have hdone_le_M : (done + 1) * W ≤ M * W := Nat.mul_le_mul_right W (by omega)
    have hdone_mul : done * W + W = (done + 1) * W := by ring
    have hr47_nz : t.getD (47 % (R + 1)) 0 ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 47 < R + 1), r47]; omega
    have hg_pos : 0 < g := by omega
    -- Recover mx in u via hfr
    have hu_x : MemBinField u X0 k x := by
      intro idx
      have hidx := idx.isLt
      have hdone_le_MW : done * W ≤ M * W := by omega
      rw [hfr _ (Or.inl (by omega)) (by rcases hdisj_dX with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
      exact mx idx
    -- 1. Execute next74 for j = ⟨done, hdone_lt⟩
    obtain ⟨f1, sA, mA, eA, lA, bA, kA, bufA, arrA, hmA_val, hmA_fr⟩ :=
      next74_spec R B L U X0 k r d M (2 + cost72 k r d) ⟨done, hdone_lt⟩ hdone_pos c x i t u
        (by omega) lt bt
        ((kt 3 (by omega)).trans h3) ((kt 21 (by omega)).trans h21)
        ((kt 26 (by omega)).trans h26) ((kt 27 (by omega)).trans h27) ((kt 28 (by omega)).trans h28)
        ((kt 37 (by omega)).trans h37) ((kt 38 (by omega)).trans h38) ((kt 45 (by omega)).trans h45)
        ((kt 42 (by omega)).trans h42) ((kt 43 (by omega)).trans h43) ((kt 44 (by omega)).trans h44)
        buft hu hx hu_x arrt le_rfl
    -- 2. Execute pvCopy132 to copy into dst + done * W
    obtain ⟨f2, sB, mB, eB, lB, bB, hsB_46, kB, hmB_val, hmB_fr⟩ :=
      pvCopy132_spec R B (dst + done * W) U k _ i sA mA hR lA bA hB1
        ((kA 3 (hkeep71 _ (by omega))).trans ((kt 3 (by omega)).trans h3))
        ((kA 28 (hkeep71 _ (by omega))).trans ((kt 28 (by omega)).trans h28))
        ((kA 38 (hkeep71 _ (by omega))).trans ((kt 38 (by omega)).trans h38))
        ((kA 42 (hkeep71 _ (by omega))).trans ((kt 42 (by omega)).trans h42))
        ((kA 46 (hkeep71 _ (by omega))).trans r46)
        (by rcases hdisj_dL with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by omega) (by omega) hmA_val
    -- 3. Decrement r47
    have hsB_47 : sB.getD 47 0 = rem_n + 1 := (kB 47 (by omega)).trans ((kA 47 (hkeep71 _ (by omega))).trans r47)
    have hsB_3 : sB.getD 3 0 = 1 := (kB 3 (by omega)).trans ((kA 3 (hkeep71 _ (by omega))).trans ((kt 3 (by omega)).trans h3))
    have eC := evalRAMB_sub (d:=47) (a:=47) (b:=3) (f:=0) (i:=i) (m:=mB)
      (by omega) (by omega) (by omega) bB
    rw [hsB_47, hsB_3, Nat.add_sub_cancel] at eC
    let sC := sB.set 47 rem_n
    have lC : sC.length = R + 1 := by simp [sC, lB]
    have bC : RegsBound R B sC := regsBound_set bB 47 rem_n (by have := bt ⟨47, by omega⟩; rw [r47] at this; omega)
    have hbody := seq50 eA (seq50 eB eC)
    have hstep_cost : (rem_n + 1) * (C + 3) + 1 = (C + 2) + (rem_n * (C + 3) + 1) + 1 := by ring
    have hbody_full := budget50 (F := g - 1) hbody (by omega)
    set rem_b := 0 + f2 + f1 + (g - 1 - (2 + cost72 k r d + (pvCopyCost132 k + (0 + 1))))
    have hrem_b_pos : 1 ≤ rem_b := by dsimp only [rem_b, C]; omega
    refine ⟨hr47_nz, hg_pos, rem_b - 1, sC, mB,
      by rw [Nat.sub_add_cancel hrem_b_pos]; exact hbody_full,
      by omega, by omega, lC, bC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans hsB_46, hdone_succ]; omega
    · exact getD_set_eq_of_lt _ _ _ (by omega)
    · intro q hq
      exact (getD_set_ne_of_ne _ _ _ _ (by omega)).trans <|
        (kB q (by omega)).trans <| (kA q (hkeep71 q (by omega))).trans (kt q hq)
    · unfold buf71 at bufA ⊢
      rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans (kB 39 (by omega)),
          (getD_set_ne_of_ne _ _ _ _ (by decide)).trans (kB 40 (by omega))]
      exact bufA
    · intro l idx
      rw [(getD_set_ne_of_ne _ _ _ _ (by decide)).trans (kB 39 (by omega)), hdone_succ]
      obtain ⟨la, _, _, ha, _⟩ := bufA
      have hl_le : (l.val + 1) * (2 * 3 ^ k) ≤ 3 ^ r * (2 * 3 ^ k) := Nat.mul_le_mul_right (2 * 3 ^ k) l.isLt
      have hl_mul : l.val * (2 * 3 ^ k) + 2 * 3 ^ k = (l.val + 1) * (2 * 3 ^ k) := by ring
      have hpos1 : L ≤ sA.getD 39 0 + l.val * (2 * 3 ^ k) + idx.val := by omega
      have hpos2 : sA.getD 39 0 + l.val * (2 * 3 ^ k) + idx.val < U := by omega
      rw [hmB_fr _ (by rcases hdisj_dL with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
      simpa using arrA l idx
    · intro j hj
      rw [hdone_succ] at hj
      by_cases hlt : j.val < done
      · intro idx
        have hj_le : (j.val + 1) * W ≤ done * W := Nat.mul_le_mul_right W hlt
        have hj_mul : j.val * W + W = (j.val + 1) * W := by ring
        rw [hmB_fr _ (Or.inl (by omega)),
            hmA_fr _ (by rcases hdisj_dL with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact hcoords j hlt idx
      · have hjeq : j = ⟨done, hdone_lt⟩ := Fin.ext (by dsimp only; omega)
        subst hjeq
        exact hmB_val
    · intro addr hLU' hd'
      rw [hdone_succ] at hd'
      rw [hmB_fr addr (by rcases hd' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
          hmA_fr addr hLU',
          hfr addr hLU' (by rcases hd' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]

/-- Concrete instantiation for `coords114 k y r`:
produces the exact `MemBinField` array hypothesis required by `tower114_eval131`! -/
theorem pvCollect114_spec (R B L U X0 dst k f : ℕ)
    (y : Fin (2 ^ guvInputBits (fullNMin k) (wy89 k) (fullE k))) (r : Fin (size57 k))
    (i : List Bool) (rs : List ℕ) (m : List Bool) :
    let n := fullNMin k
    let W := wy89 k
    let e := fullE k
    let F := guvKF n W e
    let R_pv := guvR n
    let d := 2 * 3 ^ F - guvGap n W e
    let M := guvM n W e
    let S := 2 ^ guvSeedBits n W e
    letI : NeZero S := ⟨by positivity⟩
    let x := (binSeedEquiv F (guvK0 W e) (rowSeed40 S r.val)).1
    let c := binInputEquiv F R_pv y
    47 ≤ R → rs.length = R + 1 → RegsBound R B rs →
    rs.getD 3 0 = 1 → rs.getD 21 0 = 2 →
    rs.getD 26 0 = U → rs.getD 27 0 = 3 ^ F → rs.getD 28 0 = 0 →
    rs.getD 36 0 = 3 ^ R_pv → rs.getD 37 0 = 3 ^ R_pv →
    rs.getD 38 0 = 2 * 3 ^ F → rs.getD 41 0 = 0 →
    rs.getD 42 0 = U + 2 * 3 ^ F → rs.getD 43 0 = X0 →
    rs.getD 44 0 = U + 2 * 3 ^ F + 2 * 3 ^ F → rs.getD 45 0 = d →
    rs.getD 46 0 = dst → rs.getD 47 0 = M - 1 →
    buf71 L U (3 ^ R_pv) (2 * 3 ^ F) rs →
    U + 3 * (2 * 3 ^ F) ≤ B → dst + M * (2 * 3 ^ F) ≤ B →
    X0 + 2 * 3 ^ F ≤ L →
    (dst + M * (2 * 3 ^ F) ≤ L ∨ U + 3 * (2 * 3 ^ F) ≤ dst) →
    (dst + M * (2 * 3 ^ F) ≤ X0 ∨ X0 + 2 * 3 ^ F ≤ dst) →
    MemBinField m X0 F x →
    arr71 F R_pv 0 c rs m →
    pvCollectCost132 F R_pv d M ≤ f →
    ∃ rem rs' m',
      evalRAMB R B pvCollect132 f i rs m = some (rem, rs', m') ∧
      rs'.length = R + 1 ∧ RegsBound R B rs' ∧
      (∀ q, q < 23 ∨ (26 ≤ q ∧ q ≤ 28) ∨ q = 37 ∨ q = 38 ∨ (42 ≤ q ∧ q ≤ 45) ∨ 47 < q →
        rs'.getD q 0 = rs.getD q 0) ∧
      (∀ idx : Fin M, MemBinField m' (dst + idx.val * (2 * 3 ^ F)) F (coords114 k y r idx)) ∧
      ∀ addr, (addr < L ∨ U + 3 * (2 * 3 ^ F) ≤ addr) →
              (addr < dst ∨ dst + M * (2 * 3 ^ F) ≤ addr) →
              m'.getD addr false = m.getD addr false := by
  intro n W e F R_pv d M S x c hR hl hb h3 h21 h26 h27 h28 h36 h37 h38 h41 h42 h43 h44 h45
    h46 h47 buf hu hdst hx hdL hdX mx src hf
  have hM : 1 ≤ M := by
    dsimp only [M, guvM]
    have h1 : 1 ≤ 3 ^ (guvK0 W e + guvT W - F) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 18 * (guvT W + 1) := by omega
    exact Nat.mul_pos h2 h1
  exact pvCollect132_spec R B L U X0 dst F R_pv d M f hM c x i rs m
    hR hl hb h3 h21 h26 h27 h28 h36 h37 h38 h41 h42 h43 h44 h45 h46 h47
    buf hu hdst hx hdL hdX mx src hf

#print axioms pvCollect132_spec
#print axioms pvCollect114_spec
end Erdos78CZ16

end

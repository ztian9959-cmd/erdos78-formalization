module

public import Mod2y96_Layout

@[expose] public section

/-! Populate five call banks from shared low registers, without touching the row inputs. -/
namespace Erdos78CZ16

def scatter97 : List (ℕ × ℕ) → RAMProg
  | [] => .skip
  | (d,a)::ds => .seq (progAdd d a 28) (scatter97 ds)

theorem scatter97_spec {R B : ℕ} (i m : List Bool) (hr : 236 ≤ R)
    (ds : List (ℕ × ℕ)) (s : List ℕ)
    (hl : s.length = R+1) (hb : RegsBound R B s) (hz : s.getD 28 0 = 0)
    (bounds : ∀ p ∈ ds, 82 ≤ p.1 ∧ p.1 ≤ 236 ∧ p.2 < 82)
    (uniq : (ds.map Prod.fst).Nodup) :
    ∃ t, evalRAMB R B (scatter97 ds) ds.length i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ d a, (d,a) ∈ ds → t.getD d 0 = s.getD a 0) ∧
      (∀ j, j ∉ ds.map Prod.fst → t.getD j 0 = s.getD j 0) := by
  induction ds generalizing s with
  | nil => exact ⟨s,rfl,hl,hb,by simp,fun _ _ => rfl⟩
  | cons p ds ih =>
    obtain ⟨d,a⟩ := p
    obtain ⟨hd,hR,ha⟩ := bounds (d,a) (by simp)
    change 82 ≤ d at hd
    change d ≤ 236 at hR
    change a < 82 at ha
    simp only [List.map_cons,List.nodup_cons] at uniq
    have e := evalRAMB_add (d:=d) (a:=a) (b:=28) (i:=i) (m:=m) (f:=0)
      (by omega) (by omega) (by omega) hb
    rw [hz,Nat.add_zero] at e
    have b := regsBound_set hb d (s.getD a 0) (hb ⟨a,by omega⟩)
    obtain ⟨t,run,l,bt,read,keep⟩ := ih _ (by simp [hl]) b
      (by rw [getD_set_ne_of_ne _ _ _ _ (by omega),hz])
      (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) uniq.2
    have ev := seq50 e run
    rw [Nat.add_comm 1] at ev
    refine ⟨t,ev,l,bt,?_,?_⟩
    · intro j v hj
      rcases List.mem_cons.mp hj with eq|mem
      · cases eq
        rw [keep _ uniq.1]
        exact getD_set_eq_of_lt _ _ _ (by omega)
      · have hv : v < 82 := (bounds (j,v) (List.mem_cons_of_mem _ mem)).2.2
        rw [read j v mem,getD_set_ne_of_ne _ _ _ _ (by omega)]
    · intro j hj
      simp only [List.map_cons,List.mem_cons,not_or] at hj
      rw [keep j hj.2,getD_set_ne_of_ne _ _ _ _ (Ne.symm hj.1)]

def table97 : List (ℕ × ℕ) := [
  (82,45),(83,71),(84,47),(86,48),(87,49),(88,50),(89,51),(90,52),(91,53),(104,18),(105,46),(106,54),(107,55),(108,56),
  (114,46),(115,71),(116,59),(118,60),(119,61),(120,62),(121,63),(122,64),(123,65),(136,57),(137,58),(138,66),(139,67),(140,56),
  (146,58),(147,71),(148,59),(150,60),(151,61),(152,62),(153,63),(154,64),(155,65),(168,18),(169,46),(170,66),(171,68),(172,56),
  (178,46),(179,71),(180,59),(182,60),(183,61),(184,62),(185,63),(186,64),(187,65),(200,19),(201,57),(202,66),(203,69),(204,70),
  (210,19),(211,71),(212,47),(214,48),(215,49),(216,50),(217,51),(218,52),(219,53),(232,18),(233,46),(234,54),(235,55),(236,56)]

def params97 (s : List ℕ) (k X Y Z J K A : ℕ) : Prop :=
  let hw := 3^(7*k)
  let hn := 3^k
  let dw := 3^designIndex (2*hw)
  let dn := 3^designIndex (2*hn)
  let uw := A+4*hw+66*dw
  let un := A+4*hn+66*dn
  s.getD 18 0 = X ∧
  s.getD 19 0 = Y ∧
  s.getD 45 0 = Z+(wq89 k-seedWidth (wideField k)) ∧
  s.getD 46 0 = J ∧
  s.getD 47 0 = A+4*hw ∧
  s.getD 48 0 = uw ∧
  s.getD 49 0 = uw+2*dw ∧
  s.getD 50 0 = uw+4*dw ∧
  s.getD 51 0 = uw+6*dw ∧
  s.getD 52 0 = dw ∧
  s.getD 53 0 = designSize (2*hw) ∧
  s.getD 54 0 = hw ∧
  s.getD 55 0 = wx89 k/(2*hw) ∧
  s.getD 56 0 = ws89 k ∧
  s.getD 57 0 = Z ∧
  s.getD 58 0 = K ∧
  s.getD 59 0 = A+4*hn ∧
  s.getD 60 0 = un ∧
  s.getD 61 0 = un+2*dn ∧
  s.getD 62 0 = un+4*dn ∧
  s.getD 63 0 = un+6*dn ∧
  s.getD 64 0 = dn ∧
  s.getD 65 0 = designSize (2*hn) ∧
  s.getD 66 0 = hn ∧
  s.getD 67 0 = wq89 k/(2*hn) ∧
  s.getD 68 0 = wx89 k/(2*hn) ∧
  s.getD 69 0 = wy89 k/(2*hn) ∧
  s.getD 70 0 = wq89 k ∧
  s.getD 71 0 = A

set_option maxHeartbeats 2000000 in
theorem config97 {R B k X Y Z J K A : ℕ} (s : List ℕ) (i m : List Bool)
    (hr : 236 ≤ R) (hl : s.length = R+1) (hb : RegsBound R B s) (hz : s.getD 28 0 = 0)
    (p : params97 s k X Y Z J K A) :
    ∃ t, evalRAMB R B (scatter97 table97) 70 i s m = some (0,t,m) ∧
      t.length = R+1 ∧ RegsBound R B t ∧
      (∀ j < 82, t.getD j 0 = s.getD j 0) ∧
      config87 t 64 (7*k) (wx89 k) (ws89 k) (Z+(wq89 k-seedWidth (wideField k))) X J A ∧
      config87 t 96 k (wq89 k) (ws89 k) J Z K A ∧
      config87 t 128 k (wx89 k) (ws89 k) K X J A ∧
      config87 t 160 k (wy89 k) (wq89 k) J Y Z A ∧
      config87 t 192 (7*k) (wx89 k) (ws89 k) Y X J A := by
  have bd : ∀ p ∈ table97, 82 ≤ p.1 ∧ p.1 ≤ 236 ∧ p.2 < 82 := by decide
  obtain ⟨t,e,l,b,read,keep⟩ := scatter97_spec i m hr table97 s hl hb hz bd (by decide)
  refine ⟨t,e,l,b,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    apply keep
    intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact Nat.not_lt_of_ge (bd v hv).1 hj
  all_goals
    simp only [params97] at p
    obtain ⟨h18,h19,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71⟩ := p
  · exact ⟨(read 82 45 (by decide)).trans h45,
      (read 83 71 (by decide)).trans h71,
      (read 84 47 (by decide)).trans h47,
      (read 86 48 (by decide)).trans h48,
      (read 87 49 (by decide)).trans h49,
      (read 88 50 (by decide)).trans h50,
      (read 89 51 (by decide)).trans h51,
      (read 90 52 (by decide)).trans h52,
      (read 91 53 (by decide)).trans h53,
      (read 104 18 (by decide)).trans h18,
      (read 105 46 (by decide)).trans h46,
      (read 106 54 (by decide)).trans h54,
      (read 107 55 (by decide)).trans h55,
      (read 108 56 (by decide)).trans h56⟩
  · exact ⟨(read 114 46 (by decide)).trans h46,
      (read 115 71 (by decide)).trans h71,
      (read 116 59 (by decide)).trans h59,
      (read 118 60 (by decide)).trans h60,
      (read 119 61 (by decide)).trans h61,
      (read 120 62 (by decide)).trans h62,
      (read 121 63 (by decide)).trans h63,
      (read 122 64 (by decide)).trans h64,
      (read 123 65 (by decide)).trans h65,
      (read 136 57 (by decide)).trans h57,
      (read 137 58 (by decide)).trans h58,
      (read 138 66 (by decide)).trans h66,
      (read 139 67 (by decide)).trans h67,
      (read 140 56 (by decide)).trans h56⟩
  · exact ⟨(read 146 58 (by decide)).trans h58,
      (read 147 71 (by decide)).trans h71,
      (read 148 59 (by decide)).trans h59,
      (read 150 60 (by decide)).trans h60,
      (read 151 61 (by decide)).trans h61,
      (read 152 62 (by decide)).trans h62,
      (read 153 63 (by decide)).trans h63,
      (read 154 64 (by decide)).trans h64,
      (read 155 65 (by decide)).trans h65,
      (read 168 18 (by decide)).trans h18,
      (read 169 46 (by decide)).trans h46,
      (read 170 66 (by decide)).trans h66,
      (read 171 68 (by decide)).trans h68,
      (read 172 56 (by decide)).trans h56⟩
  · exact ⟨(read 178 46 (by decide)).trans h46,
      (read 179 71 (by decide)).trans h71,
      (read 180 59 (by decide)).trans h59,
      (read 182 60 (by decide)).trans h60,
      (read 183 61 (by decide)).trans h61,
      (read 184 62 (by decide)).trans h62,
      (read 185 63 (by decide)).trans h63,
      (read 186 64 (by decide)).trans h64,
      (read 187 65 (by decide)).trans h65,
      (read 200 19 (by decide)).trans h19,
      (read 201 57 (by decide)).trans h57,
      (read 202 66 (by decide)).trans h66,
      (read 203 69 (by decide)).trans h69,
      (read 204 70 (by decide)).trans h70⟩
  · exact ⟨(read 210 19 (by decide)).trans h19,
      (read 211 71 (by decide)).trans h71,
      (read 212 47 (by decide)).trans h47,
      (read 214 48 (by decide)).trans h48,
      (read 215 49 (by decide)).trans h49,
      (read 216 50 (by decide)).trans h50,
      (read 217 51 (by decide)).trans h51,
      (read 218 52 (by decide)).trans h52,
      (read 219 53 (by decide)).trans h53,
      (read 232 18 (by decide)).trans h18,
      (read 233 46 (by decide)).trans h46,
      (read 234 54 (by decide)).trans h54,
      (read 235 55 (by decide)).trans h55,
      (read 236 56 (by decide)).trans h56⟩

#print axioms config97
end Erdos78CZ16

end

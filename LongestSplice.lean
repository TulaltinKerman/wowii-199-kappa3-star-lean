import K14PathCoverCore

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

def Longest (E : V → V → Prop) (p : List V) : Prop :=
  VertexPath E p ∧ ∀ q, VertexPath E q → q.length ≤ p.length

theorem chain_rev (sym : ∀ {x y : V}, E x y → E y x) {l : List V}
    (h : Chain E l) : Chain E l.reverse := by
  induction h with
  | nil => exact .nil
  | one x => exact .one x
  | @cons x y xs e h ih =>
    rw [List.reverse_cons]
    refine chain_join ih (Chain.one x) ?_
    intro a b ha hb
    have eb : b = x := (Option.some.inj hb).symm
    rw [List.getLast?_reverse,List.head?_cons] at ha
    have ea : y = a := Option.some.inj ha
    subst a; subst b
    exact sym e

theorem vertexPath_rev (sym : ∀ {x y : V}, E x y → E y x) {l : List V}
    (h : VertexPath E l) : VertexPath E l.reverse :=
  ⟨(List.reverse_perm l).symm.nodup h.1,chain_rev sym h.2⟩

theorem disj_flip {a b : List V} (h : PieceDisjoint a b) : PieceDisjoint b a :=
  fun x hx y hy e => h y hy x hx e.symm

theorem disj_reverse_left {a b : List V} (h : PieceDisjoint a b) : PieceDisjoint a.reverse b :=
  fun x hx y hy => h x (List.mem_reverse.mp hx) y hy

theorem disj_reverse_right {a b : List V} (h : PieceDisjoint a b) : PieceDisjoint a b.reverse :=
  fun x hx y hy => h x hx y (List.mem_reverse.mp hy)

private theorem disj_pieces_three {a b c : List V}
    (ab : PieceDisjoint a b) (ac : PieceDisjoint a c) (bc : PieceDisjoint b c) :
    [a,b,c].Pairwise PieceDisjoint := by simp [List.pairwise_cons,ab,ac,bc]

private theorem disj_pieces_four {a b c d : List V}
    (ab : PieceDisjoint a b) (ac : PieceDisjoint a c) (ad : PieceDisjoint a d)
    (bc : PieceDisjoint b c) (bd : PieceDisjoint b d) (cd : PieceDisjoint c d) :
    [a,b,c,d].Pairwise PieceDisjoint := by simp [List.pairwise_cons,ab,ac,ad,bc,bd,cd]

/-- A positive-length off-path detour cannot replace a consecutive edge of a longest path. -/
theorem insertion_impossible {a b detour : List V}
    (maximal : Longest E (a++b)) (pa : VertexPath E a) (pb : VertexPath E b)
    (pq : VertexPath E detour) (ha : a ≠ []) (hb : b ≠ []) (hq : detour ≠ [])
    (out : PieceDisjoint (a++b) detour) (entry : Boundary E a detour)
    (exit : Boundary E detour b) : False := by
  let rs := [a,detour,b]
  have dis := List.nodup_append.mp maximal.1.1
  have h : VertexPath E rs.flatten := verified_order_flattens rs
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> assumption)
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> assumption)
    (disj_pieces_three
      (fun x hx y hy => out x (List.mem_append_left _ hx) y hy)
      dis.2.2 (disj_flip (fun x hx y hy => out x (List.mem_append_right _ hx) y hy)))
    (Chain.cons entry (Chain.cons exit (Chain.one b)))
  have len := maximal.2 rs.flatten h
  have hpos : 0 < detour.length := List.length_pos_iff.mpr hq
  simp [rs] at len
  omega

/-- Reversing the first block and entering it from outside cannot increase a longest path. -/
theorem prefix_rotation_impossible (sym : ∀ {x y : V}, E x y → E y x)
    {a b : List V} {w : V}
    (maximal : Longest E (a++b)) (pa : VertexPath E a) (pb : VertexPath E b)
    (ha : a ≠ []) (hb : b ≠ []) (out : w ∉ a++b)
    (entry : Boundary E [w] a.reverse) (jump : Boundary E a.reverse b) : False := by
  let rs := [[w],a.reverse,b]
  have pd : PieceDisjoint [w] a.reverse := by
    intro x hx y hy eq
    have ew : x = w := by simpa using hx
    exact out ((ew.symm.trans eq).symm ▸ List.mem_append_left _ (List.mem_reverse.mp hy))
  have pe : PieceDisjoint [w] b := by
    intro x hx y hy eq
    have ew : x = w := by simpa using hx
    exact out ((ew.symm.trans eq).symm ▸ List.mem_append_right _ hy)
  have dis := List.nodup_append.mp maximal.1.1
  have pr := vertexPath_rev sym pa
  have pw : VertexPath E [w] := ⟨by simp,.one w⟩
  have har : a.reverse ≠ [] := by simpa using ha
  have h : VertexPath E rs.flatten := verified_order_flattens rs
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> first | assumption | simp)
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> assumption)
    (disj_pieces_three pd pe (disj_reverse_left dis.2.2))
    (Chain.cons entry (Chain.cons jump (Chain.one b)))
  have len := maximal.2 rs.flatten h
  simp [rs] at len
  omega

/-- Detour through the outside component, reverse the middle block, then
use a chord from its old first vertex to the start of the last block. -/
theorem middle_rotation_impossible (sym : ∀ {x y : V}, E x y → E y x)
    {a b c detour : List V}
    (maximal : Longest E (a++b++c)) (pa : VertexPath E a)
    (pb : VertexPath E b) (pc : VertexPath E c) (pq : VertexPath E detour)
    (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (hq : detour ≠ [])
    (out : PieceDisjoint (a++b++c) detour) (entry : Boundary E a detour)
    (exit : Boundary E detour b.reverse) (jump : Boundary E b.reverse c) : False := by
  let rs := [a,detour,b.reverse,c]
  have disC := List.nodup_append.mp maximal.1.1
  have disB := List.nodup_append.mp disC.1
  have oqA : PieceDisjoint a detour := fun x hx y hy =>
    out x (List.mem_append_left _ (List.mem_append_left _ hx)) y hy
  have oqB : PieceDisjoint b detour := fun x hx y hy =>
    out x (List.mem_append_left _ (List.mem_append_right _ hx)) y hy
  have oqC : PieceDisjoint detour c := disj_flip (fun x hx y hy =>
    out x (List.mem_append_right _ hx) y hy)
  have ac : PieceDisjoint a c := fun x hx y hy => disC.2.2 x (List.mem_append_left _ hx) y hy
  have bc : PieceDisjoint b c := fun x hx y hy => disC.2.2 x (List.mem_append_right _ hx) y hy
  have pbr := vertexPath_rev sym pb
  have hbr : b.reverse ≠ [] := by simpa using hb
  have hp : VertexPath E rs.flatten := verified_order_flattens rs
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> assumption)
    (by intro x hx; simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> assumption)
    (disj_pieces_four oqA (disj_reverse_right disB.2.2) ac
      (disj_reverse_right (disj_flip oqB)) oqC (disj_reverse_left bc))
    (Chain.cons entry (Chain.cons exit (Chain.cons jump (Chain.one c))))
  have len := maximal.2 rs.flatten hp
  have hpos : 0 < detour.length := List.length_pos_iff.mpr hq
  simp [rs] at len
  omega

#print axioms insertion_impossible
#print axioms prefix_rotation_impossible
#print axioms middle_rotation_impossible
end Wow199.Splice

import ProtectedPathCover
import LongestSuccessors

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

private theorem path_append_parts {p q : List V} (h : VertexPath E (p++q)) :
    VertexPath E p ∧ VertexPath E q ∧ PieceDisjoint p q := by
  have hd := List.nodup_append.mp h.1
  refine ⟨?_,?_,hd.2.2⟩
  · simpa using vertexPath_take h p.length
  · simpa using vertexPath_drop h p.length

/-- Separate a gateway set of independence number at most two and size
at least three into exactly two paths, preserving one requested head. -/
theorem two_gateway_pieces [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    {xs : List V} (nd : xs.Nodup) (n : 3 ≤ xs.length) {root : V} (hm : root ∈ xs)
    (bound : ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
      (∀ x ∈ w, x ∈ xs) → w.length ≤ 2) :
    ∃ p q, p ≠ [] ∧ q ≠ [] ∧ p.head? = some root ∧
      Cover E (fun x => x ∈ xs) [p,q] ∧ 3 ≤ p.length + q.length := by
  obtain ⟨p,ps,c,len⟩ := protected_cover_of_independence_bound sym nd hm bound
  have size : 3 ≤ (p::ps).flatten.length := by
    have sub : xs ⊆ (p::ps).flatten := fun x hx => (c.1.spans x).mpr hx
    exact Nat.le_trans n (List.Nodup.length_le_of_subset nd sub)
  have pn := c.1.nonempty p (by simp)
  cases ps with
  | nil =>
    have pl : 3 ≤ p.length := by simpa using size
    cases p with
    | nil => exact False.elim (pn rfl)
    | cons x more =>
      have mn : more ≠ [] := by intro hh; simp [hh] at pl
      have hpath := c.1.paths (x::more) (by simp)
      have hp : VertexPath E ([x]++more) := hpath
      have parts := path_append_parts hp
      refine ⟨[x],more,by simp,mn,c.2,⟨?_,?_,?_,?_⟩,?_⟩
      · intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · simp
        · exact mn
      · intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · exact parts.1
        · exact parts.2.1
      · exact .cons (by simpa using parts.2.2) (by simp)
      · intro t
        simpa using c.1.spans t
      · simpa [Nat.add_comm] using pl
  | cons q more =>
    have hml : more.length = 0 := by change more.length + 1 + 1 ≤ 2 at len; omega
    have eq : more = [] := List.eq_nil_iff_length_eq_zero.mpr hml
    subst more
    exact ⟨p,q,pn,c.1.nonempty q (by simp),c.2,c.1,by simpa using size⟩

theorem bridge_pieces_by_clique {p q cl : List V}
    (hp : VertexPath E p) (hq : VertexPath E q) (hn : cl.Nodup)
    (hc : cl.Pairwise E) (nonempty : cl ≠ [])
    (pq : PieceDisjoint p q) (pc : PieceDisjoint p cl) (cq : PieceDisjoint cl q)
    (left : ∀ x ∈ p, ∀ y ∈ cl, E x y)
    (right : ∀ x ∈ cl, ∀ y ∈ q, E x y) :
    VertexPath E (p++cl++q) := by
  have a : VertexPath E (p++cl) :=
    join hp ⟨hn,clique_chain hc⟩ pc
      (fun x y hx hy => left x (List.mem_of_getLast? hx) y (List.mem_of_head? hy))
  apply join a hq
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact pq x hx y hy
    · exact cq x hx y hy
  · intro x y hx hy
    have last := List.getLast?_eq_some_getLast nonempty
    rw [List.getLast?_append,last] at hx
    exact right x ((Option.some.inj hx) ▸ List.mem_of_getLast? last) y (List.mem_of_head? hy)

#print axioms two_gateway_pieces
#print axioms bridge_pieces_by_clique
end Wow199.Splice

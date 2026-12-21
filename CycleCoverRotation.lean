import OrientedPathCover
import LongestSuccessors
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

/-- Cutting the closing cycle at a chosen position exposes that vertex as the new start. -/
theorem vertexPath_rotate_to {p : List V} (hp : VertexPath E p)
    (closing : Boundary E p p) {i : Nat} (hi : i < p.length) :
    let r := p.drop i ++ p.take i
    VertexPath E r ∧ r.Perm p ∧ r.head? = some p[i] := by
  dsimp only
  have hdrop : p.drop i ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply join (vertexPath_drop hp i) (vertexPath_take hp i)
    · have nd : (p.take i ++ p.drop i).Nodup := by rw [List.take_append_drop]; exact hp.1
      have h := List.nodup_append.mp nd
      exact disj_flip h.2.2
    · intro x y hx hy
      have hl : p.getLast? = some x := by
        have e := congrArg List.getLast? (List.take_append_drop i p)
        rw [List.getLast?_append, hx] at e
        exact e.symm
      have hf : p.head? = some y := by
        have e := congrArg List.head? (List.take_append_drop i p)
        rw [List.head?_append, hy] at e
        exact e.symm
      exact closing _ _ hl hf
  · apply List.perm_append_comm.trans
    rw [List.take_append_drop] 
  · rw [List.head?_append, List.head?_eq_getElem?, List.getElem?_drop]
    simp [hi]

/-- Reordering the vertices of a single cover path preserves minimum optimality
provided the new order is still a path. -/
theorem minimum_cover_replace_piece [DecidableEq V] {X : V → Prop}
    {ps : List (List V)} (mini : MinimumCover E X ps)
    {p q : List V} (hp : p ∈ ps) (hq : VertexPath E q) (order : q.Perm p) :
    MinimumCover E X (q :: ps.erase p) := by
  let rest := ps.erase p
  have eq : ps.Perm (p :: rest) := List.perm_cons_erase hp
  have cov := cover_perm mini.1 eq
  have hd := List.pairwise_cons.mp cov.disj
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have np := cov.nonempty p (by simp)
      intro nq
      have lp := order.length_eq
      rw [nq] at lp
      exact np (List.length_eq_zero_iff.mp lp.symm)
    · exact cov.nonempty r (List.mem_cons_of_mem p hr)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hq
    · exact cov.paths r (List.mem_cons_of_mem p hr)
  · exact List.pairwise_cons.mpr
      ⟨fun r hr x hx y hy => hd.1 r hr x (order.mem_iff.mp hx) y hy, hd.2⟩
  · intro v
    have hv := cov.spans v
    simpa only [List.flatten_cons,List.mem_append, order.mem_iff] using hv
  · intro qs hc
    have hl := mini.2 qs hc
    rw [eq.length_eq] at hl
    exact hl

theorem minimum_cover_expose_on_cycle [DecidableEq V] {X : V → Prop}
    {ps : List (List V)} (mini : MinimumCover E X ps)
    {p : List V} (hp : p ∈ ps) (closing : Boundary E p p) {t : V} (ht : t ∈ p) :
    ∃ q, q.head? = some t ∧ q.Perm p ∧ MinimumCover E X (q :: ps.erase p) := by
  obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp ht
  have h := vertexPath_rotate_to (mini.1.paths p hp) closing hi
  exact ⟨p.drop i ++ p.take i, h.2.2.trans (congrArg some hit), h.2.1,
    minimum_cover_replace_piece mini hp h.1 h.2.1⟩

#print axioms vertexPath_rotate_to
#print axioms minimum_cover_expose_on_cycle
end Wow199.Splice

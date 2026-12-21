import GatewayDichotomy
import GatewayRotation
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}
private theorem oneEdge {a b : V} (h : E a b) : Boundary E [a] [b] := by
  intro x y hx hy
  simp at hx hy
  exact hx.symm ▸ hy.symm ▸ h

private theorem useOrder {X : V → Prop} {ps qs : List (List V)} {z : V} (h : Cover E X ps)
    (perm : ps.Perm ([z]::qs)) (e : Chain (Boundary E) ([z]::qs)) :
    ∃ l, VertexPath E l ∧ (∀ v, v ∈ l ↔ X v) ∧ l.head? = some z := by
  have a := cover_perm h perm
  exact ⟨_,verified_order_flattens _ a.nonempty a.paths a.disj e,a.spans,rfl⟩

def GateLink (E : V → V → Prop) (p r a b : V) : Prop :=
  (E a p ∧ E b r) ∨ (E a r ∧ E b p)

set_option maxHeartbeats 2200000 in
/-- A spanning path with specified first leaf. D joins x to y. The gate
pair must link two of y,u,v. The first leaf may be any leaf except y. -/
theorem wide_order {X : V → Prop} {D Q : List V} {x y u v c p r z : V}
    (sym : ∀ {a b : V}, E a b → E b a)
    (cov : Cover E X [D,[x],[y],[u],[v],[c],[p],[r],Q])
    (cx : E c x) (cy : E c y) (cu : E c u) (cv : E c v)
    (hp : ∀ w ∈ Q, E p w) (hr : ∀ w ∈ Q, E r w)
    (dx : AtHead E x D) (dy : AtTail E y D)
    (link : GateLink E p r y u ∨ GateLink E p r y v ∨ GateLink E p r u v)
    (start : z = x ∨ z = u ∨ z = v) :
    ∃ l, VertexPath E l ∧ (∀ w, w ∈ l ↔ X w) ∧ l.head? = some z := by
  have fD : Boundary E [x] D := by
    intro a b ha hb
    simp at ha
    exact ha.symm ▸ dx b hb
  have Dt : Boundary E D [y] := by
    intro a b ha hb
    simp at hb
    exact hb.symm ▸ sym (dy a ha)
  have fR : Boundary E [y] D.reverse := by
    intro a b ha hb
    simp at ha hb
    exact ha.symm ▸ dy b hb
  have Rt : Boundary E D.reverse [x] := by
    intro a b ha hb
    simp at ha hb
    exact hb.symm ▸ sym (dx a ha)
  have q1 (g : V) (h : ∀ w ∈ Q, E g w) : Boundary E [g] Q := by
    intro a b ha hb
    simp at ha
    exact ha.symm ▸ h b (List.mem_of_head? hb)
  have q2 (g : V) (h : ∀ w ∈ Q, E g w) : Boundary E Q [g] := by
    intro a b ha hb
    simp at hb
    exact hb.symm ▸ sym (h a (List.mem_of_getLast? ha))
  let f : Nat → List V := fun k => [D,[x],[y],[u],[v],[c],[p],[r],Q][k]?.getD []
  let g : Nat → List V := fun k => [D.reverse,[x],[y],[u],[v],[c],[p],[r],Q][k]?.getD []
  have rev := reverse_front_piece sym cov
  rcases link with h|h|h <;> rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases start with rfl|rfl|rfl
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,6,8,7,3,5,4]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cu)) (.cons (oneEdge cv) (.one _)))))))))
  · exact useOrder rev
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,7,8,6,2,0,1,5,4]).map g)
      (.cons (oneEdge b) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym a)) (.cons fR (.cons Rt (.cons (oneEdge (sym cx)) (.cons (oneEdge cv) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,5,1,0,2,6,8,7,3]).map f)
      (.cons (oneEdge (sym cv)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,7,8,6,3,5,4]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cu)) (.cons (oneEdge cv) (.one _)))))))))
  · exact useOrder rev
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,6,8,7,2,0,1,5,4]).map g)
      (.cons (oneEdge b) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym a)) (.cons fR (.cons Rt (.cons (oneEdge (sym cx)) (.cons (oneEdge cv) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,5,1,0,2,7,8,6,3]).map f)
      (.cons (oneEdge (sym cv)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,6,8,7,4,5,3]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cv)) (.cons (oneEdge cu) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,5,1,0,2,6,8,7,4]).map f)
      (.cons (oneEdge (sym cu)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder rev
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,7,8,6,2,0,1,5,3]).map g)
      (.cons (oneEdge b) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym a)) (.cons fR (.cons Rt (.cons (oneEdge (sym cx)) (.cons (oneEdge cu) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,7,8,6,4,5,3]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cv)) (.cons (oneEdge cu) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,5,1,0,2,7,8,6,4]).map f)
      (.cons (oneEdge (sym cu)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder rev
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,6,8,7,2,0,1,5,3]).map g)
      (.cons (oneEdge b) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym a)) (.cons fR (.cons Rt (.cons (oneEdge (sym cx)) (.cons (oneEdge cu) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,5,3,6,8,7,4]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge (sym cy)) (.cons (oneEdge cu) (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,6,8,7,4,5,1,0,2]).map f)
      (.cons (oneEdge a) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cv)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,7,8,6,3,5,1,0,2]).map f)
      (.cons (oneEdge b) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym a)) (.cons (oneEdge (sym cu)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [1,0,2,5,3,7,8,6,4]).map f)
      (.cons fD (.cons Dt (.cons (oneEdge (sym cy)) (.cons (oneEdge cu) (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [3,7,8,6,4,5,1,0,2]).map f)
      (.cons (oneEdge a) (.cons (q1 r hr) (.cons (q2 p hp) (.cons (oneEdge (sym b)) (.cons (oneEdge (sym cv)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.one _)))))))))
  · exact useOrder cov
      ((by decide : ([0,1,2,3,4,5,6,7,8] : List Nat).Perm [4,6,8,7,3,5,1,0,2]).map f)
      (.cons (oneEdge b) (.cons (q1 p hp) (.cons (q2 r hr) (.cons (oneEdge (sym a)) (.cons (oneEdge (sym cu)) (.cons (oneEdge cx) (.cons fD (.cons Dt (.one _)))))))))

#print axioms wide_order
end Wow199.Splice

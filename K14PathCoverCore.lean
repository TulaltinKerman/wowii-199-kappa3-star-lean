import K14PathSpliceCore
namespace Wow199.Splice
variable {V : Type}

def PieceDisjoint (a b : List V) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, x ≠ y

def Boundary (E : V → V → Prop) (a b : List V) : Prop :=
  ∀ x y, a.getLast? = some x → b.head? = some y → E x y

theorem chain_head {E : V → V → Prop} {p q : V} {xs : List V}
    (h : Chain E (p :: q :: xs)) : E p q := by
  cases h with
  | cons h _ => exact h

theorem chain_tail {E : V → V → Prop} {p : V} {ys : List V}
    (h : Chain E (p :: ys)) : Chain E ys := by
  cases h with
  | one => exact .nil
  | cons _ h => exact h

theorem verified_order_flattens {E : V → V → Prop} (pieces : List (List V))
    (nonempty : ∀ p ∈ pieces, p ≠ [])
    (paths : ∀ p ∈ pieces, VertexPath E p)
    (disj : pieces.Pairwise PieceDisjoint)
    (order : Chain (Boundary E) pieces) : VertexPath E pieces.flatten := by
  induction pieces with
  | nil => exact ⟨by simp, .nil⟩
  | cons p rest ih =>
    have hpd := List.pairwise_cons.mp disj
    have hrest : VertexPath E rest.flatten :=
      ih (fun q hq => nonempty q (by simp [hq])) (fun q hq => paths q (by simp [hq]))
        hpd.2 (chain_tail order)
    change VertexPath E (p ++ rest.flatten)
    refine join (paths p (by simp)) hrest ?_ ?_
    · intro a ha b hb
      obtain ⟨z,hzr,hbz⟩ := List.mem_flatten.mp hb
      exact hpd.1 z hzr a ha b hbz
    · intro a b ha hb
      cases rest with
      | nil => simp at hb
      | cons q zs =>
        have hq : q ≠ [] := nonempty q (by simp)
        have e := chain_head order
        have hb' : q.head? = some b := by
          cases q with
          | nil => contradiction
          | cons x ys => simpa using hb
        exact e a b ha hb'

theorem verified_order_spanning {E : V → V → Prop} {pieces : List (List V)}
    (nonempty : ∀ p ∈ pieces, p ≠ [])
    (paths : ∀ p ∈ pieces, VertexPath E p)
    (disj : pieces.Pairwise PieceDisjoint)
    (order : Chain (Boundary E) pieces)
    (covers : ∀ v, ∃ p ∈ pieces, v ∈ p) :
    ∃ l, VertexPath E l ∧ ∀ v, v ∈ l := by
  exact ⟨pieces.flatten, verified_order_flattens pieces nonempty paths disj order,
    fun v => List.mem_flatten.mpr (covers v)⟩

#print axioms verified_order_flattens
#print axioms verified_order_spanning
end Wow199.Splice

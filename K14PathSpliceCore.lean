import Lean
namespace Wow199.Splice
variable {V : Type}
inductive Chain (E : V → V → Prop) : List V → Prop
  | nil : Chain E []
  | one (x : V) : Chain E [x]
  | cons {x y : V} {xs : List V} : E x y → Chain E (y :: xs) → Chain E (x :: y :: xs)

def VertexPath (E : V → V → Prop) (l : List V) : Prop := l.Nodup ∧ Chain E l

theorem chain_join {E : V → V → Prop} {l r : List V} (hl : Chain E l) (hr : Chain E r)
    (bridge : ∀ x y, l.getLast? = some x → r.head? = some y → E x y) :
    Chain E (l ++ r) := by
  induction hl with
  | nil => exact hr
  | one x =>
    cases r with
    | nil => exact Chain.one x
    | cons y ys => exact Chain.cons (bridge x y rfl rfl) hr
  | @cons x y xs hxy ht ih =>
    exact Chain.cons hxy (ih (by
      intro a b ha hb
      exact bridge a b (by simpa using ha) hb))

theorem join {E : V → V → Prop} {l r : List V} (hl : VertexPath E l) (hr : VertexPath E r)
    (disj : ∀ x ∈ l, ∀ y ∈ r, x ≠ y)
    (bridge : ∀ x y, l.getLast? = some x → r.head? = some y → E x y) :
    VertexPath E (l ++ r) :=
  ⟨List.nodup_append.mpr ⟨hl.1,hr.1,disj⟩, chain_join hl.2 hr.2 bridge⟩

theorem clique_chain {E : V → V → Prop} {xs : List V}
    (hc : xs.Pairwise E) : Chain E xs := by
  induction hc with
  | nil => exact .nil
  | @cons x ys hx hy ih =>
    cases ys with
    | nil => exact .one x
    | cons y zs => exact .cons (hx y (by simp)) ih

theorem through_clique {E : V → V → Prop} (p q : V) {xs : List V}
    (hs : xs ≠ []) (hn : xs.Nodup) (hc : xs.Pairwise E)
    (hp : p ∉ xs) (hq : q ∉ xs) (hpq : p ≠ q)
    (hin : ∀ v ∈ xs, E p v) (hout : ∀ v ∈ xs, E v q) :
    VertexPath E (p :: xs ++ [q]) := by
  have h : VertexPath E xs := ⟨hn, clique_chain hc⟩
  have hq' : VertexPath E [q] := ⟨by simp, .one q⟩
  have hp' : VertexPath E [p] := ⟨by simp, .one p⟩
  have hleft : VertexPath E ([p] ++ xs) :=
    join hp' h (by intro a ha b hb; simp at ha; subst a; intro e; exact hp (e.symm ▸ hb)) (by
      intro a b ha hb
      simp at ha
      subst a
      exact hin b (List.mem_of_head? hb))
  change VertexPath E (([p] ++ xs) ++ [q])
  refine join hleft hq' ?_ ?_
  · intro a ha b hb
    simp at hb
    subst b
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hpq
    · intro eq
      exact hq (eq ▸ ha)
  · intro a b ha hb
    simp at hb
    subst b
    have ha' : xs.getLast? = some a := by
      simpa [List.getLast?_cons_of_ne_nil hs] using ha
    exact hout a (List.mem_of_getLast? ha')

#print axioms join
#print axioms through_clique
end Wow199.Splice

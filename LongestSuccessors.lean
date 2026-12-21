import LongestSplice
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

theorem chain_take {p : List V} (h : Chain E p) (n : Nat) : Chain E (p.take n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | one a => cases n <;> simp <;> first | exact .nil | exact .one a
  | @cons a b p e h ih =>
    cases n with
    | zero => exact .nil
    | succ n =>
      cases n with
      | zero => exact .one a
      | succ k => exact .cons e (ih (k+1))

theorem chain_drop {p : List V} (h : Chain E p) (n : Nat) : Chain E (p.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | one a => cases n <;> simp <;> first | exact .nil | exact .one a
  | @cons a b p e h ih =>
    cases n with
    | zero => exact .cons e h
    | succ n => exact ih n

theorem vertexPath_take {p : List V} (h : VertexPath E p) (n : Nat) :
    VertexPath E (p.take n) := ⟨h.1.sublist (List.take_sublist n p),chain_take h.2 n⟩

theorem vertexPath_drop {p : List V} (h : VertexPath E p) (n : Nat) :
    VertexPath E (p.drop n) := ⟨h.1.sublist (List.drop_sublist n p),chain_drop h.2 n⟩

theorem cut_last {p : List V} {i : Nat} (hi : i < p.length) :
    (p.take (i+1)).getLast? = some p[i] := by
  rw [List.getLast?_take]
  simp [List.getElem?_eq_getElem hi]

theorem cut_first {p : List V} {i : Nat} (hi : i < p.length) :
    (p.drop i).head? = some p[i] := by
  rw [List.head?_drop,List.getElem?_eq_getElem hi]

theorem cut_take_nonempty {p : List V} {i : Nat} (hi : i < p.length) :
    p.take (i+1) ≠ [] := fun h => by
  have q := cut_last hi
  rw [h] at q
  contradiction

theorem cut_drop_nonempty {p : List V} {i : Nat} (hi : i < p.length) :
    p.drop i ≠ [] := fun h => by
  have q := cut_first hi
  rw [h] at q
  contradiction

theorem no_start_adjacency (sym : ∀ {x y : V}, E x y → E y x)
    {p : List V} {w : V} (max : Longest E p) (h : 0 < p.length)
    (outside : w ∉ p) : ¬ E p[0] w := by
  intro e
  have hb : Boundary E [w] p := by
    intro a b ha hb
    have ha' : w=a := Option.some.inj ha
    have hb' : p[0]=b := Option.some.inj ((cut_first h).symm.trans (by simpa using hb))
    subst a
    rw [←hb']
    exact sym e
  have hw : VertexPath E [w] := ⟨by simp,.one w⟩
  have dis : PieceDisjoint [w] p := by
    intro a b c d eq
    have ew : a=w := by simpa using b
    exact outside ((ew.symm.trans eq).symm ▸ d)
  have hv := join hw max.1 dis hb
  have hl := max.2 ([w]++p) hv
  simp at hl
  omega

theorem no_head_successor (sym : ∀ {x y : V}, E x y → E y x)
    {p : List V} {w : V} {i : Nat} (max : Longest E p)
    (hi : i+1 < p.length) (outside : w ∉ p)
    (attach : E (p[i]'(by omega)) w) :
    ¬ E (p[0]'(by omega)) p[i+1] := by
  intro chord
  let a := p.take (i+1)
  let b := p.drop (i+1)
  have eq : a++b=p := List.take_append_drop _ _
  have h0 : 0 < p.length := by omega
  have hlast : a.getLast? = some (p[i]'(by omega)) := cut_last (by omega)
  have hhead : a.head? = some p[0] := by
    simp [a,List.head?_take,List.head?_eq_getElem?,List.getElem?_eq_getElem h0]
  have hbhead : b.head? = some p[i+1] := cut_first hi
  have h1 : Boundary E [w] a.reverse := by
    intro x y hx hy
    have ex : w=x := Option.some.inj hx
    have ey : p[i]=y := by
      rw [List.head?_reverse,hlast] at hy
      exact Option.some.inj hy
    subst x; subst y
    exact sym attach
  have h2 : Boundary E a.reverse b := by
    intro x y hx hy
    rw [List.getLast?_reverse,hhead] at hx
    rw [hbhead] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact chord
  exact prefix_rotation_impossible sym (eq.symm ▸ max)
    (vertexPath_take max.1 _) (vertexPath_drop max.1 _)
    (cut_take_nonempty (by omega)) (cut_drop_nonempty hi) (eq.symm ▸ outside) h1 h2

theorem no_consecutive_attachment {p q : List V} {i : Nat} {u v : V}
    (max : Longest E p) (hi : i+1 < p.length)
    (detour : VertexPath E q) (hq : q ≠ []) (disj : PieceDisjoint p q)
    (qfirst : q.head? = some u) (qlast : q.getLast? = some v)
    (enter : E (p[i]'(by omega)) u) (exit : E v p[i+1]) : False := by
  let a := p.take (i+1)
  let b := p.drop (i+1)
  have eq : a++b=p := List.take_append_drop _ _
  have alast : a.getLast? = some (p[i]'(by omega)) := cut_last (by omega)
  have bfirst : b.head? = some p[i+1] := cut_first hi
  have e1 : Boundary E a q := by
    intro x y hx hy
    rw [alast] at hx
    rw [qfirst] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact enter
  have e2 : Boundary E q b := by
    intro x y hx hy
    rw [qlast] at hx
    rw [bfirst] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact exit
  exact insertion_impossible (eq.symm ▸ max) (vertexPath_take max.1 _) (vertexPath_drop max.1 _)
    detour (cut_take_nonempty (by omega)) (cut_drop_nonempty hi) hq (eq.symm ▸ disj) e1 e2

#print axioms no_start_adjacency
#print axioms no_head_successor
#print axioms no_consecutive_attachment
end Wow199.Splice

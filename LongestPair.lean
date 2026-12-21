import LongestSuccessors
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

/-- Pairwise nonadjacency of successors of two attachment vertices having
    an off-path detour. This is the two-successor rotation in the direct proof. -/
theorem no_pair_successor (sym : ∀ {x y : V}, E x y → E y x)
    {p q : List V} {i j : Nat} {u v : V} (maximal : Longest E p)
    (hij : i < j) (hj : j+1 < p.length)
    (detour : VertexPath E q) (hq : q ≠ []) (disj : PieceDisjoint p q)
    (qfirst : q.head? = some u) (qlast : q.getLast? = some v)
    (enter : E (p[i]'(by omega)) u) (leave : E v (p[j]'(by omega))) :
    ¬ E (p[i+1]'(by omega)) p[j+1] := by
  intro chord
  let a := p.take (i+1)
  let b := (p.drop (i+1)).take (j-i)
  let c := p.drop (j+1)
  have decomp : a++b++c=p := by
    have ee : i+1+(j-i)=j+1 := by omega
    have hdrop : (p.drop (i+1)).drop (j-i)=c := by rw [List.drop_drop,ee]
    rw [List.append_assoc, ←hdrop]
    change p.take (i+1) ++ ((p.drop (i+1)).take (j-i) ++ (p.drop (i+1)).drop (j-i)) = p
    rw [List.take_append_drop,List.take_append_drop]
  have alast : a.getLast? = some (p[i]'(by omega)) := cut_last (by omega)
  have bfirst : b.head? = some (p[i+1]'(by omega)) := by
    rw [show b = (p.drop (i+1)).take (j-i) from rfl,List.head?_take,
      ite_eq_right (by omega)]
    exact cut_first (by omega)
  have blast : b.getLast? = some (p[j]'(by omega)) := by
    have ed : i+1+(j-i-1)=j := by omega
    rw [show b = (p.drop (i+1)).take (j-i) from rfl,List.getLast?_take,
      ite_eq_right (by omega),List.getElem?_drop,ed,List.getElem?_eq_getElem (by omega : j < p.length)]
    rfl
  have cfirst : c.head? = some p[j+1] := cut_first hj
  have rentry : Boundary E a q := by
    intro x y hx hy
    rw [alast] at hx
    rw [qfirst] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact enter
  have rexit : Boundary E q b.reverse := by
    intro x y hx hy
    rw [qlast] at hx
    rw [List.head?_reverse,blast] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact leave
  have rjump : Boundary E b.reverse c := by
    intro x y hx hy
    rw [List.getLast?_reverse,bfirst] at hx
    rw [cfirst] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact chord
  have hb : b ≠ [] := fun h => by rw [h] at bfirst; contradiction
  exact middle_rotation_impossible sym (decomp.symm ▸ maximal)
    (vertexPath_take maximal.1 _) (vertexPath_take (vertexPath_drop maximal.1 _) _)
    (vertexPath_drop maximal.1 _) detour
    (cut_take_nonempty (by omega)) hb (cut_drop_nonempty hj) hq
    (decomp.symm ▸ disj) rentry rexit rjump

#print axioms no_pair_successor
end Wow199.Splice

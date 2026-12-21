import GatewayEndedCovers

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

private theorem cover_mem {X : V → Prop} {ps : List (List V)}
    (c : Cover E X ps) {p : List V} (hp : p ∈ ps) {x : V} (hx : x ∈ p) : X x :=
  (c.spans x).mp (List.mem_flatten.mpr ⟨p,hp,hx⟩)

theorem cover_union {X Y : V → Prop} {ps qs : List (List V)}
    (cp : Cover E X ps) (cq : Cover E Y qs) (disj : ∀ x, X x → ¬ Y x) :
    Cover E (fun x => X x ∨ Y x) (ps++qs) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact cp.nonempty p h
    · exact cq.nonempty p h
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact cp.paths p h
    · exact cq.paths p h
  · refine List.pairwise_append.mpr ⟨cp.disj,cq.disj,?_⟩
    intro p hp q hq x hx y hy eq
    subst y
    exact disj x (cover_mem cp hp hx) (cover_mem cq hq hy)
  · intro x
    simp only [List.flatten_append,List.mem_append,cp.spans,cq.spans]

private theorem forward_boundary {X : V → Prop} {ps : List (List V)}
    {gate p q : List V} (c : Cover E X ps) (hp : p ∈ ps)
    (hq : EndsIn gate q) (cross : ∀ x, X x → ∀ y ∈ gate, E x y) :
    Boundary E p q := by
  obtain ⟨y,hy,he⟩ := hq.1
  intro u v hu hv
  have e : y = v := Option.some.inj (he.symm.trans hv)
  subst v
  exact cross u (cover_mem c hp (List.mem_of_getLast? hu)) y hy

private theorem backward_boundary {X : V → Prop} {ps : List (List V)}
    {gate p q : List V} (c : Cover E X ps) (hq : q ∈ ps)
    (hp : EndsIn gate p) (sym : ∀ {x y : V}, E x y → E y x)
    (cross : ∀ x, X x → ∀ y ∈ gate, E x y) :
    Boundary E p q := by
  obtain ⟨x,hx,he⟩ := hp.2
  intro u v hu hv
  have e : x = u := Option.some.inj (he.symm.trans hu)
  subst u
  exact sym (cross v (cover_mem c hq (List.mem_of_head? hv)) x hx)

private theorem assemble {Z : V → Prop} {first last : List V} {p rest : List (List V)}
    (c : Cover E Z p) (eq : p = first :: rest ++ [last])
    (chain : Chain (Boundary E) p) :
    VertexPath E p.flatten ∧ (∀ x, x ∈ p.flatten ↔ Z x) ∧
      p.flatten.head? = first.head? ∧ p.flatten.getLast? = last.getLast? := by
  refine ⟨verified_order_flattens p c.nonempty c.paths c.disj chain,c.spans,?_⟩
  have hf := c.nonempty first (by simp [eq])
  have hl := c.nonempty last (by simp [eq])
  rw [eq]
  constructor
  · change (first ++ (rest++[last]).flatten).head? = first.head?
    rw [List.head?_append,List.head?_eq_some_head hf]; rfl
  · change (first ++ (rest++[last]).flatten).getLast? = last.getLast?
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.getLast?_append,List.getLast?_eq_some_getLast hl,Option.some_or]

theorem fill_one_gap {X Y : V → Prop} {gate a b u : List V}
    (outer : Cover E X [a,b]) (middle : Cover E Y [u])
    (ue : EndsIn gate u) (disj : ∀ x, X x → ¬ Y x)
    (sym : ∀ {x y : V}, E x y → E y x)
    (cross : ∀ x, X x → ∀ y ∈ gate, E x y) :
    let p := [a,u,b].flatten
    VertexPath E p ∧ (∀ x, x ∈ p ↔ X x ∨ Y x) ∧
      p.head? = a.head? ∧ p.getLast? = b.getLast? := by
  have h := cover_union outer middle disj
  have perm : ([a,b]++[u]).Perm [a,u,b] := (List.Perm.swap b u []).symm.cons a
  exact assemble (cover_perm h perm) (rest := [u]) rfl
    (.cons (forward_boundary outer (p := a) (by simp) ue cross)
      (.cons (backward_boundary outer (q := b) (by simp) ue sym cross) (.one b)))

theorem fill_two_gaps {X Y : V → Prop} {gate a b c u v : List V}
    (outer : Cover E X [a,b,c]) (middle : Cover E Y [u,v])
    (ue : EndsIn gate u) (ve : EndsIn gate v) (disj : ∀ x, X x → ¬ Y x)
    (sym : ∀ {x y : V}, E x y → E y x)
    (cross : ∀ x, X x → ∀ y ∈ gate, E x y) :
    let p := [a,u,b,v,c].flatten
    VertexPath E p ∧ (∀ x, x ∈ p ↔ X x ∨ Y x) ∧
      p.head? = a.head? ∧ p.getLast? = c.getLast? := by
  have h := cover_union outer middle disj
  have perm1 : [a,b,c,u,v].Perm [a,b,u,c,v] := ((List.Perm.swap c u [v]).symm.cons b).cons a
  have perm2 : [a,b,u,c,v].Perm [a,u,b,c,v] := (List.Perm.swap b u [c,v]).symm.cons a
  have perm3 : [a,u,b,c,v].Perm [a,u,b,v,c] := (((List.Perm.swap c v []).symm.cons b).cons u).cons a
  exact assemble (cover_perm h (perm1.trans (perm2.trans perm3))) (rest := [u,b,v]) rfl
    (.cons (forward_boundary outer (p := a) (by simp) ue cross)
      (.cons (backward_boundary outer (q := b) (by simp) ue sym cross)
        (.cons (forward_boundary outer (p := b) (by simp) ve cross)
          (.cons (backward_boundary outer (q := c) (by simp) ve sym cross) (.one c)))))

theorem reverse_front_piece {X : V → Prop} {p : List V} {ps : List (List V)}
    (sym : ∀ {x y : V}, E x y → E y x) (cov : Cover E X (p::ps)) :
    Cover E X (p.reverse::ps) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact orient_ne_nil true (cov.nonempty p (by simp))
    · exact cov.nonempty q (by simp [h])
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact vertexPath_rev sym (cov.paths p (by simp))
    · exact cov.paths q (by simp [h])
  · have hh := List.pairwise_cons.mp cov.disj
    exact List.pairwise_cons.mpr ⟨fun q hq => disj_reverse_left (hh.1 q hq),hh.2⟩
  · intro x
    simpa only [List.flatten_cons,List.mem_append,List.mem_reverse] using cov.spans x

theorem reverse_gateway_ends {gate p : List V} (ends : EndsIn gate p) :
    EndsIn gate p.reverse := by
  obtain ⟨⟨u,hu,h1⟩,⟨v,hv,h2⟩⟩ := ends
  exact ⟨⟨v,hv,by simpa only [List.head?_reverse] using h2⟩,
    ⟨u,hu,by simpa only [List.getLast?_reverse] using h1⟩⟩

theorem fill_one_gap_with_facing_root {X Y : V → Prop}
    {gate a b u : List V} {root : V}
    (outer : Cover E X [a,b]) (middle : Cover E Y [u])
    (ue : EndsIn gate u) (ur : u.head? = some root)
    (disj : ∀ x, X x → ¬ Y x)
    (sym : ∀ {x y : V}, E x y → E y x)
    (cross : ∀ x, X x → ∀ y ∈ gate, E x y) (faceRight : Bool) :
    ∃ t : List V, (if faceRight then t.getLast? else t.head?) = some root ∧
      (let p := [a,t,b].flatten
      VertexPath E p ∧ (∀ x, x ∈ p ↔ X x ∨ Y x) ∧
        p.head? = a.head? ∧ p.getLast? = b.getLast?) := by
  cases faceRight
  · exact ⟨u,ur,fill_one_gap outer middle ue disj sym cross⟩
  · exact ⟨u.reverse,by simpa [List.getLast?_reverse] using ur,
      fill_one_gap outer (reverse_front_piece sym middle)
        (reverse_gateway_ends ue) disj sym cross⟩

/-- Place the requested gateway at either side of either hole, before
assembling the outside paths. The overall first and last ends are unchanged. -/
theorem fill_two_gaps_with_facing_root {X Y : V → Prop}
    {gate a b c u v : List V} {root : V}
    (outer : Cover E X [a,b,c]) (middle : Cover E Y [u,v])
    (ue : EndsIn gate u) (ve : EndsIn gate v) (ur : u.head? = some root)
    (disj : ∀ x, X x → ¬ Y x)
    (sym : ∀ {x y : V}, E x y → E y x)
    (cross : ∀ x, X x → ∀ y ∈ gate, E x y)
    (second faceRight : Bool) :
    ∃ l r : List V, (let t := if second then r else l
      (if faceRight then t.getLast? else t.head?) = some root) ∧
      (let p := [a,l,b,r,c].flatten
      VertexPath E p ∧ (∀ x, x ∈ p ↔ X x ∨ Y x) ∧
        p.head? = a.head? ∧ p.getLast? = c.getLast?) := by
  have rev := reverse_front_piece sym middle
  have ure := reverse_gateway_ends ue
  have revroot : u.reverse.getLast? = some root := by
    simpa only [List.getLast?_reverse] using ur
  cases second <;> cases faceRight
  · exact ⟨u,v,ur,fill_two_gaps outer middle ue ve disj sym cross⟩
  · exact ⟨u.reverse,v,revroot,fill_two_gaps outer rev ure ve disj sym cross⟩
  · exact ⟨v,u,ur,fill_two_gaps outer (cover_perm middle (List.Perm.swap v u []))
      ve ue disj sym cross⟩
  · exact ⟨v,u.reverse,revroot,fill_two_gaps outer
      (cover_perm rev (List.Perm.swap v u.reverse [])) ve ure disj sym cross⟩

#print axioms fill_one_gap_with_facing_root
#print axioms fill_two_gaps_with_facing_root
#print axioms reverse_front_piece
#print axioms reverse_gateway_ends
#print axioms fill_one_gap
#print axioms fill_two_gaps
end Wow199.Splice

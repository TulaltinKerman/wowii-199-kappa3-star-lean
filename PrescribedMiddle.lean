import MarkedMiddle

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {gate remote xs p q t : List V} {ps : List (List V)} {c i j e : V}

theorem TipData.flip (d : TipData E xs c i j) : TipData E xs c j i :=
  ⟨d.nd,d.bd,d.cj,d.ci,d.ij.symm,d.hj,d.hi,⟨d.out.1,d.out.2.2,d.out.2.1⟩,
    fun x hx => (d.see x hx).symm⟩

theorem MarkedCover.congr {Y : V → Prop} (h : MarkedCover E X c e)
    (eq : ∀ x, X x ↔ Y x) : MarkedCover E Y c e := by
  obtain ⟨a,b,m,ah,be,n,cov⟩ := h
  exact ⟨a,b,m,ah,be,n,{cov with spans := fun x => (cov.spans x).trans (eq x)}⟩

theorem marked_flip (h : MarkedCover E (Outside xs c j i) c e) :
    MarkedCover E (Outside xs c i j) c e :=
  h.congr (by intro x; simp only [Outside,or_comm,or_assoc])

/-- Preserve both designated heads while orienting the last piece outwards. -/
theorem marked_from_heads (sym : ∀ {x y : V}, E x y → E y x)
    (cov : Cover E X (q::p::ps)) (hq : q.head? = some c) (hp : p.head? = some e)
    (n : ps.length ≤ 1) : MarkedCover E X c e := by
  have rev := reverse_front_piece sym (swapFront cov)
  have perm : (p.reverse :: q :: ps).Perm (q :: (ps ++ [p.reverse])) :=
    List.perm_append_comm (l₁ := [p.reverse]) (l₂ := q::ps)
  exact ⟨q,p.reverse,ps,hq,by simpa only [List.getLast?_reverse] using hp,n,
    cover_perm rev perm⟩

theorem TipData.protect [DecidableEq V] (d : TipData E xs c i j)
    (sym : ∀ {x y : V}, E x y → E y x) (mem : e ∈ xs) :
    ∃ p ps, Cover E (fun x => x ∈ xs) (p::ps) ∧ p.head? = some e ∧ ps.length ≤ 2 := by
  obtain ⟨p,ps,⟨h,he⟩,n⟩ := protected_cover_of_independence_bound sym d.nd mem
    (k := 3) (fun w wn wi wh => d.bd w wn wi (fun x hx => Or.inl (wh x hx)))
  exact ⟨p,ps,h,he,Nat.le_of_succ_le_succ n⟩

/-- Finish by adjoining c-j after i has already been placed. -/
theorem close_with_leaf (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j)
    (cov : Cover E (fun x => x = i ∨ x ∈ xs) (p::ps))
    (hp : p.head? = some e) (n : ps.length ≤ 1) :
    MarkedCover E (Outside xs c i j) c e := by
  have step := addFront cov (i := j) (by simp [Ne.symm d.ij,d.out.2.2])
  have done := prependFront step (i := c) (by simp [d.ci,d.cj,d.out.1])
    (by intro v hv; have eq : j = v := Option.some.inj hv; subst v; exact d.hj)
  exact (marked_from_heads sym done rfl hp n).congr
    (by intro x; simp only [Outside,or_left_comm,or_comm,or_assoc])

theorem prescribed_short (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j)
    (cov : Cover E (fun x => x ∈ xs) (p::ps))
    (hp : p.head? = some e) (n : ps.length ≤ 1) :
    MarkedCover E (Outside xs c i j) c e := by
  rcases touch_tail cov (p := p) (by simp) d.see with hi|hj
  · apply close_with_leaf sym d (choose_leaf_tail sym cov d.out.2.1 hi) _ n
    rw [List.head?_append,hp]; rfl
  · apply marked_flip
    apply close_with_leaf sym d.flip (choose_leaf_tail sym cov d.out.2.2 hj) _ n
    rw [List.head?_append,hp]; rfl

/-- The two unmarked pieces end at different leaves. -/
theorem prescribed_distinct (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j)
    (cov : Cover E (fun x => x ∈ xs) [p,q,t])
    (hp : p.head? = some e) (hq : AtTail E i q) (ht : AtTail E j t) :
    MarkedCover E (Outside xs c i j) c e := by
  have step := choose_leaf_tail sym (frontToEnd cov) d.out.2.1 hq
  have rev := reverse_front_piece sym (frontToEnd step)
  have jj := prependFront rev (i := j) (by simp [Ne.symm d.ij,d.out.2.2])
    (by intro v hv; exact ht v (by simpa only [List.head?_reverse] using hv))
  have done := prependFront jj (i := c) (by simp [d.cj,d.ci,d.out.1])
    (by intro v hv; have eq : j = v := Option.some.inj hv; subst v; exact d.hj)
  exact (marked_from_heads sym done rfl hp (by simp)).congr
    (by intro x; simp only [Outside,or_left_comm,or_comm,or_assoc])

theorem prescribed_three (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j)
    (cov : Cover E (fun x => x ∈ xs) [p,q,t])
    (hp : p.head? = some e) :
    MarkedCover E (Outside xs c i j) c e := by
  rcases touch_tail cov (p := q) (by simp) d.see with qi|qj <;>
    rcases touch_tail cov (p := t) (by simp) d.see with ti|tj
  · have joined := join_tails sym (frontToEnd cov) d.out.2.1 qi ti
    exact close_with_leaf sym d (swapFront joined) hp (by simp)
  · exact prescribed_distinct sym d cov hp qi tj
  · exact prescribed_distinct sym d (swapBack cov) hp ti qj
  · have joined := join_tails sym (frontToEnd cov) d.out.2.2 qj tj
    exact marked_flip (close_with_leaf sym d.flip (swapFront joined) hp (by simp))

theorem prescribed_outer [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j) (he : e ∈ xs) :
    MarkedCover E (Outside xs c i j) c e := by
  obtain ⟨p,ps,cov,hp,n⟩ := d.protect sym he
  match ps with
  | [] => exact prescribed_short sym d cov hp (by simp)
  | [_] => exact prescribed_short sym d cov hp (by simp)
  | [q,t] => exact prescribed_three sym d cov hp
  | _::_::_::_ => simp at n

theorem prescribed_middle [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote) (he : e ∈ xs) :
    ∃ l, SpanningEnds E (PlusGate (Outside xs c i j) gate remote) c e l :=
  fill_marked g (prescribed_outer g.sym d he)

#print axioms prescribed_short
#print axioms prescribed_three
#print axioms prescribed_outer
#print axioms prescribed_middle
end Wow199.Splice

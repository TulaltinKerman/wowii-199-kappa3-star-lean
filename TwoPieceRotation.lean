import IncidenceBounds
import CycleCoverRotation

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X Y : V → Prop}
variable {ps : List (List V)} {p q k : List V} {z y : V}

def TwoBound (E : V → V → Prop) (X : V → Prop) : Prop :=
  ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
      (∀ x ∈ w, X x) → w.length ≤ 2

theorem minimum_one_two [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (kn : k.Nodup) (ke : k ≠ []) (bd : TwoBound E (fun x => x ∈ k)) :
    (∃ p, Cover E (fun x => x ∈ k) [p]) ∨
      (∃ p q, MinimumCover E (fun x => x ∈ k) [p,q]) := by
  obtain ⟨ps,h⟩ := exists_minimum_cover E k kn
  obtain ⟨nd,ind⟩ := minimum_cover_heads_independent sym h (k.head ke)
  have b := bd _ nd ind (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply side_coverage h.1 ha
    cases a with
    | nil => exact False.elim (h.1.nonempty _ ha rfl)
    | cons u l => simp [List.headD])
  rw [List.length_map] at b
  match ps with
  | [] =>
    have hx := (h.1.spans _).mpr (List.head_mem ke)
    simp at hx
  | [a] => exact Or.inl ⟨a,h.1⟩
  | [a,b] => exact Or.inr ⟨a,b,h⟩
  | _::_::_::_ => simp at b

theorem minimum_swap (h : MinimumCover E X [p,q]) : MinimumCover E X [q,p] :=
  ⟨swapFront h.1,fun qs hq => h.2 qs hq⟩

theorem first_last_no_edge [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (h : MinimumCover E X [p,q]) {a b : V}
    (ap : p.getLast? = some a) (bq : q.head? = some b) : ¬ E a b := by
  intro e
  have ne : p ≠ q := by
    intro eq
    have dis := (List.pairwise_cons.mp h.1.disj).1 q (by simp)
    have hm := List.mem_of_getLast? ap
    exact dis _ hm _ (eq ▸ hm) rfl
  apply no_oriented_join sym h (by simp) (by simp) ne false false
  intro x y hx hy
  change p.getLast? = some x at hx
  change q.head? = some y at hy
  have ax := Option.some.inj (ap.symm.trans hx)
  have by' := Option.some.inj (bq.symm.trans hy)
  subst x; subst y
  exact e

/-- In a minimum two-path cover under α ≤ 2 each piece is either a
singleton or closes into a cycle, so an arbitrary vertex can be exposed. -/
theorem expose_in_two [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (h : MinimumCover E X [p,q]) (bd : TwoBound E X) (hz : z ∈ p) :
    ∃ l, Starts E (fun x => x ∈ p) z l := by
  have hp := h.1.paths p (by simp)
  by_cases start : p.head? = some z
  · exact ⟨p,start,hp,fun _ => Iff.rfl⟩
  have qn := h.1.nonempty q (by simp)
  have qh := List.head?_eq_some_head qn
  have wq := List.mem_of_head? qh
  have dis := (List.pairwise_cons.mp h.1.disj).1 q (by simp)
  have ne : p ≠ q := by
    intro eq
    exact dis z hz z (eq ▸ hz) rfl
  have link : Boundary E p p := by
    intro x y hx hy
    have xp := List.mem_of_getLast? hx
    have yp := List.mem_of_head? hy
    have xy : x ≠ y := by
      intro he
      subst y
      cases p with
      | nil => contradiction
      | cons a l =>
        have e : a = x := Option.some.inj hy
        subst a
        have ln : l ≠ [] := by
          intro e
          subst l
          have eq := List.mem_singleton.mp hz
          subst z
          exact start rfl
        change ([x] ++ l).getLast? = some x at hx
        rw [List.getLast?_append,List.getLast?_eq_some_getLast ln] at hx
        have hm : l.getLast ln = x := Option.some.inj hx
        exact (List.nodup_cons.mp hp.1).1 (hm ▸ List.getLast_mem ln)
    have xw := first_last_no_edge sym h hx qh
    have yw : ¬ E y (q.head qn) := by
      intro e
      apply no_oriented_join sym h (by simp) (by simp) ne true false
      intro u v hu hv
      change p.reverse.getLast? = some u at hu
      change q.head? = some v at hv
      rw [List.getLast?_reverse,hy] at hu
      have yu := Option.some.inj hu
      have wv := Option.some.inj (qh.symm.trans hv)
      subst u; subst v
      exact e
    apply Classical.byContradiction
    intro miss
    have n : [x,y,q.head qn].Nodup := by
      simp [xy,dis _ xp _ wq,dis _ yp _ wq]
    have ind : [x,y,q.head qn].Pairwise (fun a b => ¬ E a b) := by
      simp [List.pairwise_cons,miss,xw,yw]
    have sub := side_coverage h.1 (q := p) (by simp)
    have sub' := side_coverage h.1 (q := q) (by simp)
    have bad := bd _ n ind (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | e
      · exact sub _ xp
      · exact sub _ yp
      · exact e.symm ▸ (sub' _ wq))
    simp at bad
  obtain ⟨l,hl,perm,m⟩ := minimum_cover_expose_on_cycle h (p := p) (by simp) link hz
  exact ⟨l,hl,m.1.paths _ (by simp),fun _ => perm.mem_iff⟩

#print axioms minimum_one_two
#print axioms expose_in_two
end Wow199.Splice

import MinimumPathCover
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

def orient (flip : Bool) (p : List V) : List V := if flip then p.reverse else p

theorem orient_path (sym : ∀ {x y : V}, E x y → E y x)
    (f : Bool) {p : List V} (h : VertexPath E p) : VertexPath E (orient f p) := by
  cases f
  · exact h
  · exact vertexPath_rev sym h

theorem orient_mem {p : List V} {v : V} (f : Bool) : v ∈ orient f p ↔ v ∈ p := by
  cases f <;> simp [orient]

theorem orient_ne_nil {p : List V} (f : Bool) (h : p ≠ []) : orient f p ≠ [] := by
  cases f <;> simpa [orient] using h

theorem no_oriented_join [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    {X : V → Prop} {ps : List (List V)} (mini : MinimumCover E X ps)
    {p q : List V} (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q)
    (a b : Bool) : ¬ Boundary E (orient a p) (orient b q) := by
  intro link
  have qmem := (List.mem_erase_of_ne hne.symm).mpr hq
  let rest := (ps.erase p).erase q
  have perm : ps.Perm (p::q::rest) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase qmem).cons p)
  have cov := cover_perm mini.1 perm
  let p' := orient a p
  let q' := orient b q
  have hpd := List.pairwise_cons.mp cov.disj
  have hqd := List.pairwise_cons.mp hpd.2
  have dis : PieceDisjoint p' q' := fun x hx y hy => hpd.1 q (by simp)
    x ((orient_mem a).mp hx) y ((orient_mem b).mp hy)
  have path := join (orient_path sym a (cov.paths p (by simp)))
    (orient_path sym b (cov.paths q (by simp))) dis link
  have joined : Cover E X ((p'++q')::rest) := by
    constructor
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ List.append_ne_nil_of_left_ne_nil
          (orient_ne_nil a (cov.nonempty p (by simp))) q'
      · exact cov.nonempty l (by simp [h])
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ path
      · exact cov.paths l (by simp [h])
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hqd.2⟩
      intro r hr x hx y hy
      rcases List.mem_append.mp hx with hx|hx
      · exact hpd.1 r (by simp [hr]) x ((orient_mem a).mp hx) y hy
      · exact hqd.1 r hr x ((orient_mem b).mp hx) y hy
    · intro v
      have hh := cov.spans v
      simp only [List.flatten_cons,List.mem_append] at hh ⊢
      rw [←hh]
      simp only [p',q',orient_mem,or_assoc]
  have lb := mini.2 ((p'++q')::rest) joined
  have lens := perm.length_eq
  simp at lb lens
  omega

theorem minimum_cover_heads_independent [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    {X : V → Prop} {ps : List (List V)} (mini : MinimumCover E X ps)
    (fallback : V) :
    (ps.map (fun p => p.headD fallback)).Nodup ∧
      (ps.map (fun p => p.headD fallback)).Pairwise (fun x y => ¬ E x y) := by
  have hp (p : List V) (hm : p ∈ ps) : p.headD fallback ∈ p := by
    cases p with
    | nil => exact False.elim (mini.1.nonempty [] hm rfl)
    | cons x xs => simp [List.headD]
  constructor
  · rw [List.Nodup, List.pairwise_map]
    exact mini.1.disj.imp_of_mem (fun h1 h2 hd => hd _ (hp _ h1) _ (hp _ h2))
  · rw [List.pairwise_map]
    apply mini.1.disj.imp_of_mem
    intro p q hm1 hm2 hd chord
    have ne : p ≠ q := by
      intro e; subst q
      exact hd _ (hp _ hm1) _ (hp _ hm1) rfl
    have h1 : (orient true p).getLast? = some (p.headD fallback) := by
      unfold orient
      simp only [Bool.true_eq,ite_eq_left,List.getLast?_reverse]
      cases p with
      | nil => exact False.elim (mini.1.nonempty [] hm1 rfl)
      | cons x xs => rfl
    have h2 : (orient false q).head? = some (q.headD fallback) := by
      cases q with
      | nil => exact False.elim (mini.1.nonempty [] hm2 rfl)
      | cons x xs => rfl
    apply no_oriented_join sym mini hm1 hm2 ne true false
    intro x y hx hy
    rw [h1] at hx
    rw [h2] at hy
    have e1 := Option.some.inj hx
    have e2 := Option.some.inj hy
    subst x; subst y
    exact chord

#print axioms no_oriented_join
#print axioms minimum_cover_heads_independent
end Wow199.Splice

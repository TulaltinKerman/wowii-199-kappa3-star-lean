import FlexibleOuterCover

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {p q t : List V} {ps : List (List V)} {c i j : V}

/-- Independence bound on X together with c. -/
def ThreeBound (E : V → V → Prop) (X : V → Prop) (c : V) : Prop :=
  ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
    (∀ x ∈ w, X x ∨ x = c) → w.length ≤ 3

def AtHead (E : V → V → Prop) (c : V) (p : List V) : Prop :=
  ∀ x, p.head? = some x → E c x

def AtTail (E : V → V → Prop) (i : V) (p : List V) : Prop :=
  ∀ x, p.getLast? = some x → E i x

theorem swapFront (h : Cover E X (p::q::ps)) : Cover E X (q::p::ps) :=
  cover_perm h (List.Perm.swap q p ps)

theorem swapBack (h : Cover E X [p,q,t]) : Cover E X [p,t,q] :=
  cover_perm h ((List.Perm.swap t q []).cons p)

theorem frontToEnd (h : Cover E X [p,q,t]) : Cover E X [q,t,p] :=
  swapBack (swapFront h)

theorem singletonCover (E : V → V → Prop) (x : V) :
    Cover E (fun v => v = x) [[x]] := by
  have h := a_cover_exists E [x] (by simp)
  exact { h with spans := fun v => by simp }

theorem addFront (cov : Cover E X ps) (out : ¬ X i) :
    Cover E (fun v => v = i ∨ X v) ([i]::ps) :=
  cover_union (singletonCover E i) cov (by rintro _ rfl; exact out)

theorem prependFront (cov : Cover E X (p::ps)) (out : ¬ X i)
    (link : AtHead E i p) :
    Cover E (fun v => v = i ∨ X v) ((i::p)::ps) :=
  cover_join_first (addFront cov out) (by
    intro x y hx hy
    have e : i = x := Option.some.inj hx
    subst x
    exact link y hy)

theorem touch_tail (cov : Cover E X ps) (hp : p ∈ ps)
    (see : ∀ x, X x → E i x ∨ E j x) : AtTail E i p ∨ AtTail E j p := by
  have hn := cov.nonempty _ hp
  have he := List.getLast?_eq_some_getLast hn
  have hx := (cov.spans _).mp (List.mem_flatten.mpr ⟨p,hp,List.mem_of_getLast? he⟩)
  rcases see _ hx with h|h
  · exact Or.inl (fun _ he' => (Option.some.inj (he.symm.trans he')) ▸ h)
  · exact Or.inr (fun _ he' => (Option.some.inj (he.symm.trans he')) ▸ h)

/-- Connect the two last ends through i, keeping both original heads free. -/
theorem join_tails (sym : ∀ {x y : V}, E x y → E y x)
    (cov : Cover E X (p::q::ps)) (oi : ¬ X i)
    (ep : AtTail E i p) (eq : AtTail E i q) :
    Cover E (fun v => v = i ∨ X v) ((p ++ (i::q.reverse))::ps) := by
  have rev := reverse_front_piece sym (swapFront cov)
  have pre := prependFront rev oi (by
    intro x hx
    exact eq x (by simpa only [List.head?_reverse] using hx))
  apply cover_join_first (swapFront pre)
  intro x y hx hy
  have ey : i = y := Option.some.inj hy
  subst y
  exact sym (ep x hx)

/-- The free head of p survives the join, even when p is a singleton. -/
theorem head_join (cov : Cover E X (p::ps)) (hp : AtHead E c p) (q : List V) :
    AtHead E c (p ++ q) := by
  have ne := cov.nonempty p (by simp)
  intro x hx
  apply hp
  rw [List.head?_append,List.head?_eq_some_head ne] at hx
  rw [List.head?_eq_some_head ne]
  exact hx

theorem choose_leaf_tail (sym : ∀ {x y : V}, E x y → E y x)
    (cov : Cover E X (p::ps)) (oi : ¬ X i)
    (ep : AtTail E i p) :
    Cover E (fun v => v = i ∨ X v) ((p ++ [i])::ps) := by
  apply cover_join_first (swapFront (addFront cov oi))
  intro x y hx hy
  have ey : i = y := Option.some.inj hy
  subst y
  exact sym (ep x hx)
end Wow199.Splice


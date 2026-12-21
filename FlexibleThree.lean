import MiddleTools

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {p q t : List V} {ps : List (List V)} {c i j : V}

/-- The heads of a minimum cover either use fewer than three paths, or
one of those heads is adjacent to c. Only the bound on X ∪ {c} is used. -/
theorem minimum_three_center [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    (mini : MinimumCover E X ps) (out : ¬ X c) (bd : ThreeBound E X c) :
    ps.length ≤ 2 ∨ ∃ p q t, Cover E X [p,q,t] ∧ AtHead E c p := by
  let w := ps.map (fun p => p.headD c)
  obtain ⟨wn,wi⟩ := minimum_cover_heads_independent sym mini c
  have wm (v : V) (hv : v ∈ w) : X v := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    apply (mini.1.spans _).mp
    apply List.mem_flatten.mpr
    refine ⟨l,hl,?_⟩
    cases l with
    | nil => exact False.elim (mini.1.nonempty [] hl rfl)
    | cons a l => simp [List.headD]
  have wl : w.length = ps.length := List.length_map _
  have ub := bd w wn wi (fun v hv => Or.inl (wm v hv))
  by_cases small : ps.length ≤ 2
  · exact Or.inl small
  right
  have touch : ∃ v ∈ w, E c v := by
    apply Classical.byContradiction
    intro h
    have cn : (c::w).Nodup :=
      List.nodup_cons.mpr ⟨fun m => out (wm c m),wn⟩
    have cc : (c::w).Pairwise (fun x y => ¬ E x y) :=
      List.pairwise_cons.mpr ⟨fun v hv e => h ⟨v,hv,e⟩,wi⟩
    have imposs := bd (c::w) cn cc (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact Or.inr rfl
      · exact Or.inl (wm a h'))
    rw [List.length_cons] at imposs
    omega
  obtain ⟨v,hv,ev⟩ := touch
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have ae : AtHead E c a := by
    cases a with
    | nil => exact False.elim (mini.1.nonempty [] ha rfl)
    | cons x l =>
      intro y hy
      have e : x = y := Option.some.inj hy
      subst y
      exact ev
  have perm := List.perm_cons_erase ha
  have length := perm.length_eq
  rw [List.length_cons] at length
  have rest : (ps.erase a).length = 2 := by omega
  have split (l : List (List V)) (hn : l.length = 2) : ∃ q t, l = [q,t] := by
    match l with
    | [q,t] => exact ⟨q,t,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hn
  obtain ⟨q,t,eq⟩ := split _ rest
  rw [eq] at perm
  exact ⟨a,q,t,cover_perm mini.1 perm,ae⟩

/-- Choose two tails for the same leaf. Their path heads remain untouched.
The head that sees c may be on the remaining third path. -/
theorem three_shared_leaf (sym : ∀ {x y : V}, E x y → E y x)
    (cov : Cover E X [p,q,t]) (hp : AtHead E c p)
    (oi : ¬ X i) (oj : ¬ X j) (see : ∀ x, X x → E i x ∨ E j x) :
    ∃ k a b, (k = i ∨ k = j) ∧ Cover E (fun v => v = k ∨ X v) [a,b] ∧ AtHead E c a := by
  have usePair {x y z : List V} {k : V}
      (hc : Cover E X [x,y,z]) (ok : ¬ X k) (lk : k = i ∨ k = j)
      (ex : AtTail E k x) (ey : AtTail E k y)
      (hc' : AtHead E c x ∨ AtHead E c z) :
      ∃ k a b, (k = i ∨ k = j) ∧ Cover E (fun v => v = k ∨ X v) [a,b] ∧ AtHead E c a := by
    have h := join_tails sym hc ok ex ey
    rcases hc' with hx|hz
    · exact ⟨k,_,_,lk,h,head_join hc hx _⟩
    · exact ⟨k,_,_,lk,swapFront h,hz⟩
  have s1 := touch_tail cov (p := p) (by simp) see
  have s2 := touch_tail cov (p := q) (by simp) see
  have s3 := touch_tail cov (p := t) (by simp) see
  rcases s1 with pi | pj
  · rcases s2 with qi | qj
    · exact usePair cov oi (Or.inl rfl) pi qi (Or.inl hp)
    · rcases s3 with ti | tj
      · exact usePair (swapBack cov) oi (Or.inl rfl) pi ti (Or.inl hp)
      · exact usePair (frontToEnd cov) oj (Or.inr rfl) qj tj (Or.inr hp)
  · rcases s2 with qi | qj
    · rcases s3 with ti | tj
      · exact usePair (frontToEnd cov) oi (Or.inl rfl) qi ti (Or.inr hp)
      · exact usePair (swapBack cov) oj (Or.inr rfl) pj tj (Or.inl hp)
    · exact usePair cov oj (Or.inr rfl) pj qj (Or.inl hp)

theorem flexible_outer_three (sym : ∀ {x y : V}, E x y → E y x)
    (cov : Cover E X [p,q,t]) (hp : AtHead E c p)
    (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j)
    (outside : ¬ X c ∧ ¬ X i ∧ ¬ X j)
    (see : ∀ x, X x → E i x ∨ E j x) :
    ∃ a b r, (r = i ∨ r = j) ∧ a.head? = some c ∧
      Cover E (fun x => X x ∨ x = c ∨ x = i ∨ x = j) [a,b,[r]] := by
  obtain ⟨k,a,b,hk,h,he⟩ := three_shared_leaf sym cov hp outside.2.1 outside.2.2 see
  rcases hk with rfl | rfl
  · have h' := prependFront h (by simp [ci,outside.1]) he
    have hh := frontToEnd (addFront h' (i := j) (by simp [Ne.symm cj, Ne.symm ij,outside.2.2]))
    refine ⟨c::a,b,j,Or.inr rfl,rfl,?_⟩
    exact { hh with spans := fun x => by simpa only [or_assoc,or_left_comm,or_comm] using hh.spans x }
  · have h' := prependFront h (by simp [cj,outside.1]) he
    have hh := frontToEnd (addFront h' (i := i) (by simp [Ne.symm ci,ij,outside.2.1]))
    refine ⟨c::a,b,i,Or.inl rfl,rfl,?_⟩
    exact { hh with spans := fun x => by simpa only [or_assoc,or_left_comm,or_comm] using hh.spans x }
/-- Flexible cover, with no path-count or endpoint premise. -/
theorem flexible_outer [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    {xs : List V} (nd : xs.Nodup) (bd : ThreeBound E (fun x => x ∈ xs) c)
    (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j) (hi : E c i) (hj : E c j)
    (outside : c ∉ xs ∧ i ∉ xs ∧ j ∉ xs)
    (see : ∀ x ∈ xs, E i x ∨ E j x) :
    ∃ a m r, (r = i ∨ r = j) ∧ a.head? = some c ∧ m.length ≤ 1 ∧
      Cover E (fun x => x ∈ xs ∨ x = c ∨ x = i ∨ x = j) (a::(m++[[r]])) := by
  obtain ⟨ps,mini⟩ := exists_minimum_cover E xs nd
  rcases minimum_three_center sym mini outside.1 bd with h|⟨p,q,t,h,he⟩
  · exact flexible_outer_small mini.1 h ci cj ij hi hj outside see
  · obtain ⟨a,b,r,hr,ah,hh⟩ := flexible_outer_three sym h he ci cj ij outside see
    exact ⟨a,[b],r,hr,ah,by simp,hh⟩

#print axioms minimum_three_center
#print axioms three_shared_leaf
#print axioms flexible_outer_three
#print axioms flexible_outer
end Wow199.Splice

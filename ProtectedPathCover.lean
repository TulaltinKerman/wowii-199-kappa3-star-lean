import OrientedPathCover

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

def ProtectedCover (E : V → V → Prop) (X : V → Prop) (root : V)
    (p : List V) (ps : List (List V)) : Prop :=
  Cover E X (p :: ps) ∧ p.head? = some root

def MinimumProtectedCover (E : V → V → Prop) (X : V → Prop) (root : V)
    (p : List V) (ps : List (List V)) : Prop :=
  ProtectedCover E X root p ps ∧
    ∀ q qs, ProtectedCover E X root q qs → ps.length ≤ qs.length

theorem exists_minimum_protected_cover [DecidableEq V] (E : V → V → Prop)
    (xs : List V) (nd : xs.Nodup) {root : V} (mem : root ∈ xs) :
    ∃ p ps, MinimumProtectedCover E (fun x => x ∈ xs) root p ps := by
  let X := fun x => x ∈ xs
  let P := fun n => ∃ p ps, ProtectedCover E X root p ps ∧ ps.length = n
  let ss := xs.map fun x => [x]
  have hr : [root] ∈ ss := List.mem_map.mpr ⟨root,mem,rfl⟩
  have c := cover_perm (a_cover_exists E xs nd) (List.perm_cons_erase hr)
  have w : P (ss.erase [root]).length := ⟨[root],ss.erase [root],⟨c,rfl⟩,rfl⟩
  obtain ⟨n,⟨p,ps,hp,hn⟩,small⟩ := min_predicate P _ ⟨_,Nat.le_refl _,w⟩
  exact ⟨p,ps,hp,fun q qs hq => hn.symm ▸ small qs.length ⟨q,qs,hq,rfl⟩⟩

private theorem tail_cover {X : V → Prop} {p : List V} {ps : List (List V)}
    (h : Cover E X (p::ps)) : Cover E (fun v => X v ∧ v ∉ p) ps := by
  have hPair := List.pairwise_cons.mp h.disj
  refine ⟨fun r hr => h.nonempty r (List.mem_cons_of_mem _ hr),
    fun r hr => h.paths r (List.mem_cons_of_mem _ hr),hPair.2,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨r,hr,hvr⟩ := List.mem_flatten.mp hv
    exact ⟨(h.spans v).mp (List.mem_flatten.mpr ⟨r,List.mem_cons_of_mem _ hr,hvr⟩),
      fun hmem => hPair.1 r hr v hmem v hvr rfl⟩
  · intro hx
    have hv : v ∈ p ++ ps.flatten := by simpa only [List.flatten_cons] using (h.spans v).mpr hx.1
    exact (List.mem_append.mp hv).resolve_left hx.2

private theorem replace_tail {X : V → Prop} {p : List V} {ps qs : List (List V)}
    (h : Cover E X (p::ps)) (tail : Cover E (fun v => X v ∧ v ∉ p) qs) :
    Cover E X (p::qs) := by
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.nonempty _ (by simp)
    · exact tail.nonempty r hr
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.paths _ (by simp)
    · exact tail.paths r hr
  · apply List.pairwise_cons.mpr
    refine ⟨?_,tail.disj⟩
    intro r hr x hx y hy eq
    have hy' := (tail.spans y).mp (List.mem_flatten.mpr ⟨r,hr,hy⟩)
    exact hy'.2 (eq ▸ hx)
  · intro v
    rw [List.flatten_cons,List.mem_append,tail.spans]
    constructor
    · rintro (hp | ht)
      · exact (h.spans v).mp (List.mem_flatten.mpr ⟨p,by simp,hp⟩)
      · exact ht.1
    · intro hv
      by_cases hp : v ∈ p
      · exact Or.inl hp
      · exact Or.inr ⟨hv,hp⟩

theorem tail_of_minimum_protected_cover {X : V → Prop} {root : V}
    {p : List V} {ps : List (List V)} (h : MinimumProtectedCover E X root p ps) :
    MinimumCover E (fun v => X v ∧ v ∉ p) ps :=
  ⟨tail_cover h.1.1,fun qs c => h.2 p qs ⟨replace_tail h.1.1 c,h.1.2⟩⟩

theorem cover_join_first {X : V → Prop} {p q : List V} {rest : List (List V)}
    (cov : Cover E X (p::q::rest)) (link : Boundary E p q) : Cover E X ((p++q)::rest) := by
  have hpd := List.pairwise_cons.mp cov.disj
  have hqd := List.pairwise_cons.mp hpd.2
  have pq := join (cov.paths p (by simp)) (cov.paths q (by simp)) (hpd.1 q (by simp)) link
  constructor
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.append_ne_nil_of_left_ne_nil (cov.nonempty p (by simp)) q
    · exact cov.nonempty l (by simp [hl])
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact pq
    · exact cov.paths l (by simp [hl])
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hqd.2⟩
    intro r hr x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hpd.1 r (by simp [hr]) x hx y hy
    · exact hqd.1 r hr x hx y hy
  · intro v
    simpa only [List.flatten_cons,List.append_assoc] using cov.spans v

theorem protected_tail_has_no_forward_join [DecidableEq V] {X : V → Prop} {root : V}
    {p q : List V} {ps : List (List V)} (h : MinimumProtectedCover E X root p ps)
    (hq : q ∈ ps) : ¬ Boundary E p q := by
  intro link
  have perm : ps.Perm (q::ps.erase q) := List.perm_cons_erase hq
  have c := cover_join_first (cover_perm h.1.1 (perm.cons p)) link
  have he : (p++q).head? = some root := by simp [List.head?_append,h.1.2]
  have lo := h.2 (p++q) (ps.erase q) ⟨c,he⟩
  have ll := perm.length_eq
  simp only [List.length_cons] at ll
  omega

/-- Choosing the free end of the rooted path and one end of each other path
produces an independent set while keeping the designated endpoint. -/
theorem minimum_protected_cover_independent_ends [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x) {X : V → Prop} {root : V}
    {p : List V} {ps : List (List V)} (h : MinimumProtectedCover E X root p ps) :
    ∃ ends : List V, ends.Nodup ∧ ends.Pairwise (fun x y => ¬ E x y) ∧
      (∀ v ∈ ends, X v) ∧ ends.length = (p::ps).length := by
  let tail := ps.map (fun path => path.headD root)
  have pp : p ≠ [] := h.1.1.nonempty p (by simp)
  let final := p.getLast pp
  have pl : p.getLast? = some final := List.getLast?_eq_some_getLast pp
  have pf : final ∈ p := List.mem_of_getLast? pl
  have tc := tail_of_minimum_protected_cover h
  have head_mem (path : List V) (hh : path ∈ ps) :
      path.head? = some (path.headD root) := by
    cases path with
    | nil => exact False.elim (tc.1.nonempty [] hh rfl)
    | cons _ _ => rfl
  have dis (v : V) (hv : v ∈ tail) : X v ∧ v ∉ p := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact (tc.1.spans _).mp
      (List.mem_flatten.mpr ⟨r,hr,List.mem_of_head? (head_mem r hr)⟩)
  obtain ⟨nd,ind⟩ := minimum_cover_heads_independent sym tc root
  refine ⟨final::tail,List.nodup_cons.mpr ⟨fun hv => (dis final hv).2 pf,nd⟩,
    List.pairwise_cons.mpr ⟨?_,ind⟩,?_,by simp [tail]⟩
  · intro y hy e
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    apply protected_tail_has_no_forward_join h hq
    intro x y hx hy
    rw [pl] at hx
    rw [head_mem q hq] at hy
    have ex := Option.some.inj hx
    have ey := Option.some.inj hy
    subst x; subst y
    exact e
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (h.1.1.spans _).mp (List.mem_flatten.mpr ⟨p,by simp,pf⟩)
    · exact (dis _ hv).1

theorem protected_cover_of_independence_bound [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    {xs : List V} (nd : xs.Nodup) {root : V} (mem : root ∈ xs) {k : Nat}
    (bound : ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
      (∀ x ∈ w, x ∈ xs) → w.length ≤ k) :
    ∃ p ps, ProtectedCover E (fun x => x ∈ xs) root p ps ∧ (p::ps).length ≤ k := by
  obtain ⟨p,ps,h⟩ := exists_minimum_protected_cover E xs nd mem
  obtain ⟨w,wn,wi,wx,wl⟩ := minimum_protected_cover_independent_ends sym h
  exact ⟨p,ps,h.1,wl ▸ bound w wn wi wx⟩

#print axioms protected_cover_of_independence_bound
end Wow199.Splice

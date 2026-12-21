import LongestSplice
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

/-- Nonempty vertex-disjoint paths covering precisely the target predicate. -/
structure Cover (E : V → V → Prop) (X : V → Prop) (ps : List (List V)) : Prop where
  nonempty : ∀ p ∈ ps, p ≠ []
  paths : ∀ p ∈ ps, VertexPath E p
  disj : ps.Pairwise PieceDisjoint
  spans : ∀ v, v ∈ ps.flatten ↔ X v

def MinimumCover (E : V → V → Prop) (X : V → Prop) (ps : List (List V)) : Prop :=
  Cover E X ps ∧ ∀ qs, Cover E X qs → ps.length ≤ qs.length

theorem cover_perm {X : V → Prop} {p q : List (List V)} (h : Cover E X p)
    (eq : p.Perm q) : Cover E X q := by
  constructor
  · exact fun x hx => h.nonempty x (eq.mem_iff.mpr hx)
  · exact fun x hx => h.paths x (eq.mem_iff.mpr hx)
  · exact eq.pairwise h.disj disj_flip
  · intro v
    exact ((eq.flatten.mem_iff).symm).trans (h.spans v)

theorem a_cover_exists (E : V → V → Prop) (xs : List V) (nd : xs.Nodup) :
    Cover E (fun x => x ∈ xs) (xs.map fun x => [x]) := by
  constructor
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    simp
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp,.one x⟩
  · rw [List.pairwise_map]
    exact nd.imp (fun h a ha b hb e => h
      ((List.mem_singleton.mp ha).symm.trans (e.trans (List.mem_singleton.mp hb))))
  · intro v
    constructor
    · intro hv
      obtain ⟨y,hy,hvy⟩ := List.mem_flatten.mp hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have h := List.mem_singleton.mp hvy
      exact h.symm ▸ hx
    · intro hv
      exact List.mem_flatten.mpr ⟨[v],List.mem_map.mpr ⟨v,hv,rfl⟩,by simp⟩

theorem min_predicate (P : Nat → Prop) (n : Nat)
    (w : ∃ k ≤ n, P k) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  induction n with
  | zero =>
    obtain ⟨k,hk,h⟩ := w
    have e : k=0 := by omega
    subst k
    exact ⟨0,h,fun j _ => Nat.zero_le j⟩
  | succ n ih =>
    by_cases hw : ∃ k ≤ n, P k
    · exact ih hw
    · obtain ⟨k,hk,h⟩ := w
      have e : k=n+1 := by
        by_cases hh : k ≤ n
        · exact False.elim (hw ⟨k,hh,h⟩)
        · omega
      subst k
      refine ⟨n+1,h,fun j hj => ?_⟩
      by_cases hh : j ≤ n
      · exact False.elim (hw ⟨j,hh,hj⟩)
      · omega

theorem exists_minimum_cover (E : V → V → Prop) (xs : List V) (nd : xs.Nodup) :
    ∃ ps, MinimumCover E (fun x => x ∈ xs) ps := by
  let X := fun x => x ∈ xs
  let P := fun n => ∃ ps, Cover E X ps ∧ ps.length = n
  have hv : P xs.length := ⟨_,a_cover_exists E xs nd,by simp⟩
  obtain ⟨k,⟨ps,hp,hk⟩,least⟩ := min_predicate P xs.length ⟨_,Nat.le_refl _,hv⟩
  exact ⟨ps,hp,fun qs hq => hk.symm ▸ least qs.length ⟨qs,hq,rfl⟩⟩

theorem no_forward_join_in_minimum [DecidableEq V]
    {X : V → Prop} {ps : List (List V)} (mini : MinimumCover E X ps)
    {p q : List V} (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q) :
    ¬ Boundary E p q := by
  intro link
  have qp : q ∈ ps.erase p := (List.mem_erase_of_ne hne.symm).mpr hq
  let rest := (ps.erase p).erase q
  have perm : ps.Perm (p::q::rest) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase qp).cons p)
  have cov := cover_perm mini.1 perm
  have hdis := List.pairwise_cons.mp cov.disj
  have hdis' := List.pairwise_cons.mp hdis.2
  have dis : PieceDisjoint p q := hdis.1 q (by simp)
  have pq : VertexPath E (p++q) := join (cov.paths p (by simp)) (cov.paths q (by simp)) dis link
  have joinCov : Cover E X ((p++q)::rest) := by
    constructor
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ List.append_ne_nil_of_left_ne_nil (cov.nonempty p (by simp)) q
      · exact cov.nonempty l (by simp [h])
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ pq
      · exact cov.paths l (by simp [h])
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hdis'.2⟩
      intro r hr x hx y hy
      rcases List.mem_append.mp hx with h|h
      · exact hdis.1 r (by simp [hr]) x h y hy
      · exact hdis'.1 r hr x h y hy
    · intro v
      have e := cov.spans v
      simpa only [List.flatten_cons,List.append_assoc] using e
  have lb := mini.2 ((p++q)::rest) joinCov
  have lens := perm.length_eq
  simp at lens lb
  omega

#print axioms exists_minimum_cover
#print axioms no_forward_join_in_minimum
end Wow199.Splice

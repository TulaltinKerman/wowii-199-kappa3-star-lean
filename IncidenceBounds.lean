import OppositeAttachment

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {xs gate remote vs : List V} {c i j p q y : V}

/-- Independence-number form of the exclusion of a five-leaf star at v. -/
def NeighborhoodBound (E : V → V → Prop) (v : V) : Prop :=
  ∀ w : List V, w.Nodup → w.Pairwise (fun x z => ¬ E x z) →
    (∀ x ∈ w, E v x) → w.length ≤ 4

/-- At a fixed gateway, add the isolated remote neighbor to the test list. -/
theorem three_bound_from_remote
    (bound : NeighborhoodBound E p) (pq : E p q)
    (sep : ¬ (X q ∨ q = c))
    (seen : ∀ x, X x ∨ x = c → E p x)
    (miss : ∀ x, X x ∨ x = c → ¬ E q x) : ThreeBound E X c := by
  intro w nd ind sub
  have n : (q::w).Nodup := List.nodup_cons.mpr ⟨fun h => sep (sub _ h),nd⟩
  have e : (q::w).Pairwise (fun x z => ¬ E x z) :=
    List.pairwise_cons.mpr ⟨fun x h => miss x (sub _ h),ind⟩
  have l := bound (q::w) n e (by
    intro x h
    rcases List.mem_cons.mp h with rfl|m
    · exact pq
    · exact seen _ (sub _ m))
  exact Nat.le_of_succ_le_succ l

/-- The two unused leaves force the bound for every gateway-independent set. -/
theorem two_bound_from_leaves (bound : NeighborhoodBound E c)
    (hi : E c i) (hj : E c j) (ij : i ≠ j) (no : ¬ E i j)
    (oi : i ∉ gate) (oj : j ∉ gate)
    (edges : ∀ x ∈ gate, E c x ∧ ¬ E i x ∧ ¬ E j x) :
    ∀ w : List V, w.Nodup → w.Pairwise (fun a b => ¬ E a b) →
      (∀ x ∈ w, x ∈ gate) → w.length ≤ 2 := by
  intro w nd ind sub
  have ni : i ∉ w := fun h => oi (sub _ h)
  have nj : j ∉ w := fun h => oj (sub _ h)
  have n : (i::j::w).Nodup := by simp [nd,ni,nj,ij]
  have e : (i::j::w).Pairwise (fun a b => ¬ E a b) := by
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,ind⟩⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|m
      · exact no
      · exact (edges _ (sub _ m)).2.1
    · exact fun x h => (edges _ (sub _ h)).2.2
  have l := bound (i::j::w) n e (by
    intro x h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|m
    · exact hi
    · exact hj
    · exact (edges _ (sub _ m)).1)
  exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l)

/-- Convert a local triple-contact rule to the bound used in SideData.hit.
The bound on vs itself is a separate premise. -/
theorem three_bound_of_hit [DecidableEq V] (sym : ∀ {x z : V}, E x z → E z x)
    (bd : ∀ w : List V, w.Nodup → w.Pairwise (fun x z => ¬ E x z) →
      (∀ x ∈ w, x ∈ vs) → w.length ≤ 3)
    (hit : ∀ w : List V, w.Nodup → w.Pairwise (fun x z => ¬ E x z) →
      (∀ x ∈ w, x ∈ vs) → w.length = 3 → ∃ x ∈ w, E y x) :
    ThreeBound E (fun x => x ∈ vs) y := by
  intro w nd ind sub
  by_cases ym : y ∈ w
  · have perm := List.perm_cons_erase ym
    have n := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    have ii := List.pairwise_cons.mp (perm.pairwise ind (by
      intro a b h e
      exact h (sym e)))
    have ss : ∀ x ∈ w.erase y, x ∈ vs := by
      intro x hx
      exact (sub _ (List.mem_of_mem_erase hx)).resolve_right (by
        intro he
        subst x
        exact n.1 hx)
    have k := bd _ n.2 ii.2 ss
    have ne : (w.erase y).length ≠ 3 := by
      intro eq
      obtain ⟨x,hx,e⟩ := hit _ n.2 ii.2 ss eq
      exact ii.1 x hx e
    rw [perm.length_eq,List.length_cons]
    omega
  · exact bd w nd ind (fun x hx => (sub x hx).resolve_right (by
      intro he
      subst x
      exact ym hx))

#print axioms three_bound_from_remote
#print axioms two_bound_from_leaves
#print axioms three_bound_of_hit
end Wow199.Splice

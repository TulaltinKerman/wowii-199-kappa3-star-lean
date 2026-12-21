import SixTreeSound

namespace Wow199.K14

def upperEdges (adj : Nat → Nat → Bool) (s : List Nat) : List (Nat × Nat) :=
  s.flatMap (fun i => (s.filter (fun j => (i < j) && adj i j)).map (fun j => (i,j)))

theorem length_upperEdges (adj : Nat → Nat → Bool) (s : List Nat) :
    (upperEdges adj s).length = countEdges adj s := by
  unfold upperEdges countEdges
  have aux (t : List Nat) (n : Nat) :
      t.foldl (fun a i => a + (s.filter (fun j => (i < j) && adj i j)).length) n =
        n + (t.flatMap (fun i => (s.filter (fun j => (i < j) && adj i j)).map (fun j => (i,j)))).length := by
    induction t generalizing n with
    | nil => simp
    | cons i r ih => simp [ih,Nat.add_assoc]
  simpa using (aux s 0).symm

theorem mem_upperEdges {adj : Nat → Nat → Bool} {s : List Nat} {i j : Nat} :
    (i,j) ∈ upperEdges adj s ↔ i ∈ s ∧ j ∈ s ∧ i < j ∧ adj i j = true := by
  simp only [upperEdges,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.and_eq_true_iff,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,he⟩,rfl,rfl⟩
    exact ⟨ha,hb,he⟩
  · rintro ⟨hi,hj,hlt,h⟩
    exact ⟨i,hi,j,⟨hj,hlt,h⟩,rfl,rfl⟩

theorem mk_oriented_upperEdge {adj : Nat → Nat → Bool} {s : List Nat} {i j : Nat}
    (sym : ∀ u v, adj u v = adj v u)
    (loop : ∀ v, adj v v = false)
    (hi : i ∈ s) (hj : j ∈ s) (h : adj i j = true) :
    (min i j,max i j) ∈ upperEdges adj s := by
  have ne : i ≠ j := by intro eq; subst j; simp [loop] at h
  by_cases ij : i ≤ j
  · rw [Nat.min_eq_left ij,Nat.max_eq_right ij]
    exact mem_upperEdges.mpr ⟨hi,hj,by omega,h⟩
  · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
    exact mem_upperEdges.mpr ⟨hj,hi,by omega,(sym j i).trans h⟩

#print axioms length_upperEdges
#print axioms mk_oriented_upperEdge
end Wow199.K14

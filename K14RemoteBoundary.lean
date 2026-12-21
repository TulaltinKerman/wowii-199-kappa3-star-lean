import K14GatewayIncidence
namespace Wow199.K14

def Boundary {V : Type} (adj : V → V → Bool) (D : V → Prop) (v : V) : Prop :=
  ¬ D v ∧ ∃ w, D w ∧ adj w v = true

/-- Connectivity cannot be broken by deleting any list of at most two vertices.
Repeated entries in the list delete the same vertex. -/
def AvoidTwoConnected {V : Type} (adj : V → V → Bool) : Prop :=
  ∀ (removed : List V), removed.length ≤ 2 → ∀ u v,
    u ∉ removed → v ∉ removed → RestrictedReach adj (fun x => x ∉ removed) u v

theorem restricted_reach_crosses {V : Type} (adj : V → V → Bool) (A D : V → Prop)
    (u v : V) (reach : RestrictedReach adj A u v) (hu : D u) (hv : ¬ D v) :
    ∃ x, A x ∧ Boundary adj D x := by
  induction reach with
  | refl _ => exact (hv hu).elim
  | @step x y hxy hyA exy ih =>
    by_cases hx : D x
    · exact ⟨y, hyA, hv, x, hx, exy⟩
    · exact ih hx

theorem boundary_has_three {V : Type} (adj : V → V → Bool) (hc : AvoidTwoConnected adj)
    (D : V → Prop) (u v : V) (hu : D u) (hv : ¬ D v) (hv' : ¬ Boundary adj D v) :
    ∃ a b c, Boundary adj D a ∧ Boundary adj D b ∧ Boundary adj D c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have find (xs : List V) (hxs : xs.length ≤ 2)
      (allBoundary : ∀ x ∈ xs, Boundary adj D x) :
      ∃ x, x ∉ xs ∧ Boundary adj D x := by
    have hnU : u ∉ xs := fun h => (allBoundary u h).1 hu
    have hnV : v ∉ xs := fun h => hv' (allBoundary v h)
    exact restricted_reach_crosses adj (fun x => x ∉ xs) D u v
      (hc xs hxs u v hnU hnV) hu hv
  obtain ⟨a, _, ha⟩ := find [] (by simp) (by simp)
  obtain ⟨b, hb', hb⟩ := find [a] (by simp)
    (fun x hx => by have : x = a := List.mem_singleton.mp hx; rwa [this])
  obtain ⟨c, hc', hC⟩ := find [a,b] (by simp) (by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)
  refine ⟨a,b,c,ha,hb,hC,?_,?_,?_⟩
  · intro h; subst b; apply hb'; simp
  · intro h; subst c; apply hc'; simp
  · intro h; subst c; apply hc'; simp

/-- In a graph that cannot be disconnected by deleting two vertices, any remote
component anticomplete to the fixed star has at least three distinct gateways. -/
theorem remote_component_has_three_gateways {V : Type} (adj : V → V → Bool)
    (hc : AvoidTwoConnected adj) (R : V → Prop) (u z : V)
    (hu : R u) (hz : ¬ R z) (anticomplete : ∀ w, R w → adj w z = false) :
    ∃ a b c,
      Boundary adj (RestrictedReach adj R u) a ∧
      Boundary adj (RestrictedReach adj R u) b ∧
      Boundary adj (RestrictedReach adj R u) c ∧
      ¬ R a ∧ ¬ R b ∧ ¬ R c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hZ : ¬ RestrictedReach adj R u z := fun h => hz h.right_mem
  have hZ' : ¬ Boundary adj (RestrictedReach adj R u) z := by
    intro bd
    obtain ⟨w, hw, he⟩ := bd.2
    rw [anticomplete w hw.right_mem] at he
    contradiction
  have outside (v : V) (bd : Boundary adj (RestrictedReach adj R u) v) : ¬ R v := by
    intro hv
    obtain ⟨w, reach, edge⟩ := bd.2
    exact bd.1 (.step reach hv edge)
  obtain ⟨a,b,c,ha,hb,hC,hab,hac,hbc⟩ := boundary_has_three adj hc
    (RestrictedReach adj R u) u z (.refl u hu) hZ hZ'
  exact ⟨a,b,c,ha,hb,hC,outside a ha,outside b hb,outside c hC,hab,hac,hbc⟩

#print axioms remote_component_has_three_gateways
end Wow199.K14


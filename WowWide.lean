import WowSamePair
import WideBound
namespace Wow199.MathlibBridge
open SimpleGraph
open Wow199.K14 Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

def OutsidePair (G : SimpleGraph V) (F : List V) (p r v : V) : Prop :=
  v ∉ F ∧ v ∉ RemoteToStar G F ∧ v ≠ p ∧ v ≠ r

/-- Precise graph-level alternative. The residual set has independence
number at most five. Its minimum cover has three, four or five paths,
and the first can bridge distinct leaves in the displayed orientation. -/
def LargeResidue (G : SimpleGraph V) (c i j s t p r : V) : Prop :=
  (∀ W : List V, W.Nodup → Independent G.Adj W →
    (∀ w ∈ W, OutsidePair G [i,j,s,t,c] p r w) → W.length ≤ 5) ∧
  ∃ D ds, MinimumCover G.Adj (OutsidePair G [i,j,s,t,c] p r) (D::ds) ∧
    (∃ x ∈ [i,j,s,t], ∃ y ∈ [i,j,s,t], x ≠ y ∧ AtHead G.Adj x D ∧ AtTail G.Adj y D) ∧
    2 ≤ ds.length ∧ ds.length ≤ 4

/-- This holds for each wide pair, even when a different choice of pair
would give a larger minimum path cover. -/
theorem wide_pair_from_graph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected)
    {p r : V} (hp : GatewayToStar G [i,j,s,t,c] p) (hr : GatewayToStar G [i,j,s,t,c] r)
    (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r)) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨ LargeResidue G c i j s t p r := by
  classical
  let frame : List V := [i,j,s,t,c]
  let R := RemoteToStar G frame
  have eq (x : V) : StarRemote (adjBool G) frame x ↔ x ∈ R := starRemote_iff G frame x
  have hOne (u : V) (hu : StarRemote (adjBool G) frame u) (v : V)
      (hv : StarRemote (adjBool G) frame v) :
      RestrictedReach (adjBool G) (StarRemote (adjBool G) frame) u v := by
    obtain ⟨p⟩ := one.preconnected ⟨u,(eq u).mp hu⟩ ⟨v,(eq v).mp hv⟩
    have e : StarRemote (adjBool G) frame = (fun x => x ∈ R) :=
      funext (fun x => propext (eq x))
    rw [e]
    exact restricted_of_induced_walk G R p
  rcases wide_from_star (Finset.univ : Finset V).toList
    (Finset.univ.nodup_toList) (by simp) (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk))
    ((isStar_bool_iff G c [i,j,s,t] 4).mpr star) hOne ((starGateway_iff G frame p).mpr hp)
    ((starGateway_iff G frame r).mpr hr) ne wide with ok|hard
  · obtain ⟨l,hl,hall⟩ := ok
    have nz : l ≠ [] := by
      intro e
      have h := hall c
      simp [e] at h
    have ch := mathlib_chain G hl.2
    refine Or.inl ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport nz ch]
    exact List.count_eq_one_of_mem hl.1 (hall a)
  · obtain ⟨D,ds,m,h,k⟩ := hard
    right
    have E : G.Adj = EdgeOf (adjBool G) :=
      funext fun a => funext fun b => propext (adjBool_eq_true G a b).symm
    have F : OutsidePair G [i,j,s,t,c] p r = Residue (adjBool G) [i,j,s,t,c] p r := by
      funext v
      simp only [OutsidePair,Residue,starRemote_iff]
    have bound := wide_size (adjBool_symm G) (adjBool_loop G)
      (sixTreeFree_of_largest_le_five G (by omega))
      ((isStar_bool_iff G c [i,j,s,t] 4).mpr star) hOne ((starGateway_iff G frame p).mpr hp)
      ((starGateway_iff G frame r).mpr hr) ne wide m
    rw [List.length_cons] at bound
    unfold LargeResidue
    rw [E,F]
    refine ⟨?_,D,ds,m,h,k,by omega⟩
    intro W nd ind sub
    exact wide_independence (adjBool_symm G) (adjBool_loop G)
      (sixTreeFree_of_largest_le_five G (by omega))
      ((isStar_bool_iff G c [i,j,s,t] 4).mpr star) hOne ((starGateway_iff G frame p).mpr hp)
      ((starGateway_iff G frame r).mpr hr) ne wide nd ind sub

/-- A graph-theoretic sufficient condition, with no preassigned endpoints,
no minimum-cover hypothesis and no assumptions on the lengths of the paths. -/
theorem wide_pair_small_cover [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected)
    {p r : V} (hp : GatewayToStar G [i,j,s,t,c] p) (hr : GatewayToStar G [i,j,s,t,c] r)
    (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r))
    {ps : List (List V)} (cover : Cover G.Adj (OutsidePair G [i,j,s,t,c] p r) ps)
    (small : ps.length ≤ 2) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) := by
  apply (wide_pair_from_graph G hk hTree star one hp hr ne wide).resolve_right
  rintro ⟨_,D,ds,m,_,k,_⟩
  have lb := m.2 ps cover
  rw [List.length_cons] at lb
  omega

/-- The same-pair theorem is included here. In the second alternative
at least one wide pair exists and every such pair is obstructed. -/
theorem hamiltonian_or_large_residue [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∃ p r, GatewayToStar G [i,j,s,t,c] p ∧ GatewayToStar G [i,j,s,t,c] r ∧ p ≠ r ∧
      3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r)) ∧
    (∀ p r, GatewayToStar G [i,j,s,t,c] p → GatewayToStar G [i,j,s,t,c] r → p ≠ r →
      3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r) →
      LargeResidue G c i j s t p r)) := by
  classical
  by_cases h : (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian)
  · exact Or.inl h
  exact Or.inr ⟨(hamiltonian_or_wide_pair G hk hTree star one).resolve_left h,
    fun _ _ hp hr ne wide => (wide_pair_from_graph G hk hTree star one hp hr ne wide).resolve_left h⟩

#print axioms wide_pair_from_graph
#print axioms wide_pair_small_cover
#print axioms hamiltonian_or_large_residue
end Wow199.MathlibBridge

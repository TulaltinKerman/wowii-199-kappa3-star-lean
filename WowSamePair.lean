import WowTree
import SamePairFromMasks

namespace Wow199.MathlibBridge
open SimpleGraph
open Wow199.K14 Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

def RemoteToStar (G : SimpleGraph V) (frame : List V) : Set V :=
  {x | x ∉ frame ∧ ∀ y ∈ frame, ¬ G.Adj x y}

def GatewayToStar (G : SimpleGraph V) (frame : List V) (x : V) : Prop :=
  x ∉ RemoteToStar G frame ∧ ∃ q ∈ RemoteToStar G frame, G.Adj q x

theorem starRemote_iff (G : SimpleGraph V) (frame : List V) (x : V) :
    StarRemote (adjBool G) frame x ↔ x ∈ RemoteToStar G frame := by
  change (x ∉ frame ∧ ∀ y ∈ frame, adjBool G x y = false) ↔
    (x ∉ frame ∧ ∀ y ∈ frame, ¬ G.Adj x y)
  exact and_congr_right (fun _ => ⟨
    fun h y hy e => Bool.eq_false_iff.mp (h y hy) ((adjBool_eq_true G x y).mpr e),
    fun h y hy => Bool.eq_false_iff.mpr (fun e => h y hy ((adjBool_eq_true G x y).mp e))⟩)

theorem starGateway_iff (G : SimpleGraph V) (frame : List V) (x : V) :
    StarGateway (adjBool G) frame x ↔ GatewayToStar G frame x := by
  simp only [StarGateway, Wow199.K14.Boundary, GatewayToStar, starRemote_iff, adjBool_eq_true]

theorem samePair_from_graph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected)
    (common : ∀ p, GatewayToStar G [i,j,s,t,c] p →
      G.Adj p i ∧ G.Adj p j ∧ ¬ G.Adj p s ∧ ¬ G.Adj p t ∧ G.Adj p c) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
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
  have commonB : CommonPair (adjBool G) c i j s t := by
    intro x hx
    obtain ⟨a,b,d,e,f⟩ := common x ((starGateway_iff G frame x).mp hx)
    exact ⟨(adjBool_eq_true G x i).mpr a,(adjBool_eq_true G x j).mpr b,
      Bool.eq_false_iff.mpr (fun q => d ((adjBool_eq_true G x s).mp q)),
      Bool.eq_false_iff.mpr (fun q => e ((adjBool_eq_true G x t).mp q)),
      (adjBool_eq_true G x c).mpr f⟩
  obtain ⟨z⟩ := one.nonempty
  have zR := (eq z.1).mpr z.2
  obtain ⟨l,hl,hall⟩ := traceable_same_pair_from_star (Finset.univ : Finset V).toList
    (Finset.univ.nodup_toList) (by simp) (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk))
    ((isStar_bool_iff G c [i,j,s,t] 4).mpr star) zR commonB
  have ne : l ≠ [] := by
    intro e
    have h := hall c
    simp [e] at h
  have ch := mathlib_chain G hl.2
  refine ⟨l.head ne,l.getLast ne,SimpleGraph.Walk.ofSupport l ne ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport ne ch]
  exact List.count_eq_one_of_mem hl.1 (hall a)

/-- Mathlib-level one-remote reduction. The only alternative to a
Hamiltonian walk is a distinct gateway pair covering three or more leaves. -/
theorem hamiltonian_or_wide_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    (∃ p r, GatewayToStar G [i,j,s,t,c] p ∧ GatewayToStar G [i,j,s,t,c] r ∧ p ≠ r ∧
       3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r)) := by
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
  obtain ⟨z⟩ := one.nonempty
  have zR := (eq z.1).mpr z.2
  rcases traceable_or_wide_gateway_pair (Finset.univ : Finset V).toList
    (Finset.univ.nodup_toList) (by simp) (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk))
    ((isStar_bool_iff G c [i,j,s,t] 4).mpr star) zR hOne with ok|wide
  · obtain ⟨l,hl,hall⟩ := ok
    have ne : l ≠ [] := by
      intro e
      have h := hall c
      simp [e] at h
    have ch := mathlib_chain G hl.2
    refine Or.inl ⟨l.head ne,l.getLast ne,SimpleGraph.Walk.ofSupport l ne ch,fun a => ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport ne ch]
    exact List.count_eq_one_of_mem hl.1 (hall a)
  · obtain ⟨p,r,hp,hr,ne,wide⟩ := wide
    exact Or.inr ⟨p,r,(starGateway_iff G frame p).mp hp,(starGateway_iff G frame r).mp hr,ne,wide⟩

#print axioms samePair_from_graph
#print axioms hamiltonian_or_wide_pair
end Wow199.MathlibBridge

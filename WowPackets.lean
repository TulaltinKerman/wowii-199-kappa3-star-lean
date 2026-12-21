import WowWide
import PacketReduction
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.K14 Wow199.Splice Wow199.ZeroBridge Wow199.Packets
variable {V : Type}

theorem wide_pair_or_finite_gap [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected)
    {p r : V} (hp : GatewayToStar G [i,j,s,t,c] p) (hr : GatewayToStar G [i,j,s,t,c] r)
    (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r)) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨ FiniteGap := by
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
  rcases finite_reduction (Finset.univ : Finset V).toList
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
  · exact Or.inr hard

/-- The second alternative has no quantifier over host graphs. -/
theorem hamiltonian_or_finite_gap [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨ FiniteGap := by
  rcases hamiltonian_or_wide_pair G hk hTree star one with path|⟨p,r,hp,hr,ne,wide⟩
  · exact Or.inl path
  exact wide_pair_or_finite_gap G hk hTree star one hp hr ne wide

#print axioms wide_pair_or_finite_gap
#print axioms hamiltonian_or_finite_gap
end Wow199.MathlibBridge

import FramePull
import Resolve3
import Resolve4
import Resolve5
import WowPackets

namespace Wow199.Packets
open Wow199.Resolution

theorem noFiniteGap : ¬ FiniteGap := by
  intro h
  rcases partition h with ⟨v,f⟩|⟨v,f⟩|⟨v,f⟩
  · exact noFrame3 v f
  · exact noFrame4 v f
  · exact noFrame5 v f

theorem candidateHasOrder {m n : Nat} {e : Bool} {w : List (Nat × Nat)}
    (h : Candidate m n e w) : HasOrder (pool (seed m n e) w) := by
  by_contra bad
  exact noFiniteGap ⟨m,n,e,w,h,bad⟩

#print axioms noFiniteGap
#print axioms candidateHasOrder
end Wow199.Packets

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge
variable {V : Type}

/-- The entire single remote component case. No mask, path cover or
finite decision hypothesis occurs in this statement. -/
theorem singleRemote_from_graph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (one : (G.induce (RemoteToStar G [i,j,s,t,c])).Connected) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian :=
  (hamiltonian_or_finite_gap G hk hTree star one).resolve_right Wow199.Packets.noFiniteGap

#print axioms singleRemote_from_graph
end Wow199.MathlibBridge

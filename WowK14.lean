import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import LongestTraceability

namespace Wow199.MathlibBridge
open SimpleGraph
open Wow199.K14 Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

noncomputable def adjBool (G : SimpleGraph V) (v w : V) : Bool := by
  classical
  exact decide (G.Adj v w)

theorem adjBool_eq_true (G : SimpleGraph V) (v w : V) :
    adjBool G v w = true ↔ G.Adj v w := by
  classical
  simp [adjBool]

theorem adjBool_symm (G : SimpleGraph V) (v w : V) : adjBool G v w = adjBool G w v :=
  Bool.eq_iff_iff.mpr ((adjBool_eq_true G v w).trans
    ((show G.Adj v w ↔ G.Adj w v from ⟨fun h => h.symm,fun h => h.symm⟩).trans
      (adjBool_eq_true G w v).symm))

theorem adjBool_loop (G : SimpleGraph V) (v : V) : adjBool G v v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact G.irrefl ((adjBool_eq_true G v v).mp h)

theorem mathlib_chain (G : SimpleGraph V) {p : List V} (c : Chain (Bedge (adjBool G)) p) :
    p.IsChain G.Adj := by
  induction c with
  | nil => exact .nil
  | one x => exact .singleton x
  | @cons x y xs e _ ih =>
    exact .cons_cons ((adjBool_eq_true G x y).mp e) ih

theorem restricted_of_induced_walk (G : SimpleGraph V) (R : Set V) {u v : R}
    (w : (G.induce R).Walk u v) : RestrictedReach (adjBool G) (fun x => x ∈ R) u.1 v.1 := by
  induction w with
  | @nil a => exact .refl _ a.2
  | @cons x y z e w ih =>
    have t : RestrictedReach (adjBool G) (fun x => x ∈ R) x.1 y.1 :=
      .step (.refl _ x.2) y.2 ((adjBool_eq_true G x.1 y.1).mpr e)
    exact restricted_trans t ih

theorem avoidTwo_of_induced_connected (G : SimpleGraph V)
    (hc : ∀ removed : List V, removed.length ≤ 2 →
      (G.induce {x : V | x ∉ removed}).Connected) : AvoidTwoConnected (adjBool G) := by
  intro removed hlen u v hu hv
  let R : Set V := {x | x ∉ removed}
  have hr : (G.induce R).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := (hc removed hlen).preconnected _ _
  obtain ⟨p⟩ := hr
  exact restricted_of_induced_walk G R p

theorem zero_remote_hamiltonian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (free : SixTreeFree (adjBool G))
    (hc : ∀ removed : List V, removed.length ≤ 2 →
      (G.induce {x : V | x ∉ removed}).Connected)
    (dom : ∀ c l, IsStar (Bedge (adjBool G)) c l 4 →
      Dominates (Bedge (adjBool G)) c l)
    (existsStar : ∃ c l, IsStar (Bedge (adjBool G)) c l 4) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  obtain ⟨l, hl, hall⟩ := dominating_star_traceable free (adjBool_symm G) (adjBool_loop G)
    (avoidTwo_of_induced_connected G hc) dom existsStar (Finset.univ : Finset V).toList (by simp)
  obtain ⟨c,l',hc'⟩ := existsStar
  have ne : l ≠ [] := fun h => by have hh := hall c; simp [h] at hh
  have ch := mathlib_chain G hl.2
  refine ⟨l.head ne,l.getLast ne,SimpleGraph.Walk.ofSupport l ne ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport ne ch]
  exact List.count_eq_one_of_mem hl.1 (hall a)

#print axioms zero_remote_hamiltonian
end Wow199.MathlibBridge

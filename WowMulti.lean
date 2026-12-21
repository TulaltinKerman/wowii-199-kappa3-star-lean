import MultiWide
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.K14 Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

theorem wideGroup_from_graph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    {q p r : V} (hq : q ∈ RemoteToStar G [i,j,s,t,c])
    (hp : p ∉ RemoteToStar G [i,j,s,t,c]) (hr : r ∉ RemoteToStar G [i,j,s,t,c])
    (qp : G.Adj q p) (qr : G.Adj q r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask (adjBool G) c i j s t p ||| gatewayMask (adjBool G) c i j s t r)) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let F := [i,j,s,t,c]
  have pg : GatewayToStar G F p := ⟨hp,q,hq,qp⟩
  have rg : GatewayToStar G F r := ⟨hr,q,hq,qr⟩
  obtain ⟨l,hl,hall⟩ := Wow199.Multi.fromGroup (Finset.univ : Finset V).toList
    (Finset.univ.nodup_toList) (by simp) (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk))
    ((isStar_bool_iff G c [i,j,s,t] 4).mpr star)
    ((starRemote_iff G F q).mpr hq) ((adjBool_eq_true G q p).mpr qp)
    ((adjBool_eq_true G q r).mpr qr) ((starGateway_iff G F p).mpr pg)
    ((starGateway_iff G F r).mpr rg) ne wide
  have nz : l ≠ [] := by
    intro e
    have h := hall c
    simp [e] at h
  have ch := mathlib_chain G hl.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1 (hall a)

/-- The remaining graphs have uniform positive-pair contacts at each
individual remote vertex, independently of how many components exist. -/
theorem hamiltonian_or_local_pairs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t : V}
    (star : IsStar G.Adj c [i,j,s,t] 4) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    (∀ q ∈ RemoteToStar G [i,j,s,t,c], ∃ a ∈ pairMasks,
      ∀ p, p ∉ RemoteToStar G [i,j,s,t,c] → G.Adj q p →
        gatewayMask (adjBool G) c i j s t p = a) := by
  classical
  by_cases path : ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian
  · exact Or.inl path
  right
  intro q hq
  let F := [i,j,s,t,c]
  let R := RemoteToStar G F
  have free := sixTreeFree_of_largest_le_five G (by omega)
  have conn := avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)
  have sB := (isStar_bool_iff G c [i,j,s,t] 4).mpr star
  have qB := (starRemote_iff G F q).mpr hq
  obtain ⟨p,r,d,gp,gr,_,qp,qr,_,ne,_,_⟩ :=
    Wow199.Multi.ports (adjBool_symm G) (adjBool_loop G) free conn sB qB
  let mask := gatewayMask (adjBool G) c i j s t
  have sig (v : V) (gv : StarGateway (adjBool G) F v) (qv : adjBool G q v = true) :
      mask v ∈ masks :=
    (gateway_signature_from_star (adjBool_symm G) (adjBool_loop G) free sB gv qB qv).1
  have eq (v : V) (gv : StarGateway (adjBool G) F v) (qv : adjBool G q v = true) (pv : p ≠ v) :
      mask p = mask v ∧ mask p ∈ pairMasks := by
    refine narrow_legal_union (sig p gp qp) (sig v gv qv) ?_
    by_contra h
    exact path (wideGroup_from_graph G hk hTree star hq
      (fun h => gp.1 ((starRemote_iff G F p).mpr h)) (fun h => gv.1 ((starRemote_iff G F v).mpr h))
      ((adjBool_eq_true G q p).mp qp) ((adjBool_eq_true G q v).mp qv) pv (Nat.le_of_not_lt h))
  refine ⟨mask p,(eq r gr qr ne).2,?_⟩
  intro v nv qv
  by_cases e : p=v
  · subst v; rfl
  have b := (adjBool_eq_true G q v).mpr qv
  exact (eq v ⟨fun h => nv ((starRemote_iff G F v).mp h),q,qB,b⟩ b e).1.symm

#print axioms wideGroup_from_graph
#print axioms hamiltonian_or_local_pairs
end Wow199.MathlibBridge

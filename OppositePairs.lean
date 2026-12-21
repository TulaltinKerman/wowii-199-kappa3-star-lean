import ComplementRule
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

private theorem permute_star {c : V} {l r : List V}
    (star : IsStar (EdgeOf B) c l 4) (p : l.Perm r) : IsStar (EdgeOf B) c r 4 :=
  ⟨p.length_eq.symm.trans star.1,p.nodup_iff.mp star.2.1,
    fun x hx y hy => star.2.2.1 x (p.mem_iff.mpr hx) y (p.mem_iff.mpr hy),
    fun x hx => star.2.2.2 x (p.mem_iff.mpr hx)⟩

private theorem gatewayBits {c i j s t x : V} {m : Nat}
    (h : gatewayMask B c i j s t x = m) :
    B c x = m.testBit 0 ∧ B i x = m.testBit 1 ∧ B j x = m.testBit 2 ∧
      B s x = m.testBit 3 ∧ B t x = m.testBit 4 := by
  have h0 (k : Nat) (hk : k < 5) := encodeMask_bit (fun n => B (lab c [c,i,j,s,t] n) x) k hk
  change encodeMask _ = m at h
  rw [h] at h0
  exact ⟨(h0 0 (by decide)).symm,(h0 1 (by decide)).symm,(h0 2 (by decide)).symm,
    (h0 3 (by decide)).symm,(h0 4 (by decide)).symm⟩


def Left (B : V → V → Bool) (c i j s t x : V) :=
  B i x = true ∧ B j x = true ∧ B s x = false ∧ B t x = false ∧ B c x = true

structure Opposite (B : V → V → Bool) (c i j s t : V) : Prop where
  star : IsStar (EdgeOf B) c [i,j,s,t] 4
  localPairs : LocalPairs B c i j s t
  colors : ∀ p, StarGateway B [i,j,s,t,c] p → Left B c i j s t p ∨ Left B c s t i j p
  first : ∃ p, StarGateway B [i,j,s,t,c] p ∧ Left B c i j s t p
  second : ∃ p, StarGateway B [i,j,s,t,c] p ∧ Left B c s t i j p

theorem pairReduction [DecidableEq V] (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t q : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rq : StarRemote B [i,j,s,t,c] q)
    (narrow : ∀ a b d e, IsStar (EdgeOf B) c [a,b,d,e] 4 → LocalPairs B c a b d e) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l) ∨ ∃ a b d e, Opposite B c a b d e := by
  classical
  by_cases done : ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l
  · exact .inl done
  right
  obtain ⟨p,_,_,hp,_,_,qp,_⟩ := ports sym loop free conn star rq
  let F := [i,j,s,t,c]
  let m := gatewayMask B c i j s t p
  have d := narrow _ _ _ _ star
  have hm : m ∈ pairMasks := d.mem hp
  have colors (x : V) (hx : StarGateway B F x) :
      gatewayMask B c i j s t x = m ∨ gatewayMask B c i j s t x = 32-m := by
    by_cases eq : m = gatewayMask B c i j s t x
    · exact .inl eq.symm
    obtain ⟨v,hv,vx⟩ := hx.2
    exact .inr (d.cross sym loop free star hp hx rq hv qp vx eq).1
  have solve {a b d e : V} (perm : ([i,j,s,t] : List V).Perm [a,b,d,e])
      (rule : ∀ x, StarGateway B F x → Left B c a b d e x ∨ Left B c d e a b x) :
      ∃ a b d e, Opposite B c a b d e := by
    have pp : F.Perm [a,b,d,e,c] := perm.append_right [c]
    have P := permute_star star perm
    have rr := (remote_perm (B:=B) pp q).mp rq
    have both (x : V) (hx : StarGateway B [a,b,d,e,c] x) :=
      rule x ((gateway_perm pp _).mpr hx)
    have run {u v w z : V} (st : IsStar (EdgeOf B) c [u,v,w,z] 4)
        (r : StarRemote B [u,v,w,z,c] q)
        (allL : ∀ x, StarGateway B [u,v,w,z,c] x → Left B c u v w z x) : False := by
      apply done
      apply traceable_same_pair_from_star univ nd all sym loop free conn st r
      intro x hx
      obtain ⟨h,k,l,m,n⟩ := allL x hx
      exact ⟨(sym _ _).trans h,(sym _ _).trans k,(sym _ _).trans l,(sym _ _).trans m,
        (sym _ _).trans n⟩
    refine ⟨a,b,d,e,P,narrow _ _ _ _ P,both,?_,?_⟩
    · by_contra no
      have rev : ([a,b,d,e] : List V).Perm [d,e,a,b] :=
        List.perm_append_comm (l₁:=[a,b]) (l₂:=[d,e])
      have re := rev.append_right [c]
      apply run (permute_star P rev) ((remote_perm re q).mp rr)
      intro x hx
      have h := (gateway_perm re _).mpr hx
      exact (both _ h).resolve_left (fun y => no ⟨x,h,y⟩)
    · by_contra no
      apply run P rr
      intro x hx
      exact (both _ hx).resolve_right (fun y => no ⟨x,hx,y⟩)
  generalize m = v at hm colors
  simp only [pairMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · apply solve (List.Perm.refl _)
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨b,d,e,f,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨e,f,b,d,z⟩
  · apply solve ((List.Perm.swap s j [t]).cons i)
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨b,e,d,f,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨d,f,b,e,z⟩
  · apply solve ((List.perm_middle (a := i) (l₁ := [j,s]) (l₂ := [t])).symm)
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨d,e,b,f,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨b,f,d,e,z⟩
  · apply solve ((List.perm_middle (a := t) (l₁ := [j,s]) (l₂ := [])).cons i)
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨b,f,d,e,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨d,e,b,f,z⟩
  · apply solve (show ([i,j,s,t] : List V).Perm [j,t,i,s] from
      (List.Perm.swap j i [s,t]).trans ((List.perm_middle (a := t) (l₁ := [i,s]) (l₂ := [])).cons j))
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨d,f,b,e,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨b,e,d,f,z⟩
  · apply solve (show ([i,j,s,t] : List V).Perm [s,t,i,j] from
      List.perm_append_comm (l₁ := [i,j]) (l₂ := [s,t]))
    intro x hx
    rcases colors x hx with a|a
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inl ⟨e,f,b,d,z⟩
    · obtain ⟨z,b,d,e,f⟩ := gatewayBits a
      exact .inr ⟨b,d,e,f,z⟩

#print axioms pairReduction
end Wow199.Multi

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.Splice Wow199.ZeroBridge Wow199.Multi
variable {V : Type}

theorem path_or_complementary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c i j s t q : V}
    (star : IsStar G.Adj c [i,j,s,t] 4)
    (remote : q ∈ RemoteToStar G [i,j,s,t,c]) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    (∃ a b d e, Opposite (adjBool G) c a b d e) := by
  classical
  by_cases ok : ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian
  · exact Or.inl ok
  have localP (a b d e : V) (st : IsStar (EdgeOf (adjBool G)) c [a,b,d,e] 4) :
      LocalPairs (adjBool G) c a b d e := by
    intro x hx
    let F := [a,b,d,e,c]
    obtain ⟨m,hm,h⟩ := (hamiltonian_or_local_pairs G hk hTree
      ((isStar_bool_iff G c _ _).mp st)).resolve_left ok x ((starRemote_iff G F x).mp hx)
    exact ⟨m,hm,fun p hp xp => h _ (fun a => hp.1 ((starRemote_iff G F p).mpr a))
      ((adjBool_eq_true G x p).mp xp)⟩
  rcases pairReduction (Finset.univ : Finset V).toList
    (Finset.univ.nodup_toList) (by simp) (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk))
    ((isStar_bool_iff G c [i,j,s,t] 4).mpr star)
    ((starRemote_iff G _ q).mpr remote) localP with ⟨l,hl,hall⟩|hard
  · have nz : l ≠ [] := by intro e; have h := hall c; simp [e] at h
    have ch := mathlib_chain G hl.2
    refine .inl ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport nz ch]
    exact List.count_eq_one_of_mem hl.1 (hall a)
  · exact .inr hard

theorem star_or_complementary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (star : ∃ c l, IsStar G.Adj c l 4) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    (∃ c a b d e, Opposite (adjBool G) c a b d e) := by
  classical
  by_cases dom : ∀ c l, IsStar G.Adj c l 4 → Dominates G.Adj c l
  · exact .inl (conjecture199_kappaThree_dominatingStars G hk hTree dom star)
  apply Classical.byContradiction
  intro fail
  apply dom
  intro c l st x
  apply Classical.byContradiction
  intro misses
  have small : ∃ i j s t, l=[i,j,s,t] := by
    have len := st.1
    match l with
    | [i,j,s,t] => exact ⟨i,j,s,t,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  obtain ⟨i,j,s,t,rfl⟩ := small
  have rx : x ∈ RemoteToStar G [i,j,s,t,c] := by
    constructor
    · intro h
      change x ∈ [i,j,s,t]++[c] at h
      rcases List.mem_append.mp h with a|a
      · exact misses (.inr (.inl a))
      · exact misses (.inl (List.mem_singleton.mp a))
    · intro v hv e
      change v ∈ [i,j,s,t]++[c] at hv
      rcases List.mem_append.mp hv with a|a
      · exact misses (.inr (.inr (.inr ⟨v,a,e.symm⟩)))
      · rw [List.mem_singleton.mp a] at e
        exact misses (.inr (.inr (.inl e.symm)))
  exact fail ((path_or_complementary G hk hTree st rx).imp_right (fun y => ⟨c,y⟩))

#print axioms star_or_complementary
#print axioms path_or_complementary
end Wow199.MathlibBridge

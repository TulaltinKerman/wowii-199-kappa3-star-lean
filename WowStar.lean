import ZoneGroups
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000
open Wow199.OneRemote
variable {R G H : V → Prop}

namespace Zone
variable (d : Zone B c i j s t R G H)
include d

theorem separated (x : V) (h : Side B c i j s t R G H x) :
    ¬ Side B c s t i j R H G x ∧ ¬ Hub B R G H x := by
  obtain ⟨p,gp⟩ := d.first
  obtain ⟨r,hr⟩ := d.second
  have a := d.far (p:=x)
  have b := d.rev.far (p:=x)
  have anti := d.anti (p:=x)
  have sep := d.separate (x:=x)
  have ex : Dark B c i j s t R G H x → ¬ Hub B R G H x := by
    intro hx hub
    obtain ⟨_,no,xi,xj,xs,xt⟩ := hx
    have out : x ∉ [i,j,s,t,c] := by
      intro mem
      change x ∈ [i,j,s,t]++[c] at mem
      rcases List.mem_append.mp mem with mem|mem
      · exact Bool.eq_false_iff.mp no (d.star.2.2.2 _ mem)
      · have sc : B s c = true := (d.sym s c).trans (d.star.2.2.2 _ (by simp))
        rw [List.mem_singleton.mp mem,sc] at xs; contradiction
    have k := d.single hub.1 out gp
    rw [xi,xj,xs,xt,no,hub.2.1 p gp] at k
    exact (by decide : 67 ∉ legalSingle) k
  constructor
  · intro other
    rcases h with (h|h)|h|h <;> rcases other with (y|y)|y|y
    · exact Bool.eq_false_iff.mp (h.2.2.1 r hr) (y.2.1 r hr)
    · exact Bool.eq_false_iff.mp y.2.1 h.2.2.2.1
    · exact h.1.2.2 y
    · exact h.1.1 y.1
    · exact Bool.eq_false_iff.mp h.2.1 y.2.2.2.1
    · exact Bool.eq_false_iff.mp h.2.2.2.2.1 y.2.2.1
    · exact h.1.2.2 y
    · exact h.1.1 y.1
    · exact y.1.2.2 h
    · exact y.1.2.2 h
    · exact anti h y
    · exact a h y.1
    · exact y.1.1 h.1
    · exact y.1.1 h.1
    · exact b y h.1
    · exact sep h y
  intro z
  rcases h with (h|h)|h|h
  · exact Bool.eq_false_iff.mp (h.2.2.1 r hr) (z.2.2 r hr)
  · exact ex h z
  · exact z.1.2.1 h
  · exact z.1.1 h.1

theorem hubBound : Alpha (EdgeOf B) (Hub B R G H) 3 := by
  obtain ⟨p,gp⟩ := d.first
  obtain ⟨q,hq,qp⟩ := d.gateWitness gp
  intro w nd ind sub
  have nq : q ∉ w := fun a => (sub _ a).1.1 hq
  have no : (q::w).Pairwise (fun a b => ¬ EdgeOf B a b) :=
    .cons (fun u hu => Bool.eq_false_iff.mp (d.nonGate (sub u hu).1 hq)) ind
  have cap := neighborhood_of_no_six d.free d.sym d.loop p (q::w)
    (List.nodup_cons.mpr ⟨nq,nd⟩) no (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact (d.sym _ _).trans qp
      · exact (d.sym _ _).trans ((sub _ hu).2.1 p gp))
  exact Nat.le_of_succ_le_succ cap

theorem wing [DecidableEq V] (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U) :
    Split (EdgeOf B) (Side B c i j s t R G H) (fun x => Bright B c s t R G H x ∨ G x) := by
  have ij : i ≠ j := fun e => (List.nodup_cons.mp d.star.2.1).1 (by simp [e])
  have bound := d.two (Bright B c s t R G H)
    (fun h => h.2.2.2.2.2.2.1 rfl)
    (fun h => h.2.2.2.2.2.2.2 rfl)
    (fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
  obtain ⟨_,m⟩ := outerBest U nd all d.leaves.1 d.leaves.2 ij
    (fun x h k => Bool.eq_false_iff.mp k.2.1 h.2.2.2.1) d.darkClique
    (fun _ h => h.2.2.1) (fun _ h => (d.sym _ _).trans h.2.2.2.1)
  obtain ⟨g,co,tg⟩ := d.groupPath U nd all
  refine splitSide (fun {x y} h => (d.sym y x).trans h) i (.inl d.leaves.1)
    bound m co tg ?_ (fun x h p hp => h.2.1 p hp)
  intro x hx
  have px : Plain R G H x := hx.elim And.left And.left
  exact fun h => h.elim px.2.1 (fun a => px.1 a.1)

theorem hubEdges (x : V) (hx : Bright B c s t R G H x ∨ G x) (y : V)
    (hy : Hub B R G H y) : EdgeOf B x y :=
  hx.elim (fun h => d.completeBright h hy) (fun h => (d.sym x y).trans (hy.2.1 x h))

theorem path [DecidableEq V] (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  have flip {v : V} (hv : Hub B R G H v) : Hub B R H G v :=
    ⟨⟨hv.1.1,hv.1.2.2,hv.1.2.1⟩,hv.2.2,hv.2.1⟩
  exact spliceSides U nd all (fun {x y} e => (d.sym y x).trans e) (d.wing U nd all)
    (d.rev.wing U nd all) d.separated (fun x hx z => (d.rev.separated x hx).2 (flip z))
    d.total c d.center d.hubBound d.hubEdges (fun x hx y hy => d.rev.hubEdges x hx y (flip hy))

end Zone
#print axioms Zone.path
end Wow199.Multi

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.Splice Wow199.ZeroBridge Wow199.Multi
variable {V : Type}

/-- WOWII 199 at connectivity three, whenever at least one induced
four-leaf star exists. There is no restriction on its remote set. -/
theorem conjecture199_kappaThree_star [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (star : ∃ c l, IsStar G.Adj c l 4) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  rcases star_or_complementary G hk hTree star with ok|⟨c,i,j,s,t,opp⟩
  · exact ok
  obtain ⟨R,X,Y,d⟩ := zones (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)) opp
  obtain ⟨l,hl,hall⟩ := d.path (Finset.univ : Finset V).toList
    Finset.univ.nodup_toList (by simp)
  have nz : l ≠ [] := by intro e; have h := hall c; simp [e] at h
  have ch := mathlib_chain G hl.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1 (hall a)

#print axioms conjecture199_kappaThree_star
end Wow199.MathlibBridge

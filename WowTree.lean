import WowK14
import SixTreeEdges
import Wow.Upstream

namespace Wow199.MathlibBridge
open SimpleGraph
open Wow199.K14 Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

private theorem induced_reach_of_labels (G : SimpleGraph V) (f : Nat → V) (s : List Nat)
    {i j : Nat} (reach : RestrictedReach (fun a b => adjBool G (f a) (f b)) (fun k => k ∈ s) i j) :
    (G.induce {x | x ∈ s.map f}).Reachable
      ⟨f i,List.mem_map_of_mem (Wow199.Splice.restricted_left_mem reach)⟩
      ⟨f j,List.mem_map_of_mem reach.right_mem⟩ := by
  induction reach with
  | refl hi => exact ⟨.nil⟩
  | @step a b h hb edge ih =>
    obtain ⟨w⟩ := ih
    have e : (G.induce {x | x ∈ s.map f}).Adj
        ⟨f a, List.mem_map_of_mem h.right_mem⟩
        ⟨f b, List.mem_map_of_mem hb⟩ :=
      (adjBool_eq_true G (f a) (f b)).mp edge
    exact ⟨w.append (.cons e .nil)⟩

theorem induced_tree_of_numeric_certificate [DecidableEq V] (G : SimpleGraph V)
    (f : Nat → V) (s : List Nat) (h6 : s.length = 6) (hns : (s.map f).Nodup)
    (htree : treeOn (fun i j => adjBool G (f i) (f j)) s = true) :
    (G.induce {x | x ∈ s.map f}).IsTree := by
  classical
  let B := fun i j => adjBool G (f i) (f j)
  have sym (i j : Nat) : B i j = B j i := adjBool_symm G (f i) (f j)
  have loop (i : Nat) : B i i = false := adjBool_loop G (f i)
  have cert := treeOn_sound_of_six sym h6 htree
  let U : Set V := {x | x ∈ s.map f}
  letI : Fintype U := Fintype.ofFinset (s.map f).toFinset (by simp [U])
  let H := G.induce U
  have cardU : Fintype.card U = 6 := by
    rw [Fintype.card_ofFinset, List.toFinset_card_of_nodup hns, List.length_map, h6]
  have cardNU : Nat.card U = 6 := by simpa [Nat.card_eq_fintype_card] using cardU
  have has : (s.map f).length ≠ 0 := by simp [h6]
  have hNonempty : Nonempty U := by
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by simp [h6] : 0 < (s.map f).length)
    exact ⟨⟨x,hx⟩⟩
  have hconn : H.Connected := by
    refine { preconnected := ?_, nonempty := hNonempty }
    change ∀ x y : U, H.Reachable x y
    intro x y
    obtain ⟨i,hi,he⟩ := List.mem_map.mp x.property
    obtain ⟨j,hj,hj'⟩ := List.mem_map.mp y.property
    have hx : ⟨f i,List.mem_map_of_mem hi⟩ = x := Subtype.ext he
    have hy : ⟨f j,List.mem_map_of_mem hj⟩ = y := Subtype.ext hj'
    rw [←hx,←hy]
    exact induced_reach_of_labels G f s (cert.2 i hi j hj)

  let F := (upperEdges B s).toFinset
  have fin_mem (p : Nat × Nat) (hp : p ∈ F) :
      p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ B p.1 p.2 = true := by
    exact mem_upperEdges.mp (List.mem_toFinset.mp hp)
  let φ : {p // p ∈ F} → Sym2 U := fun p =>
    s(⟨f p.val.1,List.mem_map_of_mem (fin_mem p.val p.property).1⟩,
      ⟨f p.val.2,List.mem_map_of_mem (fin_mem p.val p.property).2.1⟩)
  have incl : H.edgeFinset ⊆ F.attach.image φ := by
    intro edge he
    revert he
    induction edge using Sym2.inductionOn with
    | hf x y =>
      intro h
      have hxy : G.Adj x.1 y.1 := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h)
      obtain ⟨i,hi,he⟩ := List.mem_map.mp x.property
      obtain ⟨j,hj,hj'⟩ := List.mem_map.mp y.property
      have hb : B i j = true := (adjBool_eq_true G _ _).mpr (by rwa [he,hj'])
      have hm : (min i j,max i j) ∈ F := List.mem_toFinset.mpr
        (mk_oriented_upperEdge sym loop hi hj hb)
      apply Finset.mem_image.mpr
      refine ⟨⟨(min i j,max i j),hm⟩,Finset.mem_attach _ _,?_⟩
      dsimp [φ]
      by_cases hle : i ≤ j
      · have hx' : (⟨f (min i j), List.mem_map_of_mem (fin_mem _ hm).1⟩ : U) = x :=
          Subtype.ext (by simpa [Nat.min_eq_left hle] using he)
        have hy' : (⟨f (max i j), List.mem_map_of_mem (fin_mem _ hm).2.1⟩ : U) = y :=
          Subtype.ext (by simpa [Nat.max_eq_right hle] using hj')
        rw [hx',hy']
      · have hge : j ≤ i := by omega
        have hy' : (⟨f (min i j), List.mem_map_of_mem (fin_mem _ hm).1⟩ : U) = y :=
          Subtype.ext (by simpa [Nat.min_eq_right hge] using hj')
        have hx' : (⟨f (max i j), List.mem_map_of_mem (fin_mem _ hm).2.1⟩ : U) = x :=
          Subtype.ext (by simpa [Nat.max_eq_left hge] using he)
        rw [hy',hx']
        exact Sym2.eq_swap
  have hF : F.card ≤ 5 := by
    calc
      F.card ≤ (upperEdges B s).length := List.toFinset_card_le _
      _ = countEdges B s := length_upperEdges B s
      _ = 5 := cert.1
  have hLe : H.edgeFinset.card ≤ 5 := by
    calc
      H.edgeFinset.card ≤ (F.attach.image φ).card := Finset.card_le_card incl
      _ ≤ F.attach.card := Finset.card_image_le
      _ = F.card := Finset.card_attach
      _ ≤ 5 := hF
  have hSize : Nat.card ↑H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact H.card_edgeSet
  have hlower := hconn.card_vert_le_card_edgeSet_add_one
  change H.IsTree
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn,?_⟩
  omega

theorem sixTreeFree_of_largest_le_five [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : G.largestInducedTreeSize ≤ 5) : SixTreeFree (adjBool G) := by
  classical
  intro f s hs hn
  apply Bool.eq_false_iff.mpr
  intro ht
  have hT := induced_tree_of_numeric_certificate G f s hs hn ht
  let U := (s.map f).toFinset
  have hsU : (U : Set V) = {x | x ∈ s.map f} := by ext x; simp [U]
  have hInd : (G.induce (U : Set V)).IsTree := hsU.symm ▸ hT
  have hc : U.card = 6 := by simp [U,List.toFinset_card_of_nodup hn,hs]
  have he := SimpleGraph.card_le_largestInducedTreeSize hInd
  omega

theorem small_delete_of_vertexConnectivity_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk : G.vertexConnectivity = 3) :
    ∀ removed : List V, removed.length ≤ 2 →
      (G.induce {x : V | x ∉ removed}).Connected := by
  classical
  intro removed hr
  have hk' := hk
  unfold SimpleGraph.vertexConnectivity at hk'
  split at hk'
  · omega
  · let D := removed.toFinset
    have hs : ((D : Set V)ᶜ) = {x : V | x ∉ removed} := by ext x; simp [D]
    rw [←hs]
    by_contra hN
    have hB : D.card ∈ {k | ∃ S : Finset V, S.card = k ∧
      (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} :=
      ⟨D,rfl,Or.inl hN⟩
    have hInf := csInf_le' hB
    rw [hk'] at hInf
    have hd : D.card ≤ removed.length := List.toFinset_card_le _
    omega

theorem wow199_kappaThree_dominatingStars [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3) (hTree : G.largestInducedTreeSize ≤ 5)
    (dom : ∀ c l, IsStar (Bedge (adjBool G)) c l 4 →
      Dominates (Bedge (adjBool G)) c l)
    (existsStar : ∃ c l, IsStar (Bedge (adjBool G)) c l 4) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian :=
  zero_remote_hamiltonian G (sixTreeFree_of_largest_le_five G hTree)
    (small_delete_of_vertexConnectivity_three G hk) dom existsStar

theorem isStar_bool_iff (G : SimpleGraph V) (c : V) (l : List V) (k : Nat) :
    IsStar (Bedge (adjBool G)) c l k ↔ IsStar G.Adj c l k := by
  simp only [IsStar, Independent, Bedge, adjBool_eq_true]

theorem dominates_bool_iff (G : SimpleGraph V) (c : V) (l : List V) :
    Dominates (Bedge (adjBool G)) c l ↔ Dominates G.Adj c l := by
  simp only [Dominates, Bedge, adjBool_eq_true]

theorem conjecture199_kappaThree_dominatingStars [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (dom : ∀ c l, IsStar G.Adj c l 4 → Dominates G.Adj c l)
    (existsStar : ∃ c l, IsStar G.Adj c l 4) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  apply wow199_kappaThree_dominatingStars G hk (by omega)
  · intro c l hs
    exact (dominates_bool_iff G c l).mpr (dom c l ((isStar_bool_iff G c l 4).mp hs))
  · obtain ⟨c,l,h⟩ := existsStar
    exact ⟨c,l,(isStar_bool_iff G c l 4).mpr h⟩

#print axioms conjecture199_kappaThree_dominatingStars
#print axioms sixTreeFree_of_largest_le_five
#print axioms wow199_kappaThree_dominatingStars
end Wow199.MathlibBridge

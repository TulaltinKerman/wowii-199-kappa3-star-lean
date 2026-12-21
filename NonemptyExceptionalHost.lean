import NoExceptionalHost

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {c i j s t z : V}

private theorem frame_piece_clique {xs : List V} (n : xs.Nodup)
    (edges : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → EdgeOf B x y) :
    xs.Pairwise (EdgeOf B) :=
  List.pairwise_iff_getElem.mpr (fun _ _ hx hy lt =>
    edges _ (List.getElem_mem hx) _ (List.getElem_mem hy)
      ((List.nodup_iff_pairwise_ne.mp n).rel_getElem_of_lt hx hy lt))

theorem traceable_exceptional_left_from_star [DecidableEq V] (univ : List V)
    (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (pair : CommonPair B c i j s t)
    (someV : ∃ x, OuterMask B c i j s t 23 x) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  classical
  obtain ⟨xs,gate,remote,d,xf,gf,rf⟩ :=
    pair_host_from_star univ nd all sym loop free conn star rz pair
  obtain ⟨cliques,_,left,right⟩ := outer_projections sym loop free conn star pair rz
  obtain ⟨a,ha⟩ := someV
  let vs := univ.filter fun x => decide (OuterMask B c i j s t 23 x)
  let ws := univ.filter fun x => decide (OuterMask B c i j s t 27 x)
  let kl := univ.filter fun x => decide (x = s ∨ OuterMask B c i j s t 20 x)
  let kr := univ.filter fun x => decide (x = t ∨ OuterMask B c i j s t 24 x)
  have vm (x : V) : x ∈ vs ↔ OuterMask B c i j s t 23 x := by simp [vs,all]
  have wm (x : V) : x ∈ ws ↔ OuterMask B c i j s t 27 x := by simp [ws,all]
  have lm (x : V) : x ∈ kl ↔ x = s ∨ OuterMask B c i j s t 20 x := by simp [kl,all]
  have rm (x : V) : x ∈ kr ↔ x = t ∨ OuterMask B c i j s t 24 x := by simp [kr,all]
  have neS : s ≠ c := fun e => by
    have h := d.cs
    rw [e,loop] at h
    contradiction
  have neT : t ≠ c := fun e => by
    have h := d.ct
    rw [e,loop] at h
    contradiction
  have sn := star.2.1
  have noLeaf (u : V) (hu : u ∈ [i,j,s,t,c]) (uc : u ≠ c) (ui : u ≠ i) (uj : u ≠ j)
      (ug : u ∉ gate) (ur : u ∉ remote) :
      ¬ PlusGate (Outside xs c i j) gate remote u := by
    rintro ((f|e|e|e)|(g|r))
    · exact ((xf u).mp f).1.1 hu
    · exact uc e
    · exact ui e
    · exact uj e
    · exact ug g
    · exact ur r
  have noS := noLeaf s (by simp) neS
    (fun e => (List.nodup_cons.mp sn).1 (by simp [←e]))
    (fun e => (List.nodup_cons.mp (List.nodup_cons.mp sn).2).1 (by simp [←e])) d.os.1 d.os.2
  have noT := noLeaf t (by simp) neT
    (fun e => (List.nodup_cons.mp sn).1 (by simp [←e]))
    (fun e => (List.nodup_cons.mp (List.nodup_cons.mp sn).2).1 (by simp [←e])) d.ot.1 d.ot.2
  have notMiddle {m : Nat} {x : V} (h : OuterMask B c i j s t m x) :
      ¬ PlusGate (Outside xs c i j) gate remote x := by
    rintro ((f|e|e|e)|(g|r))
    · exact h.2.1 ((xf x).mp f)
    · exact h.1.1 (by simp [e])
    · exact h.1.1 (by simp [e])
    · exact h.1.1 (by simp [e])
    · exact h.1.2.2 ((gf x).mp g)
    · exact h.1.2.1 ((rf x).mp r)
  have lClique : kl.Pairwise (EdgeOf B) := frame_piece_clique (nd.filter _) (by
    intro x hx y hy ne
    rcases (lm x).mp hx with e|e <;> rcases (lm y).mp hy with f|f
    · exact (ne (e.trans f.symm)).elim
    · subst x; exact (sym s y).trans (star_mask_bits f.2.2).2.2.1
    · subst y; exact (star_mask_bits e.2.2).2.2.1
    · exact cliques x y 20 ne (by simp) e f)
  have rClique : kr.Pairwise (EdgeOf B) := frame_piece_clique (nd.filter _) (by
    intro x hx y hy ne
    rcases (rm x).mp hx with e|e <;> rcases (rm y).mp hy with f|f
    · exact (ne (e.trans f.symm)).elim
    · subst x; exact (sym t y).trans (star_mask_bits f.2.2).2.2.2.1
    · subst y; exact (star_mask_bits e.2.2).2.2.2.1
    · exact cliques x y 24 ne (by simp) e f)
  have noEq {m n : Nat} {x : V} (ne : m ≠ n)
      (a : OuterMask B c i j s t m x) (b : OuterMask B c i j s t n x) : False :=
    ne (outer_mask_disjoint a b)
  have vsMiss (x : V) (h : x ∈ vs) : ∃ p ∈ gate, ¬ EdgeOf B x p := by
    obtain ⟨q,hq,e⟩ := outer_omits_some_gateway ((vm x).mp h)
    exact ⟨q,(gf q).mpr hq,Bool.eq_false_iff.mp e⟩
  have wsMiss (x : V) (h : x ∈ ws) : ∃ p ∈ gate, ¬ EdgeOf B x p := by
    obtain ⟨q,hq,e⟩ := outer_omits_some_gateway ((wm x).mp h)
    exact ⟨q,(gf q).mpr hq,Bool.eq_false_iff.mp e⟩
  have vr : VInc B xs gate remote vs c i j t := by
    refine ⟨?_,?_,?_,?_,?_,vsMiss⟩
    · exact fun x h e => notMiddle ((vm x).mp e) h
    · intro x h
      have b := star_mask_bits ((vm x).mp h).2.2
      exact ⟨(sym i x).trans b.1,(sym j x).trans b.2.1⟩
    · exact fun x h => (sym c x).trans (star_mask_bits ((vm x).mp h).2.2).2.2.2.2
    · exact fun x h => (sym t x).trans (star_mask_bits ((vm x).mp h).2.2).2.2.2.1
    · intro h; exact ((vm t).mp h).1.1 (by simp)
  have ls : ∀ x, PlusGate (Outside xs c i j) gate remote x → x ∉ kl := by
    intro x h k
    rcases (lm x).mp k with e|e
    · subst x; exact noS h
    · exact notMiddle e h
  have opp : OppositeData (EdgeOf B) c (SegmentSet xs c i j gate remote vs kl) gate vs ws kr := by
    refine ⟨nd.filter _,nd.filter _,rClique,?_,?_,?_,?_,?_,wsMiss,?_,?_⟩
    · intro e
      have h := (rm t).mpr (Or.inl rfl)
      simp [e] at h
    · intro x wx ox
      have w := (wm x).mp wx
      rcases (rm x).mp ox with e|e
      · exact w.1.1 (by simp [e])
      · exact noEq (by decide : 27 ≠ 24) w e
    · intro x h q
      rcases q with w|r
      · have w' := (wm x).mp w
        rcases h with h|v|k
        · exact notMiddle w' h
        · exact noEq (by decide : 27 ≠ 23) w' ((vm x).mp v)
        · rcases (lm x).mp k with e|e
          · exact w'.1.1 (by simp [e])
          · exact noEq (by decide : 27 ≠ 20) w' e
      · rcases (rm x).mp r with e|e
        · subst x
          rcases h with h|v|k
          · exact noT h
          · exact ((vm t).mp v).1.1 (by simp)
          · rcases (lm t).mp k with e|e
            · exact d.st e.symm
            · exact e.1.1 (by simp)
        · rcases h with h|v|k
          · exact notMiddle e h
          · exact noEq (by decide : 24 ≠ 23) e ((vm x).mp v)
          · rcases (lm x).mp k with f|f
            · exact e.1.1 (by simp [f])
            · exact noEq (by decide : 24 ≠ 20) e f
    · intro x hx y hy
      have w := (wm x).mp hx
      rcases (rm y).mp hy with e|e
      · subst y; exact (star_mask_bits w.2.2).2.2.2.1
      · exact (right x y 24 (by simp) w e).2.1 rfl
    · intro x h
      rcases h with w|r
      · exact (sym c x).trans (star_mask_bits ((wm x).mp w).2.2).2.2.2.2
      · rcases (rm x).mp r with e|e
        · subst x; exact d.ct
        · exact (sym c x).trans (star_mask_bits e.2.2).2.2.2.2
    · intro x hx y hy ne q hq xq yq
      exact exterior_same_mask_edge sym loop free star pair ((gf q).mp hq)
        ((wm x).mp hx).1 ((wm y).mp hy).1 ne (Bool.eq_false_iff.mpr xq) (Bool.eq_false_iff.mpr yq)
        (by simp : 27 ∈ ([3,12,20,23,24,27] : List Nat)) ((wm x).mp hx).2.2 ((wm y).mp hy).2.2
    · intro y hy x hx q hq
      have e := exterior_opposite_mask_edge sym loop free star pair ((gf q).mp hq)
        ((vm y).mp hy).1 ((wm x).mp hx).1 ((vm y).mp hy).2.2 ((wm x).mp hx).2.2
      unfold EdgeOf
      rw [sym x y,e]
      cases B x q <;> cases B y q <;> decide
  refine d.nonempty_side (cl := kl) vr (nd.filter _) ?_ (nd.filter _) lClique ?_ ?_ ls ?_ ?_ opp ?_
  · intro e
    have h := (vm a).mpr ha
    simp [e] at h
  · intro e
    have h := (lm s).mpr (Or.inl rfl)
    simp [e] at h
  · intro x hx k
    have v := (vm x).mp hx
    rcases (lm x).mp k with e|e
    · exact v.1.1 (by simp [e])
    · exact noEq (by decide : 23 ≠ 20) v e
  · intro x hx y hy
    have v := (vm x).mp hx
    rcases (lm y).mp hy with e|e
    · subst y; exact (star_mask_bits v.2.2).2.2.1
    · exact (left x y 20 (by simp) v e).2.1 rfl
  · intro x hx y hy ne p hp xp yp
    exact exterior_same_mask_edge sym loop free star pair ((gf p).mp hp)
      ((vm x).mp hx).1 ((vm y).mp hy).1 ne xp yp
      (by simp : 23 ∈ ([3,12,20,23,24,27] : List Nat)) ((vm x).mp hx).2.2 ((vm y).mp hy).2.2
  · intro x
    by_cases q : PlusGate (Outside xs c i j) gate remote x
    · exact Or.inl (Or.inl q)
    by_cases h : x ∈ [i,j,s,t,c]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h
      · exact (q (Or.inl (Or.inr (Or.inr (Or.inl h))))).elim
      · exact (q (Or.inl (Or.inr (Or.inr (Or.inr h))))).elim
      · exact Or.inl (Or.inr (Or.inr ((lm x).mpr (Or.inl h))))
      · exact Or.inr (Or.inr ((rm x).mpr (Or.inl h)))
      · exact (q (Or.inl (Or.inr (Or.inl h)))).elim
    obtain ⟨m,hm,hx⟩ := outer_partition sym loop free star pair h
      (fun e => q (Or.inr (Or.inr ((rf x).mpr e))))
      (fun e => q (Or.inr (Or.inl ((gf x).mpr e))))
      (fun e => q (Or.inl (Or.inl ((xf x).mpr e))))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((left a x 3 (by simp) ha hx).1.1 rfl).elim
    · exact ((left a x 12 (by simp) ha hx).1.2.1 rfl).elim
    · exact Or.inl (Or.inr (Or.inr ((lm x).mpr (Or.inr hx))))
    · exact Or.inl (Or.inr (Or.inl ((vm x).mpr hx)))
    · exact Or.inr (Or.inr ((rm x).mpr (Or.inr hx)))
    · exact Or.inr (Or.inl ((wm x).mpr hx))
    · exact ((left a x 28 (by simp) ha hx).1.2.2 rfl).elim

theorem traceable_same_pair_from_star [DecidableEq V] (univ : List V)
    (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (pair : CommonPair B c i j s t) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  classical
  by_cases h : ∃ x, OuterMask B c i j s t 23 x
  · exact traceable_exceptional_left_from_star univ nd all sym loop free conn star rz pair h
  by_cases hr : ∃ x, OuterMask B c i j s t 27 x
  · obtain ⟨a,ha⟩ := hr
    have rperm (x : V) : StarRemote B [i,j,s,t,c] x ↔ StarRemote B [i,j,t,s,c] x :=
      remote_perm frame_perm x
    have gp (x : V) : StarGateway B [i,j,s,t,c] x ↔ StarGateway B [i,j,t,s,c] x :=
      gateway_perm frame_perm x
    refine traceable_exceptional_left_from_star univ nd all sym loop free conn (swap_star star)
      ((rperm z).mp rz)
      (swap_pair pair) ⟨a,swap_ext ha.1,?_,?_⟩
    · intro f
      exact ha.2.1 ⟨ha.1,fun p hp => f.2 p ((gp p).mp hp)⟩
    · rw [swap_mask,ha.2.2]; rfl
  · exact traceable_no_exceptional_from_star univ nd all sym loop free conn star rz pair
      (fun x => ⟨fun e => h ⟨x,e⟩,fun e => hr ⟨x,e⟩⟩)

#print axioms traceable_exceptional_left_from_star
#print axioms traceable_same_pair_from_star
end Wow199.Splice

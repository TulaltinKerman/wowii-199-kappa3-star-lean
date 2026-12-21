import OuterPartition

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {c i j s t z : V}

def KOrdinary (B : V → V → Bool) (c i j s t : V) (x : V) : Prop :=
  ∃ m ∈ ([20,24,28] : List Nat), OuterMask B c i j s t m x

theorem traceable_no_exceptional_from_star [DecidableEq V] (univ : List V)
    (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (pair : CommonPair B c i j s t)
    (noV : ∀ x, ¬ OuterMask B c i j s t 23 x ∧ ¬ OuterMask B c i j s t 27 x) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  classical
  obtain ⟨xs,gate,remote,d,xf,gf,rf⟩ :=
    pair_host_from_star univ nd all sym loop free conn star rz pair
  obtain ⟨cliques,aAnti,_,_⟩ := outer_projections sym loop free conn star pair rz
  let extra := univ.filter fun x => decide (OuterMask B c i j s t 3 x)
  let bridge := univ.filter fun x => decide (OuterMask B c i j s t 12 x)
  have em (x : V) : x ∈ extra ↔ OuterMask B c i j s t 3 x := by simp [extra,all]
  have bm (x : V) : x ∈ bridge ↔ OuterMask B c i j s t 12 x := by simp [bridge,all]
  have omDis {m : Nat} {x : V} (h : OuterMask B c i j s t m x) :
      ¬ PlusGate (Outside xs c i j) gate remote x := by
    intro q
    rcases q with ((f|a|b|e)|(g|r))
    · exact h.2.1 ((xf x).mp f)
    · exact h.1.1 (by simp [a])
    · exact h.1.1 (by simp [b])
    · exact h.1.1 (by simp [e])
    · exact h.1.2.2 ((gf x).mp g)
    · exact h.1.2.1 ((rf x).mp r)
  have class_mem (x : V) :
      MiddleExtra xs c i j gate remote extra x ∨ Band s t bridge x ∨
       KOrdinary B c i j s t x := by
    by_cases r : x ∈ remote
    · exact Or.inl (Or.inl (Or.inr (Or.inr r)))
    by_cases g : x ∈ gate
    · exact Or.inl (Or.inl (Or.inr (Or.inl g)))
    by_cases f : x ∈ xs
    · exact Or.inl (Or.inl (Or.inl (Or.inl f)))
    by_cases h : x ∈ [i,j,s,t,c]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with e|e|e|e|e
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl e)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr e)))))
      · exact Or.inr (Or.inl (Or.inl e))
      · exact Or.inr (Or.inl (Or.inr (Or.inr e)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl e))))
    obtain ⟨m,hm,hm'⟩ := outer_partition sym loop free star pair h
      (fun e => r ((rf x).mpr e)) (fun e => g ((gf x).mpr e)) (fun e => f ((xf x).mpr e))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inr ((em x).mpr hm'))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ((bm x).mpr hm'))))
    · exact Or.inr (Or.inr ⟨20,by simp,hm'⟩)
    · exact ((noV x).1 hm').elim
    · exact Or.inr (Or.inr ⟨24,by simp,hm'⟩)
    · exact ((noV x).2 hm').elim
    · exact Or.inr (Or.inr ⟨28,by simp,hm'⟩)
  have pdis (x : V) (hm : MiddleExtra xs c i j gate remote extra x) :
      ¬ Band s t bridge x ∧ ¬ KOrdinary B c i j s t x := by
    have no13 (m : Nat) (h : m ≠ 3) (a : OuterMask B c i j s t m x) : False := by
      rcases hm with mid | me
      · exact omDis a mid
      · exact h (outer_mask_disjoint a ((em x).mp me))
    have ns : s ≠ c := by
      intro e
      have edge := star.2.2.2 s (by simp)
      rw [e] at edge
      simp [EdgeOf,loop] at edge
    have nt : t ≠ c := by
      intro e
      have edge := star.2.2.2 t (by simp)
      rw [e] at edge
      simp [EdgeOf,loop] at edge
    have si : s ≠ i := fun e => (List.nodup_cons.mp star.2.1).1 (by simp [←e])
    have sj : s ≠ j := fun e => (List.nodup_cons.mp (List.nodup_cons.mp star.2.1).2).1 (by simp [←e])
    have ti : t ≠ i := fun e => (List.nodup_cons.mp star.2.1).1 (by simp [←e])
    have tj : t ≠ j := fun e => (List.nodup_cons.mp (List.nodup_cons.mp star.2.1).2).1 (by simp [←e])
    have noLeaf (u : V) (hu : u ∈ [i,j,s,t,c]) (uc : u ≠ c) (ui : u ≠ i) (uj : u ≠ j)
        (ug : u ∉ gate) (ur : u ∉ remote) :
        ¬ MiddleExtra xs c i j gate remote extra u := by
      rintro (((f|e|e|e)|(g|r))|a)
      · exact ((xf u).mp f).1.1 hu
      · exact uc e
      · exact ui e
      · exact uj e
      · exact ug g
      · exact ur r
      · exact ((em u).mp a).1.1 hu
    constructor
    · rintro (e|b|e)
      · subst x
        exact noLeaf s (by simp) ns si sj d.os.1 d.os.2 hm
      · exact no13 12 (by decide) ((bm x).mp b)
      · subst x
        exact noLeaf t (by simp) nt ti tj d.ot.1 d.ot.2 hm
    · rintro ⟨m,hn,h⟩
      apply no13 m _ h
      intro e; subst m; simp at hn
  have exData : ExtraClique (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) extra i j := by
    refine ⟨nd.filter _,List.pairwise_iff_getElem.mpr ?_,?_,?_,?_⟩
    · intro a b ha hb hlt
      have m1 : extra[a] ∈ extra := List.getElem_mem ha
      have m2 : extra[b] ∈ extra := List.getElem_mem hb
      have ne : extra[a] ≠ extra[b] := (List.nodup_iff_pairwise_ne.mp (nd.filter _)).rel_getElem_of_lt ha hb hlt
      exact cliques _ _ 3 ne (by simp) ((em _).mp m1) ((em _).mp m2)
    · intro x hx m; exact omDis ((em x).mp hx) m
    · intro x hx
      exact (sym i x).trans (star_mask_bits ((em x).mp hx).2.2).1
    · intro x hx
      exact (sym j x).trans (star_mask_bits ((em x).mp hx).2.2).2.1
  have kBits {x : V} (h : KOrdinary B c i j s t x) :
      (B c x = true ∧ B i x = false ∧ B j x = false) ∧
      (B s x = true ∨ B t x = true) ∧
      (B t x = false → OuterMask B c i j s t 20 x) ∧
      (B s x = false → OuterMask B c i j s t 24 x) := by
    obtain ⟨m,hm,h⟩ := h
    obtain ⟨a,b,e,f,g⟩ := star_mask_bits h.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨⟨(sym c x).trans g,(sym i x).trans a,(sym j x).trans b⟩,
        Or.inl ((sym s x).trans e),fun _ => h,fun q => by rw [sym s x,e] at q; contradiction⟩
    · exact ⟨⟨(sym c x).trans g,(sym i x).trans a,(sym j x).trans b⟩,
        Or.inr ((sym t x).trans f),fun q => by rw [sym t x,f] at q; contradiction,fun _ => h⟩
    · exact ⟨⟨(sym c x).trans g,(sym i x).trans a,(sym j x).trans b⟩,
        Or.inl ((sym s x).trans e),fun q => by rw [sym t x,f] at q; contradiction,
        fun q => by rw [sym s x,e] at q; contradiction⟩
  by_cases bEmpty : bridge = []
  · let k := univ.filter fun x => decide (x = s ∨ x = t ∨ KOrdinary B c i j s t x)
    have km (x : V) : x ∈ k ↔ x = s ∨ x = t ∨ KOrdinary B c i j s t x := by simp [k,all]
    refine d.no_B (k := k) exData ?_ ?_ (nd.filter _) ?_ ?_ ?_
    · intro x hm hk
      have h := pdis x hm
      rcases (km x).mp hk with e|e|e
      · exact h.1 (Or.inl e)
      · exact h.1 (Or.inr (Or.inr e))
      · exact h.2 e
    · intro x
      rcases class_mem x with h|h|h
      · exact Or.inl h
      · right
        apply (km x).mpr
        have e : x = s ∨ x = t := by simpa [Band,bEmpty] using h
        exact e.imp_right Or.inl
      · exact Or.inr ((km x).mpr (Or.inr (Or.inr h)))
    · intro e
      have h := (km s).mpr (Or.inl rfl)
      simp [e] at h
    · intro x hx
      rcases (km x).mp hx with e|e|e
      · subst x; exact ⟨d.cs,d.indep i (by simp) s (by simp),d.indep j (by simp) s (by simp)⟩
      · subst x; exact ⟨d.ct,d.indep i (by simp) t (by simp),d.indep j (by simp) t (by simp)⟩
      · exact (kBits e).1
    · intro x hx v hv
      rcases (km x).mp hx with e|e|e
      · subst x
        rcases hv with h|h
        · exact (d.miss v h).1
        · exact (sym s v).trans (star_mask_bits ((em v).mp h).2.2).2.2.1
      · subst x
        rcases hv with h|h
        · exact (d.miss v h).2
        · exact (sym t v).trans (star_mask_bits ((em v).mp h).2.2).2.2.2.1
      · obtain ⟨m,hm,e⟩ := e
        rcases hv with h|h
        · exact outer_misses_gateway sym loop free star pair e ((gf v).mp h) (by simp at hm ⊢; omega)
        · exact (sym x v).trans (aAnti v x m hm ((em v).mp h) e)
  · let k := univ.filter fun x => decide (KOrdinary B c i j s t x)
    have km (x : V) : x ∈ k ↔ KOrdinary B c i j s t x := by simp [k,all]
    refine d.with_B (k := k) (bridge := bridge) exData ?_ ?_ (nd.filter _) bEmpty ?_ ?_ ?_ ?_
      (nd.filter _) ?_ ?_ ?_ ?_ ?_
    · intro x hm h
      exact h.elim (pdis x hm).1 (fun hk => (pdis x hm).2 ((km x).mp hk))
    · intro x
      exact (class_mem x).imp_right (fun h => h.imp_right ((km x).mpr))
    · have n : bridge.Nodup := nd.filter _
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb hlt
      have ne : bridge[a] ≠ bridge[b] := (List.nodup_iff_pairwise_ne.mp n).rel_getElem_of_lt ha hb hlt
      exact cliques _ _ 12 ne (by simp) ((bm _).mp (List.getElem_mem ha)) ((bm _).mp (List.getElem_mem hb))
    · intro h; exact ((bm s).mp h).1.1 (by simp)
    · intro h; exact ((bm t).mp h).1.1 (by simp)
    · intro x hx
      have f := (star_mask_bits ((bm x).mp hx).2.2).2.2
      exact ⟨(sym s x).trans f.1,(sym t x).trans f.2.1⟩
    · intro x hx; exact (kBits ((km x).mp hx)).1
    · intro x hx h
      obtain ⟨m,hm,e⟩ := (km x).mp hx
      rcases h with eq|b|eq
      · exact e.1.1 (by simp [eq])
      · have eq := outer_mask_disjoint e ((bm x).mp b)
        subst m
        simp at hm
      · exact e.1.1 (by simp [eq])
    · intro x hx; exact (kBits ((km x).mp hx)).2.1
    · intro x hx y hy ne tx ty
      exact cliques x y 20 ne (by simp) ((kBits ((km x).mp hx)).2.2.1 tx)
        ((kBits ((km y).mp hy)).2.2.1 ty)
    · intro x hx y hy ne sx sy
      exact cliques x y 24 ne (by simp) ((kBits ((km x).mp hx)).2.2.2 sx)
        ((kBits ((km y).mp hy)).2.2.2 sy)

#print axioms traceable_no_exceptional_from_star
end Wow199.Splice

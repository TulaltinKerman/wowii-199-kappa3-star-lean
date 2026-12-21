import ActualGap
namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X Y : V → Prop}
variable {gate remote xs p q t cl vs : List V} {c i j y : V}

/-- Graph conditions for one nonempty class V_i and its clique K_i.
The bound for each outside vertex includes the triple-contact condition. -/
structure SideData (E : V → V → Prop) (xs : List V) (c i j : V)
    (gate remote vs cl : List V) : Prop where
  vn : vs.Nodup
  ve : vs ≠ []
  cn : cl.Nodup
  cc : cl.Pairwise E
  ce : cl ≠ []
  sep : ∀ x ∈ vs, x ∉ cl
  dis : ∀ x, PlusGate (Outside xs c i j) gate remote x → ¬ (x ∈ vs ∨ x ∈ cl)
  cross : ∀ x ∈ vs, ∀ v ∈ cl, E x v
  tips : ∀ x ∈ vs, E i x ∧ E j x
  hit : ∀ y, Outside xs c i j y → ThreeBound E (fun x => x ∈ vs) y
  miss : ∀ x ∈ vs, ∃ u ∈ gate, ¬ E x u
  shared : ∀ x ∈ vs, ∀ z ∈ vs, x ≠ z → ∀ u ∈ gate, ¬ E x u → ¬ E z u → E x z

/-- Either concatenate the first two pieces or find a real gateway neighbor
of the last end of p by using a gateway missed by the head of q. -/
theorem side_exit (s : SideData E xs c i j gate remote vs cl)
    (h : Cover E (fun x => x ∈ vs) [p,q,t]) :
    Boundary E p q ∨ ∃ u ∈ gate, ∀ x, p.getLast? = some x → E x u := by
  have pn := h.nonempty p (by simp)
  have qn := h.nonempty q (by simp)
  have pl := List.getLast?_eq_some_getLast pn
  have qh := List.head?_eq_some_head qn
  have xp := List.mem_of_getLast? pl
  have zq := List.mem_of_head? qh
  have xv := side_coverage h (q := p) (by simp) _ xp
  have zv := side_coverage h (q := q) (by simp) _ zq
  have ne := (List.pairwise_cons.mp h.disj).1 q (by simp) _ xp _ zq
  obtain ⟨u,hu,zu⟩ := s.miss _ zv
  by_cases e : E (p.getLast pn) u
  · exact Or.inr ⟨u,hu,fun _ he => (Option.some.inj (pl.symm.trans he)) ▸ e⟩
  · left
    intro a b ha hb
    have ea := Option.some.inj (pl.symm.trans ha)
    have eb := Option.some.inj (qh.symm.trans hb)
    subst a; subst b
    exact s.shared _ xv _ zv ne u hu e zu

def SegmentSet (xs : List V) (c i j : V) (gate remote vs cl : List V) (x : V) :=
  PlusGate (Outside xs c i j) gate remote x ∨ x ∈ vs ∨ x ∈ cl

/-- Absorb an entire nonempty side V_i and its clique K_i, preserving c.
This also handles the exceptional three-piece minimum cover of V_i. -/
theorem flexible_with_side [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (s : SideData E xs c i j gate remote vs cl) :
    ∃ l, Starts E (SegmentSet xs c i j gate remote vs cl) c l := by
  obtain ⟨r,y,hr,hy,place⟩ := flexible_middle_selected d g
  have tip : ∀ x ∈ vs, E r x := by
    intro x hx
    rcases hr with h|h
    · exact h.symm ▸ (s.tips x hx).1
    · exact h.symm ▸ (s.tips x hx).2
  have small (ps : List (List V)) (cov : Cover E (fun x => x ∈ vs) ps)
      (size : ps.length ≤ 2) :
      ∃ l, Starts E (SegmentSet xs c i j gate remote vs cl) c l := by
    have nonempty : ps ≠ [] := by
      intro eq
      have hh := (cov.spans _).mpr (List.head_mem s.ve)
      rw [eq] at hh
      simp at hh
    obtain ⟨root,hroot⟩ := g.some_gate
    obtain ⟨a,b,_,_,old⟩ := place root hroot
    exact attach_short old cov nonempty size s.cn s.cc s.ce g.sym s.sep s.cross s.dis tip
  obtain ⟨ps,mini⟩ := exists_minimum_cover E vs s.vn
  have out : y ∉ vs := fun hv => s.dis _ (Or.inl hy) (Or.inl hv)
  rcases minimum_three_center g.sym mini out (s.hit y hy) with size|⟨p,q,t,h,ep⟩
  · exact small _ mini.1 size
  rcases side_exit s h with link|⟨u,hu,pu⟩
  · exact small _ (cover_join_first h link) (by simp)
  obtain ⟨a,b,ay,bu,old⟩ := place u hu
  have incl := side_coverage h (q := p) (by simp)
  have detour := insert_at_gap old ay bu (h.paths p (by simp)) (h.nonempty p (by simp))
    (fun x hx hx' => s.dis x hx' (Or.inl (incl x hx))) ep pu
  have rest := remove_first_side h
  have sep : ∀ x, (PlusGate (Outside xs c i j) gate remote x ∨ x ∈ p) →
      ¬ ((x ∈ vs ∧ x ∉ p) ∨ x ∈ cl) := by
    intro x hx hk
    rcases hx with h0|h0
    · exact s.dis x h0 (hk.imp And.left id)
    · exact hk.elim (fun z => z.2 h0) (s.sep _ (incl _ h0))
  obtain ⟨l,hd,hp,sp⟩ := attach_short detour rest (by simp) (by simp) s.cn s.cc s.ce
    g.sym (fun x hx => s.sep x hx.1) (fun x hx => s.cross x hx.1)
    sep (fun x hx => tip x hx.1)
  refine ⟨l,hd,hp,?_⟩
  intro x
  apply (sp x).trans
  change (_ ∨ x ∈ p) ∨ (x ∈ vs ∧ x ∉ p) ∨ x ∈ cl ↔ _
  unfold SegmentSet
  by_cases hx : x ∈ p
  · simp [hx,incl x hx]
  · simp [hx]

#print axioms side_exit
#print axioms flexible_with_side
end Wow199.Splice

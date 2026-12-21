import PrescribedMiddle

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {gate remote xs p q extra : List V} {c i j e : V}

structure ExtraClique (E : V → V → Prop) (X : V → Prop) (extra : List V)
    (i j : V) : Prop where
  nd : extra.Nodup
  cl : extra.Pairwise E
  sep : ∀ x ∈ extra, ¬ X x
  left : ∀ x ∈ extra, E i x
  right : ∀ x ∈ extra, E j x

theorem SpanningEnds.congr {Y : V → Prop} (h : SpanningEnds E X c e p)
    (eq : ∀ x, X x ↔ Y x) : SpanningEnds E Y c e p :=
  ⟨h.1,h.2.1,h.2.2.1,fun x => (h.2.2.2 x).trans (eq x)⟩

theorem SpanningEnds.reverse_path (sym : ∀ {x y : V}, E x y → E y x)
    (h : SpanningEnds E X c e p) :
    SpanningEnds E X e c p.reverse :=
  ⟨(List.head?_reverse).trans h.2.1,(List.getLast?_reverse).trans h.1,
    vertexPath_rev sym h.2.2.1, fun x => List.mem_reverse.trans (h.2.2.2 x)⟩

theorem SpanningEnds.join_path {Y : V → Prop} {a b : V}
    (h : SpanningEnds E X c a p) (k : SpanningEnds E Y b e q)
    (disj : ∀ x, X x → ¬ Y x) (edge : E a b) :
    SpanningEnds E (fun x => X x ∨ Y x) c e (p ++ q) := by
  refine ⟨by rw [List.head?_append,h.1]; rfl,
    by rw [List.getLast?_append,k.2.1]; rfl,?_,?_⟩
  · apply join h.2.2.1 k.2.2.1
    · intro x hx y hy he
      subst y
      exact disj _ ((h.2.2.2 _).mp hx) ((k.2.2.2 _).mp hy)
    · intro x y hx hy
      have ax := Option.some.inj (h.2.1.symm.trans hx)
      have by' := Option.some.inj (k.1.symm.trans hy)
      subst x; subst y
      exact edge
  · intro x
    simp only [List.mem_append,h.2.2.2,k.2.2.2]

/-- With the extra clique present we reserve just one leaf for the part
to be filled. The other leaf, the clique and c will be added as a prefix. -/
theorem prescribed_reduced [DecidableEq V] (d : TipData E xs c i j)
    (sym : ∀ {x y : V}, E x y → E y x) (he : e ∈ xs) :
    MarkedCover E (fun x => x = i ∨ x ∈ xs) i e ∨
      MarkedCover E (fun x => x = j ∨ x ∈ xs) j e := by
  obtain ⟨a,ps,cov,ha,n⟩ := d.protect sym he
  cases ps with
  | nil =>
    exact Or.inl (marked_from_heads sym (addFront cov d.out.2.1) rfl ha (by simp))
  | cons b rest =>
    have bn := cov.nonempty b (by simp)
    have hhead := List.head?_eq_some_head bn
    have hmem := (cov.spans _).mp (List.mem_flatten.mpr
      ⟨b,by simp,List.mem_of_head? hhead⟩)
    have m : rest.length ≤ 1 := Nat.le_of_succ_le_succ n
    rcases d.see _ hmem with hi | hj
    · have h := prependFront (swapFront cov) d.out.2.1
        (fun _ h => (Option.some.inj (hhead.symm.trans h)) ▸ hi)
      exact Or.inl (marked_from_heads sym h rfl ha m)
    · have h := prependFront (swapFront cov) d.out.2.2
        (fun _ h => (Option.some.inj (hhead.symm.trans h)) ▸ hj)
      exact Or.inr (marked_from_heads sym h rfl ha m)

/-- The only contacts to the extra clique that this uses are from i and j.
In particular no contact from a gateway to that clique is needed. -/
theorem prefix_extra [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j)
    (hn : extra ≠ []) (ho : MarkedCover E (fun x => x = i ∨ x ∈ xs) i e) :
    ∃ l, SpanningEnds E (fun x => PlusGate (Outside xs c i j) gate remote x ∨
      x ∈ extra) c e l := by
  let Z := fun x => x = i ∨ x ∈ xs
  let T := PlusGate Z gate remote
  have sub (x) (hx : Z x) : Outside xs c i j x := by
    rcases hx with h|h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  obtain ⟨b,hb⟩ := fill_marked (g.restrict sub) ho
  have cj : SpanningEnds E (fun x => x = c ∨ x = j) c j [c,j] :=
    ⟨rfl,rfl,⟨by simp [d.cj],.cons d.hj (.one j)⟩,by intro x; simp⟩
  have ha : SpanningEnds E (fun x => x ∈ extra) (extra.head hn) (extra.getLast hn) extra :=
    ⟨List.head?_eq_some_head hn,List.getLast?_eq_some_getLast hn,⟨h.nd,clique_chain h.cl⟩,
      fun _ => Iff.rfl⟩
  have cc : Outside xs c i j c := Or.inr (Or.inl rfl)
  have jj : Outside xs c i j j := Or.inr (Or.inr (Or.inr rfl))
  have front := cj.join_path ha (by
    intro x hx he
    rcases hx with rfl | rfl
    · exact h.sep _ he (Or.inl cc)
    · exact h.sep _ he (Or.inl jj)) (h.right _ (List.mem_of_head? ha.1))
  have sep : ∀ x, ((x = c ∨ x = j) ∨ x ∈ extra) → ¬ T x := by
    intro x hx he
    rcases hx with (rfl | rfl) | ht
    · exact he.elim (fun m => m.elim d.ci d.out.1) (g.disj _ cc)
    · exact he.elim (fun m => m.elim (Ne.symm d.ij) d.out.2.2) (g.disj _ jj)
    · exact h.sep _ ht (he.imp (sub x) id)
  have done := front.join_path hb sep (g.sym (h.left _ (List.mem_of_getLast? ha.2.1)))
  refine ⟨_,done.congr ?_⟩
  intro x
  simp only [PlusGate,Outside,Z,or_assoc,or_comm,or_left_comm]

theorem prescribed_middle_with_clique [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote) (he : e ∈ xs)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j) :
    ∃ l, SpanningEnds E (fun x => PlusGate (Outside xs c i j) gate remote x ∨
      x ∈ extra) c e l := by
  by_cases hn : extra = []
  · obtain ⟨l,hl⟩ := prescribed_middle d g he
    exact ⟨l,hl.congr (by intro x; simp [hn])⟩
  rcases prescribed_reduced d g.sym he with hi|hj
  · exact prefix_extra d g h hn hi
  · have eq : Outside xs c i j = Outside xs c j i := by
      funext x
      simp only [Outside,or_comm,or_assoc]
    have g' : GatewayData E (Outside xs c j i) gate remote := eq ▸ g
    have h' : ExtraClique E (PlusGate (Outside xs c j i) gate remote) extra i j := eq ▸ h
    rw [eq]
    exact prefix_extra d.flip g' ⟨h'.nd,h'.cl,h'.sep,h'.right,h'.left⟩ hn hj

#print axioms prescribed_reduced
#print axioms prefix_extra
#print axioms prescribed_middle_with_clique
end Wow199.Splice

import NoBAssembly

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {gate remote xs p q k extra bridge : List V} {c i j s t : V}

def Band (s t : V) (bridge : List V) (x : V) :=
  x = s ∨ x ∈ bridge ∨ x = t

/-- Here k lists K minus the two original leaves s,t. The set B is bridge. -/
structure BandData (E : V → V → Prop) (c s t : V) (bridge k : List V) : Prop where
  st : s ≠ t
  cs : E c s
  ct : E c t
  ne : bridge ≠ []
  nd : bridge.Nodup
  clique : bridge.Pairwise E
  os : s ∉ bridge
  ot : t ∉ bridge
  cross : ∀ x ∈ bridge, E s x ∧ E t x
  kn : k.Nodup
  bd : TwoBound E (fun x => x ∈ k)
  center : ∀ x ∈ k, E c x
  sep : ∀ x ∈ k, ¬ Band s t bridge x
  touch : ∀ x ∈ k, E s x ∨ E t x
  onlyS : ∀ x ∈ k, ∀ y ∈ k, x ≠ y → ¬ E t x → ¬ E t y → E x y
  onlyT : ∀ x ∈ k, ∀ y ∈ k, x ≠ y → ¬ E s x → ¬ E s y → E x y

theorem BandData.core (sym : ∀ {x y : V}, E x y → E y x)
    (d : BandData E c s t bridge k) :
    SpanningEnds E (Band s t bridge) s t (s :: (bridge ++ [t])) := by
  have path := through_clique s t d.ne d.nd d.clique d.os d.ot d.st
    (fun x hx => (d.cross x hx).1) (fun x hx => sym (d.cross x hx).2)
  refine ⟨rfl,?_,path,?_⟩
  · change ((s::bridge) ++ [t]).getLast? = some t
    rw [List.getLast?_append]; rfl
  · intro x
    simp [Band]

theorem BandData.different (d : BandData E c s t bridge k)
    {x y : V} (hx : x ∈ k) (hy : y ∈ k) (ne : x ≠ y) (no : ¬ E x y) :
    (E s x ∧ E t y) ∨ (E t x ∧ E s y) := by
  by_cases sx : E s x
  · by_cases ty : E t y
    · exact Or.inl ⟨sx,ty⟩
    · have sy := (d.touch _ hy).resolve_right ty
      have tx : E t x := Classical.byContradiction
        (fun h => no (d.onlyS _ hx _ hy ne h ty))
      exact Or.inr ⟨tx,sy⟩
  · have tx := (d.touch _ hx).resolve_left sx
    have sy : E s y := Classical.byContradiction
      (fun h => no (d.onlyT _ hx _ hy ne sx h))
    exact Or.inr ⟨tx,sy⟩

theorem BandData.path [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (d : BandData E c s t bridge k) :
    ∃ z l, E c z ∧ Starts E (fun x => Band s t bridge x ∨ x ∈ k) z l := by
  have core := d.core sym
  by_cases empty : k = []
  · refine ⟨_,_,d.cs,core.1,core.2.2.1,fun x => (core.2.2.2 x).trans ?_⟩
    simp [empty]
  rcases minimum_one_two sym d.kn empty d.bd with ⟨a,h⟩|⟨a,b,h⟩
  · have an := h.nonempty a (by simp)
    have pa : Starts E (fun x => x ∈ k) (a.head an) a :=
      ⟨List.head?_eq_some_head an,h.paths _ (by simp),fun x => by simpa using h.spans x⟩
    have ak := (pa.2.2 _).mp (List.head_mem an)
    have dis : ∀ x, Band s t bridge x → x ∉ k := fun x hx hv => d.sep x hv hx
    rcases d.touch _ ak with sa|ta
    · exact ⟨_,_,d.ct,join_after (core.reverse_path sym) pa dis sa⟩
    · exact ⟨_,_,d.cs,join_after core pa dis ta⟩
  · have an := h.1.nonempty a (by simp)
    have bn := h.1.nonempty b (by simp)
    have ax := side_coverage h.1 (q := a) (by simp)
    have bx := side_coverage h.1 (q := b) (by simp)
    have ab := (List.pairwise_cons.mp h.1.disj).1 b (by simp)
    have ap : SpanningEnds E (fun x => x ∈ a) (a.head an) (a.getLast an) a :=
      ⟨List.head?_eq_some_head an,List.getLast?_eq_some_getLast an,h.1.paths _ (by simp),
        fun _ => Iff.rfl⟩
    have bp : Starts E (fun x => x ∈ b) (b.head bn) b :=
      ⟨List.head?_eq_some_head bn,h.1.paths _ (by simp),fun _ => Iff.rfl⟩
    have useCore {u v : V} {path : List V} (hcore : SpanningEnds E (Band s t bridge) u v path)
        (ua : E u (a.getLast an)) (vb : E v (b.head bn)) :
        ∃ z l, E c z ∧ Starts E (fun x => Band s t bridge x ∨ x ∈ k) z l := by
      have first := ap.join_path hcore (fun x hx => d.sep x (ax x hx)) (sym ua)
      have result := join_after first bp (by
        intro x hx xb
        rcases hx with ha|hb
        · exact ab x ha x xb rfl
        · exact d.sep x (bx _ xb) hb) vb
      refine ⟨_,_,d.center _ (ax _ (List.head_mem an)),result.1,result.2.1,?_⟩
      intro x
      have mem : x ∈ k ↔ x ∈ a ∨ x ∈ b := by simpa using (h.1.spans x).symm
      exact (result.2.2 x).trans (by simp only [mem,or_assoc,or_left_comm,or_comm])
    have last := List.getLast_mem an
    have head := List.head_mem bn
    have no := first_last_no_edge sym h ap.2.1 bp.1
    rcases d.different (ax _ last) (bx _ head) (ab _ last _ head) no with ⟨sa,tb⟩|⟨ta,sb⟩
    · exact useCore core sa tb
    · exact useCore (core.reverse_path sym) ta sb

theorem traceable_with_B [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j)
    (b : BandData E c s t bridge k)
    (dis : ∀ x, MiddleExtra xs c i j gate remote extra x → ¬ (Band s t bridge x ∨ x ∈ k))
    (all : ∀ x, MiddleExtra xs c i j gate remote extra x ∨ Band s t bridge x ∨ x ∈ k) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l := by
  obtain ⟨z,l,hz,hl⟩ := b.path g.sym
  exact finish_flexible d g h dis all hl hz

#print axioms BandData.path
#print axioms traceable_with_B
end Wow199.Splice

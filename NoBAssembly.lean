import TwoPieceRotation

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X Y : V → Prop}
variable {gate remote xs p q k extra : List V} {c i j r y : V}

def MiddleExtra (xs : List V) (c i j : V) (gate remote extra : List V) (x : V) :=
  PlusGate (Outside xs c i j) gate remote x ∨ x ∈ extra

theorem join_after (h : SpanningEnds E X c r p) (b : Starts E Y y q)
    (sep : ∀ x, X x → ¬ Y x) (edge : E r y) :
    Starts E (fun x => X x ∨ Y x) c (p ++ q) := by
  have qn : q ≠ [] := by
    intro he
    have e := b.1
    rw [he] at e
    contradiction
  have full := h.join_path (show SpanningEnds E Y y (q.getLast qn) q from
    ⟨b.1,List.getLast?_eq_some_getLast qn,b.2⟩) sep edge
  exact ⟨full.1,full.2.2⟩

/-- In the flexible case the optional clique may be appended at the leaf. -/
theorem flexible_extra [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j) :
    ∃ l, Starts E (MiddleExtra xs c i j gate remote extra) c l := by
  obtain ⟨r,l,hr,m⟩ := flexible_middle d g
  by_cases he : extra = []
  · refine ⟨l,m.1,m.2.2.1,fun x => (m.2.2.2 x).trans ?_⟩
    simp [MiddleExtra,he]
  have ex : Starts E (fun x => x ∈ extra) (extra.head he) extra :=
    ⟨List.head?_eq_some_head he,⟨h.nd,clique_chain h.cl⟩,fun _ => Iff.rfl⟩
  have edge : E r (extra.head he) := by
    rcases hr with rfl|rfl
    · exact h.left _ (List.head_mem he)
    · exact h.right _ (List.head_mem he)
  exact ⟨_,join_after m ex (fun x hx hv => h.sep x hv hx) edge⟩

theorem finish_flexible [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j)
    (dis : ∀ x, MiddleExtra xs c i j gate remote extra x → ¬ X x)
    (all : ∀ x, MiddleExtra xs c i j gate remote extra x ∨ X x)
    (kpath : Starts E X y q) (edge : E c y) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l := by
  obtain ⟨l,hl⟩ := flexible_extra d g h
  obtain ⟨hp,sp⟩ := join_starts g.sym hl kpath dis edge
  exact ⟨_,hp,fun x => (sp _).mpr (all x)⟩

/-- A cut of K has a crossing edge or an edge to F. This is the precise
connectivity input remaining in the case with neither V class nor B. -/
def ContactsF (E : V → V → Prop) (xs k : List V) : Prop :=
  ∀ w : List V, w ≠ [] → (∀ x ∈ w, x ∈ k) → (∃ x ∈ k, x ∉ w) →
    ∃ x ∈ w, ∃ u, (u ∈ xs ∨ (u ∈ k ∧ u ∉ w)) ∧ E x u

/-- If both V classes and the B clique are empty, absorb K via a single
flexible end or via a split between the center and a prescribed F end. -/
theorem traceable_no_B [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (h : ExtraClique E (PlusGate (Outside xs c i j) gate remote) extra i j)
    (dis : ∀ x, MiddleExtra xs c i j gate remote extra x → x ∉ k)
    (all : ∀ x, MiddleExtra xs c i j gate remote extra x ∨ x ∈ k)
    (kn : k.Nodup) (ke : k ≠ []) (bd : TwoBound E (fun x => x ∈ k))
    (center : ∀ x ∈ k, E c x) (cut : ContactsF E xs k) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l := by
  have finish (l : List V) (path : VertexPath E l) (sp : ∀ x, x ∈ l ↔ x ∈ k) :
      ∃ r, VertexPath E r ∧ ∀ x, x ∈ r := by
    have ln : l ≠ [] := by
      intro eq
      have hm := (sp _).mpr (List.head_mem ke)
      rw [eq] at hm
      contradiction
    have hd := List.head?_eq_some_head ln
    exact finish_flexible d g h dis all ⟨hd,path,sp⟩
      (center _ ((sp _).mp (List.mem_of_head? hd)))
  rcases minimum_one_two g.sym kn ke bd with ⟨l,one⟩|⟨a,b,two⟩
  · exact finish l (one.paths _ (by simp)) (by intro x; simpa using one.spans x)
  have suba := side_coverage two.1 (q := a) (by simp)
  have subb := side_coverage two.1 (q := b) (by simp)
  have an := two.1.nonempty a (by simp)
  have bn := two.1.nonempty b (by simp)
  have sep := (List.pairwise_cons.mp two.1.disj).1 b (by simp)
  have mem (x : V) : x ∈ a ∨ x ∈ b ↔ x ∈ k := by simpa using two.1.spans x
  obtain ⟨x,hx,u,hu,edge⟩ := cut b bn subb
    ⟨_,suba _ (List.head_mem an),fun v => sep _ (List.head_mem an) _ v rfl⟩
  obtain ⟨b',hb⟩ := expose_in_two g.sym (minimum_swap two) bd hx
  rcases hu with e | ⟨uk,ub⟩
  · obtain ⟨m,hm⟩ := prescribed_middle_with_clique d g e h
    have right := join_after hm hb (fun v hv h' => dis _ hv (subb _ h')) (g.sym edge)
    have left : Starts E (fun v => v ∈ a) (a.head an) a :=
      ⟨List.head?_eq_some_head an,two.1.paths a (by simp),fun _ => Iff.rfl⟩
    obtain ⟨hp,sp⟩ := join_starts g.sym right left (by
      intro v hv va
      rcases hv with h0|h0
      · exact dis _ h0 (suba _ va)
      · exact sep _ va _ h0 rfl) (center _ (suba _ (List.head_mem an)))
    refine ⟨_,hp,fun v => (sp v).mpr ?_⟩
    rcases all v with h0|h0
    · exact Or.inl (Or.inl h0)
    · rcases (mem v).mpr h0 with ha|hb'
      · exact Or.inr ha
      · exact Or.inl (Or.inr hb')
  · have ua := ((mem u).mpr uk).resolve_right ub
    obtain ⟨a',ha⟩ := expose_in_two g.sym two bd ua
    obtain ⟨hp,sp⟩ := join_starts g.sym ha hb (fun v va vb => sep _ va _ vb rfl) (g.sym edge)
    exact finish _ hp (fun v => (sp v).trans (mem v))

#print axioms flexible_extra
#print axioms finish_flexible
#print axioms traceable_no_B
end Wow199.Splice

import CliqueMiddle

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X Y Z : V → Prop}
variable {p q a b t l cl : List V} {c y u r : V}

/-- Spanning path starting at c. -/
def Starts (E : V → V → Prop) (X : V → Prop) (c : V) (l : List V) :=
  l.head? = some c ∧ VertexPath E l ∧ (∀ x, x ∈ l ↔ X x)

/-- Insert a path at an actual pair of consecutive ends.
The previous edge is replaced by the two new boundaries. -/
theorem insert_at_gap
    (old : SpanningEnds E X c r (a ++ b)) (ay : a.getLast? = some y)
    (bu : b.head? = some u) (hp : VertexPath E p) (pn : p ≠ [])
    (dis : ∀ x ∈ p, ¬ X x) (left : AtHead E y p)
    (right : ∀ x, p.getLast? = some x → E x u) :
    SpanningEnds E (fun x => X x ∨ x ∈ p) c r ((a ++ p) ++ b) := by
  have ha : VertexPath E a := by simpa using vertexPath_take old.2.2.1 a.length
  have hb : VertexPath E b := by simpa using vertexPath_drop old.2.2.1 a.length
  have hab := (List.nodup_append.mp old.2.2.1.1).2.2
  have da : PieceDisjoint a p := by
    intro x hx v hv eq
    subst v
    exact dis x hv ((old.2.2.2 x).mp (List.mem_append.mpr (Or.inl hx)))
  have db : PieceDisjoint p b := by
    intro x hx v hv eq
    subst v
    exact dis x hx ((old.2.2.2 x).mp (List.mem_append.mpr (Or.inr hv)))
  have ap := join ha hp da (by
    intro z v hz hv
    have eq := Option.some.inj (ay.symm.trans hz)
    subst z
    exact left v hv)
  have full := join ap hb (by
    intro x hx v hv
    rcases List.mem_append.mp hx with h|h
    · exact hab x h v hv
    · exact db x h v hv) (by
    intro z v hz hv
    have eq := Option.some.inj (bu.symm.trans hv)
    subst v
    rw [List.getLast?_append,List.getLast?_eq_some_getLast pn] at hz
    apply right
    rw [List.getLast?_eq_some_getLast pn]
    exact hz)
  have an : a ≠ [] := by intro e; rw [e] at ay; contradiction
  have bn : b ≠ [] := by intro e; rw [e] at bu; contradiction
  refine ⟨?_,?_,full,?_⟩
  · have h := old.1
    simp only [List.head?_append,List.head?_eq_some_head an,Option.some_or] at h ⊢
    exact h
  · have h := old.2.1
    simp only [List.getLast?_append,List.getLast?_eq_some_getLast bn,Option.some_or] at h ⊢
    exact h
  · intro x
    simp only [←old.2.2.2 x,List.mem_append,or_assoc,or_comm]

theorem side_coverage {ps : List (List V)} (h : Cover E X ps)
    {q : List V} (hq : q ∈ ps) : ∀ x ∈ q, X x :=
  fun x hx => (h.spans x).mp (List.mem_flatten.mpr ⟨q,hq,hx⟩)

theorem remove_first_side {ps : List (List V)} (h : Cover E X (p::ps)) :
    Cover E (fun x => X x ∧ x ∉ p) ps := by
  have hd := List.pairwise_cons.mp h.disj
  refine ⟨fun q hq => h.nonempty _ (by simp [hq]),
    fun q hq => h.paths _ (by simp [hq]),hd.2,?_⟩
  intro x
  have hx := h.spans x
  rw [List.flatten_cons,List.mem_append] at hx
  constructor
  · intro he
    obtain ⟨q,hq,hxq⟩ := List.mem_flatten.mp he
    exact ⟨hx.mp (Or.inr he),fun xp => hd.1 _ hq _ xp _ hxq rfl⟩
  · exact fun he => (hx.mpr he.1).resolve_left he.2

/-- The side consisting of at most two paths and a complete, nonempty clique
starts at a vertex of the paths. -/
theorem short_side {ps : List (List V)} (h : Cover E Y ps)
    (hn : ps ≠ []) (size : ps.length ≤ 2)
    (nd : cl.Nodup) (clique : cl.Pairwise E) (ne : cl ≠ [])
    (sym : ∀ {x y : V}, E x y → E y x)
    (sep : ∀ x, Y x → x ∉ cl) (cross : ∀ x, Y x → ∀ v ∈ cl, E x v) :
    ∃ z s, Y z ∧ Starts E (fun x => Y x ∨ x ∈ cl) z s := by
  match ps with
  | [] => contradiction
  | [a] =>
    have an := h.nonempty a (by simp)
    have ax := side_coverage h (q := a) (by simp)
    have he := List.head?_eq_some_head an
    have path := join (h.paths a (by simp)) (show VertexPath E cl from ⟨nd,clique_chain clique⟩)
      (by intro x hx y hy eq; subst y; exact sep _ (ax _ hx) hy)
      (fun x y hx hy => cross x (ax _ (List.mem_of_getLast? hx)) _ (List.mem_of_head? hy))
    refine ⟨_,a++cl,ax _ (List.mem_of_head? he),by rw [List.head?_append,he]; rfl,path,?_⟩
    intro x
    simp [←h.spans x]
  | [a,b] =>
    have an := h.nonempty a (by simp)
    have ax := side_coverage h (q := a) (by simp)
    have bx := side_coverage h (q := b) (by simp)
    have he := List.head?_eq_some_head an
    have path := bridge_pieces_by_clique (h.paths a (by simp)) (h.paths b (by simp))
      nd clique ne ((List.pairwise_cons.mp h.disj).1 b (by simp))
      (by intro x hx y hy eq; subst y; exact sep _ (ax _ hx) hy)
      (by intro x hx y hy eq; subst y; exact sep _ (bx _ hy) hx)
      (fun x hx v hv => cross x (ax _ hx) v hv)
      (fun x hx v hv => sym (cross v (bx _ hv) x hx))
    refine ⟨_,a++cl++b,ax _ (List.mem_of_head? he),?_,path,?_⟩
    · simp only [List.head?_append,he,Option.some_or]
    · intro x
      simp [←h.spans x,or_comm,or_left_comm]
  | _::_::_::_ => simp at size

theorem attach_short {ps : List (List V)} (m : SpanningEnds E X c r l)
    (h : Cover E Y ps) (hn : ps ≠ []) (size : ps.length ≤ 2)
    (nd : cl.Nodup) (clique : cl.Pairwise E) (ne : cl ≠ [])
    (sym : ∀ {x y : V}, E x y → E y x)
    (sep : ∀ x, Y x → x ∉ cl) (cross : ∀ x, Y x → ∀ v ∈ cl, E x v)
    (dis : ∀ x, X x → ¬ (Y x ∨ x ∈ cl)) (tip : ∀ x, Y x → E r x) :
    ∃ s, Starts E (fun x => X x ∨ Y x ∨ x ∈ cl) c s := by
  obtain ⟨z,s,hz,hd,hp,sp⟩ := short_side h hn size nd clique ne sym sep cross
  refine ⟨l++s,by rw [List.head?_append,m.1]; rfl,?_,?_⟩
  · apply join m.2.2.1 hp
    · intro x hx v hv eq
      subst v
      exact dis x ((m.2.2.2 _).mp hx) ((sp _).mp hv)
    · intro x y hx hy
      have ex := Option.some.inj (m.2.1.symm.trans hx)
      have ey := Option.some.inj (hd.symm.trans hy)
      subst x; subst y
      exact tip z hz
  · intro x
    simp only [List.mem_append,m.2.2.2,sp]

#print axioms insert_at_gap
#print axioms short_side
#print axioms attach_short
end Wow199.Splice

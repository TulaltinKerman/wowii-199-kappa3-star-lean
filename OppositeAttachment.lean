import SideAttachment

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X Y : V → Prop}
variable {gate remote xs p q t cl vs ws other : List V} {c i j y : V}

/-- The opposite class has at most two independent vertices. The common
reference vertex y is any one member of the nonempty first class. -/
theorem opposite_bound (miss : ∀ x ∈ ws, ∃ u ∈ gate, ¬ E x u)
    (shared : ∀ x ∈ ws, ∀ z ∈ ws, x ≠ z → ∀ u ∈ gate, ¬ E x u → ¬ E z u → E x z)
    (rule : ∀ x ∈ ws, ∀ u ∈ gate, E x y ↔ (E x u ↔ E y u)) :
    ∀ w : List V, w.Nodup → w.Pairwise (fun x z => ¬ E x z) →
      (∀ x ∈ w, x ∈ ws) → w.length ≤ 2 := by
  have forbid {a b : V} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (nab : ¬ E a b)
      (eq : E a y ↔ E b y) : False := by
    obtain ⟨u,hu,au⟩ := miss _ ha
    have ab := ((rule a ha u hu).symm.trans eq).trans (rule b hb u hu)
    have bu : ¬ E b u := by
      intro e
      by_cases yu : E y u
      · exact au ((ab.mpr (iff_of_true e yu)).mpr yu)
      · exact yu ((ab.mp (iff_of_false au yu)).mp e)
    exact nab (shared a ha b hb ne u hu au bu)
  intro w wn wi wh
  match w with
  | [] | [_] | [_,_] => simp
  | a::b::d::l =>
    have n := List.nodup_cons.mp wn
    have n' := List.nodup_cons.mp n.2
    have m := List.pairwise_cons.mp wi
    have m' := List.pairwise_cons.mp m.2
    have ha := wh a (by simp)
    have hb := wh b (by simp)
    have hd := wh d (by simp)
    have ab := forbid ha hb (by intro h; exact n.1 (by simp [h])) (m.1 b (by simp))
    have ad := forbid ha hd (by intro h; exact n.1 (by simp [h])) (m.1 d (by simp))
    have bd := forbid hb hd (by intro h; exact n'.1 (by simp [h])) (m'.1 d (by simp))
    exfalso
    by_cases ea : E a y <;> by_cases eb : E b y <;> by_cases ed : E d y
    all_goals first
      | exact ab (iff_of_true ea eb)
      | exact ab (iff_of_false ea eb)
      | exact ad (iff_of_true ea ed)
      | exact ad (iff_of_false ea ed)
      | exact bd (iff_of_true eb ed)
      | exact bd (iff_of_false eb ed)

structure OppositeData (E : V → V → Prop) (c : V) (base : V → Prop)
    (gate vs ws other : List V) : Prop where
  wn : ws.Nodup
  onodup : other.Nodup
  clique : other.Pairwise E
  nonempty : other ≠ []
  sep : ∀ x ∈ ws, x ∉ other
  dis : ∀ x, base x → ¬ (x ∈ ws ∨ x ∈ other)
  cross : ∀ x ∈ ws, ∀ v ∈ other, E x v
  center : ∀ x, x ∈ ws ∨ x ∈ other → E c x
  miss : ∀ x ∈ ws, ∃ u ∈ gate, ¬ E x u
  shared : ∀ x ∈ ws, ∀ z ∈ ws, x ≠ z → ∀ u ∈ gate, ¬ E x u → ¬ E z u → E x z
  rule : ∀ y ∈ vs, ∀ x ∈ ws, ∀ u ∈ gate, E x y ↔ (E x u ↔ E y u)

/-- Treat an empty opposite class directly by traversing its clique. -/
theorem OppositeData.path [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    (o : OppositeData E c X gate vs ws other) (ve : vs ≠ []) :
    ∃ z l, E c z ∧ Starts E (fun x => x ∈ ws ∨ x ∈ other) z l := by
  by_cases hn : ws = []
  · have he := List.head?_eq_some_head o.nonempty
    exact ⟨_,other,o.center _ (Or.inr (List.mem_of_head? he)),he,
      ⟨o.onodup,clique_chain o.clique⟩,by intro x; simp [hn]⟩
  have bd := opposite_bound o.miss o.shared (o.rule _ (List.head_mem ve))
  obtain ⟨p,ps,⟨cov,_⟩,len⟩ :=
    protected_cover_of_independence_bound sym o.wn (List.head_mem hn) bd
  obtain ⟨z,l,hz,hl⟩ := short_side cov (by simp) len o.onodup o.clique o.nonempty
    sym o.sep o.cross
  exact ⟨z,l,o.center _ (Or.inl hz),hl⟩

theorem join_starts (sym : ∀ {x y : V}, E x y → E y x)
    (left : Starts E X c p) (right : Starts E Y y q)
    (sep : ∀ x, X x → ¬ Y x) (edge : E c y) :
    VertexPath E (p.reverse ++ q) ∧ (∀ x, x ∈ p.reverse ++ q ↔ X x ∨ Y x) := by
  constructor
  · apply join (vertexPath_rev sym left.2.1) right.2.1
    · intro x hx z hz eq
      subst z
      exact sep x ((left.2.2 x).mp (List.mem_reverse.mp hx)) ((right.2.2 x).mp hz)
    · intro x z hx hz
      rw [List.getLast?_reverse,left.1] at hx
      have ex := Option.some.inj hx
      have ez := Option.some.inj (right.1.symm.trans hz)
      subst x; subst z
      exact edge
  · intro x
    simp only [List.mem_append,List.mem_reverse,left.2.2,right.2.2]

/-- Conditional Hamilton path on the whole host when at least one V_i is
nonempty. Local incidence and partition data are explicit inputs. -/
theorem traceable_nonempty_side [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote)
    (s : SideData E xs c i j gate remote vs cl)
    (o : OppositeData E c (SegmentSet xs c i j gate remote vs cl) gate vs ws other)
    (all : ∀ x, SegmentSet xs c i j gate remote vs cl x ∨ x ∈ ws ∨ x ∈ other) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l := by
  obtain ⟨l,hl⟩ := flexible_with_side d g s
  obtain ⟨z,t,ez,ht⟩ := o.path g.sym s.ve
  obtain ⟨hp,sp⟩ := join_starts g.sym hl ht o.dis ez
  exact ⟨_,hp,fun x => (sp x).mpr (all x)⟩

#print axioms opposite_bound
#print axioms OppositeData.path
#print axioms traceable_nonempty_side
end Wow199.Splice

import FlexibleThree
import GroupTours

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {X : V → Prop}
variable {gate remote xs : List V} {c i j r : V}

/-- The incidence data actually used when filling the gaps. -/
structure GatewayData (E : V → V → Prop) (X : V → Prop)
    (gate remote : List V) : Prop where
  sym : ∀ {x y : V}, E x y → E y x
  g3 : 3 ≤ gate.length
  tours : ∀ root ∈ gate, Tours E gate (fun x => x ∈ gate ∨ x ∈ remote) root
  disj : ∀ x, X x → ¬ (x ∈ gate ∨ x ∈ remote)
  cross : ∀ x, X x → ∀ y ∈ gate, E x y

def Outside (xs : List V) (c i j x : V) := x ∈ xs ∨ x = c ∨ x = i ∨ x = j
def PlusGate (X : V → Prop) (gate remote : List V) (x : V) :=
  X x ∨ (x ∈ gate ∨ x ∈ remote)

def MarkedCover (E : V → V → Prop) (X : V → Prop) (u v : V) : Prop :=
  ∃ a b m, a.head? = some u ∧ b.getLast? = some v ∧ m.length ≤ 1 ∧
    Cover E X (a::(m++[b]))

def SpanningEnds (E : V → V → Prop) (X : V → Prop) (u v : V) (l : List V) : Prop :=
  l.head? = some u ∧ l.getLast? = some v ∧ VertexPath E l ∧ (∀ x, x ∈ l ↔ X x)

theorem GatewayData.restrict {Y : V → Prop} (g : GatewayData E X gate remote)
    (h : ∀ x, Y x → X x) : GatewayData E Y gate remote :=
  {g with disj := fun x hx => g.disj x (h x hx), cross := fun x hx => g.cross x (h x hx)}

theorem GatewayData.some_gate (g : GatewayData E X gate remote) : ∃ x, x ∈ gate := by
  have n := g.g3
  cases gate with
  | nil => simp at n
  | cons x l => exact ⟨x,by simp⟩

/-- Choose the outside endpoint y first. Every gateway can then face it
across a real consecutive edge of the resulting spanning path. -/
theorem fill_marked_selected [DecidableEq V] (g : GatewayData E X gate remote)
    (h : MarkedCover E X c r) :
    ∃ y, X y ∧ ∀ root ∈ gate, ∃ a b : List V,
      a.getLast? = some y ∧ b.head? = some root ∧
      SpanningEnds E (PlusGate X gate remote) c r (a ++ b) := by
  obtain ⟨a,b,m,ha,hb,ml,ho⟩ := h
  have an := ho.nonempty a (by simp)
  have ay := List.getLast?_eq_some_getLast an
  refine ⟨a.getLast an,(ho.spans _).mp (List.mem_flatten.mpr
    ⟨a,by simp,List.mem_of_getLast? ay⟩),?_⟩
  intro root hm
  obtain ⟨⟨u,ur,ue,one⟩,⟨s,t,sr,se,te,two⟩⟩ :=
    g.tours root hm
  cases m with
  | nil =>
    obtain ⟨hp,sp,hd,tl⟩ := fill_one_gap ho one ue g.disj g.sym g.cross
    refine ⟨a,[u,b].flatten,ay,?_,hd.trans ha,tl.trans hb,hp,sp⟩
    change (u ++ [b].flatten).head? = some root
    rw [List.head?_append,ur]; rfl
  | cons d rest =>
    have eq : rest = [] := List.eq_nil_iff_length_eq_zero.mpr (by
      change rest.length + 1 ≤ 1 at ml
      omega)
    subst rest
    obtain ⟨hp,sp,hd,tl⟩ := fill_two_gaps ho two se te g.disj g.sym g.cross
    refine ⟨a,[s,d,t,b].flatten,ay,?_,hd.trans ha,tl.trans hb,hp,sp⟩
    change (s ++ [d,t,b].flatten).head? = some root
    rw [List.head?_append,sr]; rfl

theorem fill_marked [DecidableEq V] (g : GatewayData E X gate remote)
    (h : MarkedCover E X c r) :
    ∃ l, SpanningEnds E (PlusGate X gate remote) c r l := by
  obtain ⟨_,_,f⟩ := fill_marked_selected g h
  obtain ⟨root,hr⟩ := g.some_gate
  obtain ⟨a,b,_,_,h'⟩ := f root hr
  exact ⟨a++b,h'⟩

/-- Local geometry of the two outside leaves and F. -/
structure TipData (E : V → V → Prop) (xs : List V) (c i j : V) : Prop where
  nd : xs.Nodup
  bd : ThreeBound E (fun x => x ∈ xs) c
  ci : c ≠ i
  cj : c ≠ j
  ij : i ≠ j
  hi : E c i
  hj : E c j
  out : c ∉ xs ∧ i ∉ xs ∧ j ∉ xs
  see : ∀ x ∈ xs, E i x ∨ E j x

theorem flexible_marked [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    (d : TipData E xs c i j) :
    ∃ r, (r = i ∨ r = j) ∧ MarkedCover E (Outside xs c i j) c r := by
  obtain ⟨a,m,r,hr,ah,ml,ho⟩ :=
    flexible_outer sym d.nd d.bd d.ci d.cj d.ij d.hi d.hj d.out d.see
  exact ⟨r,hr,a,[r],m,ah,rfl,ml,ho⟩

theorem flexible_middle_selected [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote) :
    ∃ r y, (r = i ∨ r = j) ∧ Outside xs c i j y ∧
      ∀ root ∈ gate, ∃ a b : List V, a.getLast? = some y ∧ b.head? = some root ∧
        SpanningEnds E (PlusGate (Outside xs c i j) gate remote) c r (a ++ b) := by
  obtain ⟨r,hr,ho⟩ := flexible_marked g.sym d
  obtain ⟨y,hy,h⟩ := fill_marked_selected g ho
  exact ⟨r,y,hr,hy,h⟩

theorem flexible_middle [DecidableEq V] (d : TipData E xs c i j)
    (g : GatewayData E (Outside xs c i j) gate remote) :
    ∃ r l, (r = i ∨ r = j) ∧
      SpanningEnds E (PlusGate (Outside xs c i j) gate remote) c r l := by
  obtain ⟨r,hr,ho⟩ := flexible_marked g.sym d
  obtain ⟨l,h⟩ := fill_marked g ho
  exact ⟨r,l,hr,h⟩

#print axioms fill_marked_selected
#print axioms flexible_middle_selected
#print axioms flexible_middle
end Wow199.Splice

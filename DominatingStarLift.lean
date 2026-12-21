import DominatingStarLocal
import DominatingStarBridge

namespace Wow199.Zero
open Wow199.ZeroBridge
variable {V : Type}

/-- An embedding of the finite encoding into the ambient simple graph. -/
structure Realizes (E : V → V → Prop) (g : List Nat) (f : Nat → V) : Prop where
  inj : ∀ i j, i < g.length → j < g.length → f i = f j → i = j
  edgeIff : ∀ i j, i < g.length → j < g.length → (E (f i) (f j) ↔ adj g i j = true)

private theorem leaves_test_sound {g : List Nat} {z c v : Nat}
    (h : v ∈ (List.range g.length).filter
      (fun v => adj g c v && !(v == z || adj g z v))) :
    v < g.length ∧ adj g c v = true ∧ v ≠ z ∧ adj g z v = false := by
  simp_all

theorem hasRemoteStar_sound {E : V → V → Prop} {g : List Nat} {f : Nat → V}
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i) (h : Realizes E g f)
    (hit : hasRemoteStar g = true) : ∃ c l, IsStar E c l 4 ∧ ¬ Dominates E c l := by
  unfold hasRemoteStar at hit
  obtain ⟨c, hc, hit⟩ := List.any_eq_true.mp hit
  obtain ⟨z, hz, hit⟩ := List.any_eq_true.mp hit
  simp only [List.mem_range] at hc hz
  split at hit
  · contradiction
  rename_i hcz
  have hcz' : c ≠ z ∧ adj g c z = false := by simpa using hcz
  obtain ⟨a, ha, hit⟩ := List.any_eq_true.mp hit
  obtain ⟨b, hb, hit⟩ := List.any_eq_true.mp hit
  obtain ⟨x, hx, hit⟩ := List.any_eq_true.mp hit
  obtain ⟨y, hy, hit⟩ := List.any_eq_true.mp hit
  have aa := leaves_test_sound ha
  have bb := leaves_test_sound hb
  have xx := leaves_test_sound hx
  have yy := leaves_test_sound hy
  have hn : (a < b ∧ b < x ∧ x < y) ∧
      adj g a b = false ∧ adj g a x = false ∧ adj g a y = false ∧
      adj g b x = false ∧ adj g b y = false ∧ adj g x y = false := by
    simpa only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.not_eq_true',
      decide_eq_true_eq, Bool.or_eq_false_iff, and_assoc] using hit
  obtain ⟨hab0,hbx0,hxy0⟩ := hn.1
  have hab : f a ≠ f b := fun e => by have := h.inj a b aa.1 bb.1 e; omega
  have hax : f a ≠ f x := fun e => by have := h.inj a x aa.1 xx.1 e; omega
  have hay : f a ≠ f y := fun e => by have := h.inj a y aa.1 yy.1 e; omega
  have hbx : f b ≠ f x := fun e => by have := h.inj b x bb.1 xx.1 e; omega
  have hby : f b ≠ f y := fun e => by have := h.inj b y bb.1 yy.1 e; omega
  have hxy : f x ≠ f y := fun e => by have := h.inj x y xx.1 yy.1 e; omega
  have hMiss {i j} (hi : i < g.length) (hj : j < g.length) (hm : adj g i j = false) :
      ¬ E (f i) (f j) := fun e => by
    have t := (h.edgeIff i j hi hj).mp e
    simp [hm] at t
  have ab := hMiss aa.1 bb.1 hn.2.1
  have ax := hMiss aa.1 xx.1 hn.2.2.1
  have ay := hMiss aa.1 yy.1 hn.2.2.2.1
  have bx := hMiss bb.1 xx.1 hn.2.2.2.2.1
  have by_ := hMiss bb.1 yy.1 hn.2.2.2.2.2.1
  have xy := hMiss xx.1 yy.1 hn.2.2.2.2.2.2
  refine ⟨f c, [f a, f b, f x, f y], ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp [List.nodup_cons, hab, hax, hay, hbx, hby, hxy]
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact irr _ | assumption | exact fun e => ab (sym _ _ e) | exact fun e => ax (sym _ _ e) | exact fun e => ay (sym _ _ e) | exact fun e => bx (sym _ _ e) | exact fun e => by_ (sym _ _ e) | exact fun e => xy (sym _ _ e)
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (h.edgeIff c a hc aa.1).mpr aa.2.1
    · exact (h.edgeIff c b hc bb.1).mpr bb.2.1
    · exact (h.edgeIff c x hc xx.1).mpr xx.2.1
    · exact (h.edgeIff c y hc yy.1).mpr yy.2.1
  · intro hd
    rcases hd (f z) with r | r | r | ⟨v,hv,hvz⟩
    · exact hcz'.1 ((h.inj z c hz hc r).symm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at r
      rcases r with r | r | r | r
      · exact aa.2.2.1 (h.inj z a hz aa.1 r).symm
      · exact bb.2.2.1 (h.inj z b hz bb.1 r).symm
      · exact xx.2.2.1 (h.inj z x hz xx.1 r).symm
      · exact yy.2.2.1 (h.inj z y hz yy.1 r).symm
    · exact hMiss hc hz hcz'.2 r
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hMiss hz aa.1 aa.2.2.2 (sym _ _ hvz)
      · exact hMiss hz bb.1 bb.2.2.2 (sym _ _ hvz)
      · exact hMiss hz xx.1 xx.2.2.2 (sym _ _ hvz)
      · exact hMiss hz yy.1 yy.2.2.2 (sym _ _ hvz)

#print axioms hasRemoteStar_sound
end Wow199.Zero

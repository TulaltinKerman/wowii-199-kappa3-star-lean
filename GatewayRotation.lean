import PairHost
import CycleCoverRotation

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop} {P : V → Prop}

theorem common_three_misses_force_edge {c a b : V} {leaves : List V}
    (bd : NeighborhoodBound E c) (n : leaves.length = 3)
    (nd : leaves.Nodup) (ind : leaves.Pairwise fun x y => ¬ E x y)
    (ab : a ≠ b) (an : a ∉ leaves) (bn : b ∉ leaves)
    (ca : E c a) (cb : E c b) (cl : ∀ x ∈ leaves, E c x)
    (ma : ∀ x ∈ leaves, ¬ E a x) (mb : ∀ x ∈ leaves, ¬ E b x) : E a b := by
  by_cases h : E a b
  · exact h
  · have nodup : (a::b::leaves).Nodup := List.nodup_cons.mpr
      ⟨by simp [ab,an],List.nodup_cons.mpr ⟨bn,nd⟩⟩
    have independent : (a::b::leaves).Pairwise (fun x y => ¬ E x y) := by
      refine .cons ?_ (.cons mb ind)
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h
      · exact ma x hx
    have bound := bd _ nodup independent (by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact ca
      · exact cb
      · exact cl x hx)
    simp [n] at bound

/-- The cycle-rotation fallback used when both ends of the gateway's
cover piece miss the same three leaves. -/
theorem expose_gateway_by_three_misses [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    {ps : List (List V)} (min : MinimumCover E P ps)
    {p : List V} (hp : p ∈ ps) {t a b c : V} (ht : t ∈ p) (at' : a ≠ t)
    (ha : p.head? = some a) (hb : p.getLast? = some b)
    {leaves : List V} (bd : NeighborhoodBound E c) (n : leaves.length = 3)
    (nd : leaves.Nodup) (ind : leaves.Pairwise fun x y => ¬ E x y)
    (an : a ∉ leaves) (bn : b ∉ leaves)
    (ca : E c a) (cb : E c b) (cl : ∀ x ∈ leaves, E c x)
    (ma : ∀ x ∈ leaves, ¬ E a x) (mb : ∀ x ∈ leaves, ¬ E b x) :
    ∃ q, q.head? = some t ∧ q.Perm p ∧ MinimumCover E P (q :: ps.erase p) := by
  have ab : a ≠ b := by
    intro eq
    subst b
    cases p with
    | nil => contradiction
    | cons x xs =>
      have xa : x = a := Option.some.inj ha
      subst x
      cases xs with
      | nil => exact at' ((List.mem_singleton.mp ht).symm)
      | cons y ys =>
        have nd' := (List.nodup_cons.mp (min.1.paths _ hp).1).1
        change a ∉ y::ys at nd'
        have h : (y::ys).getLast? = some a := hb
        exact nd' (List.mem_of_getLast? h)
  have edge := common_three_misses_force_edge bd n nd ind ab an bn ca cb cl ma mb
  apply minimum_cover_expose_on_cycle min hp _ ht
  intro x y hx hy
  have ex := Option.some.inj (hx.symm.trans hb)
  have ey := Option.some.inj (hy.symm.trans ha)
  subst x; subst y
  exact sym edge

#print axioms expose_gateway_by_three_misses
end Wow199.Splice

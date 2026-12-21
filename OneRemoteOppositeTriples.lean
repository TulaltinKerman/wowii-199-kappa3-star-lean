import Lean
namespace Wow199.OneRemote
variable {V : Type}

/-- If the opposite type is present, three pairwise nonadjacent vertices of
the first type cannot each miss a gateway. Their contact rows are determined
by just the one bit indicating adjacency to the fixed opposite vertex. -/
theorem no_independent_triple_of_opposite_type
    {B : V → V → Bool} {gateway : V → Prop} {x y z w : V}
    (xy : B x y = false) (xz : B x z = false) (yz : B y z = false)
    (mx : ∃ p, gateway p ∧ B x p = false)
    (my : ∃ p, gateway p ∧ B y p = false)
    (shared : ∀ u ∈ ([x,y,z] : List V), ∀ v ∈ ([x,y,z] : List V),
      ∀ p, gateway p → B u p = false → B v p = false → B u v = true ∨ u = v)
    (dxy : x ≠ y) (dxz : x ≠ z) (dyz : y ≠ z)
    (rule : ∀ u ∈ ([x,y,z] : List V), ∀ p, gateway p →
       B u w = (B u p == B w p)) :
    False := by
  have exclude {u v : V} (hu : u ∈ [x,y,z]) (hv : v ∈ [x,y,z])
      (miss : ∃ p, gateway p ∧ B u p = false) (ne : u ≠ v)
      (uv : B u v = false) (eq : B u w = B v w) : False := by
    obtain ⟨p,hp,hm⟩ := miss
    have br := (rule u hu p hp).symm.trans (eq.trans (rule v hv p hp))
    rw [hm] at br
    have missV : B v p = false := by
      cases hbit : B v p
      · rfl
      · exfalso
        cases hwall : B w p <;> rw [hbit,hwall] at br <;> contradiction
    rcases shared u hu v hv p hp hm missV with ht | id
    · rw [uv] at ht
      contradiction
    · exact ne id
  cases hx : B x w <;> cases hy : B y w <;> cases hz : B z w
  all_goals first
    | exact exclude (by simp) (by simp) mx dxy xy (hx.trans hy.symm)
    | exact exclude (by simp) (by simp) mx dxz xz (hx.trans hz.symm)
    | exact exclude (by simp) (by simp) my dyz yz (hy.trans hz.symm)

#print axioms no_independent_triple_of_opposite_type
end Wow199.OneRemote

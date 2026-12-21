import DominatingStarHostCounts
namespace Wow199.ZeroMask
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type}

theorem bare_center_cap {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (dom : ∀ v l, IsStar (fun x y => B x y = true) v l 4 →
      Dominates (fun x y => B x y = true) v l)
    (c i : V) (ic : B i c = true) (D : List V) (hlen : D.length = 4)
    (hnd : (c::D).Nodup) (hind : Independent (fun x y => B x y = true) (c::D)) :
    (D.filter (B i)).length ≤ 2 := by
  have bound := independent_five_neighbor_bound (fun x y => B x y = true)
    (noFive_of_sixTreeFree free sym loop) dom (c::D) (by simp [hlen]) hnd hind i
  simpa [ic] using (show (D.filter (B i)).length ≤ 2 by
    have t : ((c::D).filter (B i)).length ≤ 3 := by simpa using bound
    simp [ic] at t
    omega)

theorem bare_no_center_cap {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (dom : ∀ v l, IsStar (fun x y => B x y = true) v l 4 →
      Dominates (fun x y => B x y = true) v l)
    (c i : V) (ic : B i c = true) (D : List V) (hlen : D.length = 5)
    (hnd : D.Nodup) (hind : Independent (fun x y => B x y = true) D)
    (hc : c ∉ D) (far : ∀ z ∈ D, B c z = false) :
    (D.filter (B i)).length ≤ 2 := by
  let L := D.filter (B i)
  have hsub : List.Sublist L D := List.filter_sublist
  have hmem : ∀ a ∈ L, B i a = true := fun a ha => (List.mem_filter.mp ha).2
  have bound : L.length ≤ 3 := by
    simpa using independent_five_neighbor_bound (fun x y => B x y = true)
      (noFive_of_sixTreeFree free sym loop) dom D hlen hnd hind i
  change L.length ≤ 2
  by_cases h : L.length ≤ 2
  · exact h
  exfalso
  have h3 : L.length = 3 := by omega
  have star : IsStar (fun x y => B x y = true) i (c::L) 4 := by
    refine ⟨by simp [h3],List.nodup_cons.mpr ⟨fun e => hc (hsub.subset e),hnd.sublist hsub⟩,?_,?_⟩
    · intro x hx y hy
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        rcases List.mem_cons.mp hy with hy | hy
        · subst y; simp [loop]
        · exact fun e => by
            change B c y = true at e
            rw [far y (hsub.subset hy)] at e
            contradiction
      · rcases List.mem_cons.mp hy with hy | hy
        · subst y
          intro e
          change B x c = true at e
          rw [sym x c,far x (hsub.subset hx)] at e
          contradiction
        · exact hind x (hsub.subset hx) y (hsub.subset hy)

    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ic
      · exact hmem z hz
  have hz : ∃ z ∈ D, B i z = false := by
    by_cases hx : ∃ z ∈ D, B i z = false
    · exact hx
    · have he : L = D := by
        apply List.filter_eq_self.mpr
        intro z hz
        cases ee : B i z
        · exact False.elim (hx ⟨z,hz,ee⟩)
        · trivial
      have hl := congrArg List.length he
      omega
  obtain ⟨z,hz,hiz⟩ := hz
  have Lne : L ≠ [] := fun e => by simp [e] at h3
  have znoti : z ≠ i := by
    intro eq
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<L.length)
    have e := hmem x hx
    have e' := hind z hz x (hsub.subset hx)
    exact e' (eq ▸ e)
  rcases dom i (c::L) star z with eq | hz' | hi' | ⟨x,hx,he⟩
  · exact znoti eq
  · rcases List.mem_cons.mp hz' with eq | hzL
    · exact hc (eq ▸ hz)
    · have e := hmem z hzL
      simp [hiz] at e
  · simp [hiz] at hi'
  · rcases List.mem_cons.mp hx with rfl | hx
    · have e := far z hz
      simp [e] at he
    · exact hind x (hsub.subset hx) z hz he

#print axioms bare_center_cap
#print axioms bare_no_center_cap
end Wow199.ZeroMask

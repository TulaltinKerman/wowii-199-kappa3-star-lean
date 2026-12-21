import LongestDetour

namespace Wow199.K14

theorem flood_sound {adj : Nat → Nat → Bool}
    (sym : ∀ u v, adj u v = adj v u)
    {s : List Nat} {root : Nat} (fuel : Nat) {init : List Nat}
    (h0 : ∀ x ∈ init, RestrictedReach adj (fun a => a ∈ s) root x) :
    ∀ x ∈ flood adj s fuel init, RestrictedReach adj (fun a => a ∈ s) root x := by
  induction fuel generalizing init with
  | zero => exact h0
  | succ n ih =>
    apply ih
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨xs,hx⟩ := hx
    rcases Bool.or_eq_true_iff.mp hx with old | new
    · exact h0 x (List.contains_iff_mem.mp old)
    · obtain ⟨y,hy,ey⟩ := List.any_eq_true.mp new
      exact .step (h0 y hy) xs ((sym y x).trans ey)

theorem flood_sublist {adj : Nat → Nat → Bool} {s init : List Nat}
    (fuel : Nat) (base : List.Sublist init s) : List.Sublist (flood adj s fuel init) s := by
  induction fuel generalizing init with
  | zero => exact base
  | succ n ih =>
    exact ih List.filter_sublist

theorem treeOn_sound_of_six {adj : Nat → Nat → Bool} {s : List Nat}
    (sym : ∀ u v, adj u v = adj v u) (h6 : s.length = 6)
    (tree : treeOn adj s = true) :
    countEdges adj s = 5 ∧
      ∀ x ∈ s, ∀ y ∈ s, RestrictedReach adj (fun a => a ∈ s) x y := by
  have hne : s ≠ [] := fun e => by simp [e] at h6
  have hh : s.head! ∈ s := by
    cases s with
    | nil => contradiction
    | cons x xs => change x ∈ x::xs; simp
  have both := Bool.and_eq_true_iff.mp tree
  have hE : countEdges adj s = 5 := beq_iff_eq.mp both.1
  have hL : (flood adj s 5 [s.head!]).length = s.length := (beq_iff_eq.mp both.2).trans h6.symm
  have hs : List.Sublist [s.head!] s := List.singleton_sublist.mpr hh
  have eq := (flood_sublist 5 hs).eq_of_length hL
  have path : ∀ y ∈ s, RestrictedReach adj (fun a => a ∈ s) s.head! y := by
    intro y hy
    apply flood_sound sym 5 (init := [s.head!]) ?_ y (eq.symm ▸ hy)
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact .refl _ hh
  exact ⟨hE,fun x hx y hy =>
    Wow199.Splice.restricted_trans (Wow199.Splice.restricted_rev sym (path x hx)) (path y hy)⟩

#print axioms treeOn_sound_of_six
end Wow199.K14

import DominatingStarStep

namespace Wow199.OneRemote
open Wow199.Zero

/-- A particular six-label obstruction in a local induced configuration. -/
structure Certificate (rows labels : List Nat) : Prop where
  len : labels.length = 6
  distinct : labels.Nodup
  bounds : ∀ i ∈ labels, i < (roll rows).length
  tree : treeOn (roll rows) labels = true

/-- The external generator only selects witnesses; Lean rechecks every tree
and transfers each verified witness to the host through its induced embedding. -/
theorem no_realization_of_certificate {V : Type} {B : V → V → Bool}
    {f : Nat → V} {rows labels : List Nat}
    (hfree : Wow199.K14.SixTreeFree B) (cert : Certificate rows labels) :
    ¬ Realizes (fun x y => B x y = true) (roll rows) f := by
  intro hr
  have nd : (labels.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact cert.distinct.imp_of_mem (fun hi hj hne eq =>
      hne (hr.inj _ _ (cert.bounds _ hi) (cert.bounds _ hj) eq))
  have nonempty : labels ≠ [] := by
    intro h
    have hh := cert.len
    simp [h] at hh
  have eq := Wow199.K14.treeOn_congr (fun i j => B (f i) (f j))
    (adj (roll rows)) labels nonempty (fun i hi j hj =>
      Bool.eq_iff_iff.mpr (hr.edgeIff i j (cert.bounds i hi) (cert.bounds j hj)))
  have free := hfree f labels cert.len nd
  rw [eq, ← local_treeOn_eq, cert.tree] at free
  contradiction

end Wow199.OneRemote

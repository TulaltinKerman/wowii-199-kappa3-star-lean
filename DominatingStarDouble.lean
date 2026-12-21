import K14GraphBridge

namespace Wow199.ZeroMask
open Wow199.K14

/-- Centers 0,1; labels 2–5 are independent pendants split at label 2+k. -/
def doubleEdge (k i j : Nat) : Bool :=
  let s := min i j
  let t := max i j
  (s == 0 && t == 1) ||
  (s == 0 && 2 ≤ t && t < 2+k) ||
  (s == 1 && 2+k ≤ t && t < 6)

theorem double_trees : (List.range 5).all (fun k =>
    treeOn (doubleEdge k) [0,1,2,3,4,5]) = true := by decide +kernel

theorem doubleStar_forbidden {V : Type} {B : V → V → Bool} (hfree : SixTreeFree B)
    (f : Nat → V) (hf : ∀ i j, i < 6 → j < 6 → f i = f j → i = j)
    (k : Nat) (hk : k ≤ 4)
    (edges : ∀ i j, i < 6 → j < 6 → B (f i) (f j) = doubleEdge k i j) : False := by
  let s := [0,1,2,3,4,5]
  have hbound : ∀ i ∈ s, i < 6 := by decide
  have hnd : s.Nodup := by decide
  have hmap : (s.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hnd.imp_of_mem (fun hi hj hn he => hn (hf _ _ (hbound _ hi) (hbound _ hj) he))
  have hh := hfree f s (by decide) hmap
  have hc := treeOn_congr (fun i j => B (f i) (f j)) (doubleEdge k) s
    (by decide) (fun i hi j hj => edges i j (hbound i hi) (hbound j hj))
  rw [hc] at hh
  have ht := List.all_eq_true.mp double_trees k (List.mem_range.mpr (by omega))
  change treeOn (doubleEdge k) s = true at ht
  simp [hh] at ht

#print axioms doubleStar_forbidden
end Wow199.ZeroMask

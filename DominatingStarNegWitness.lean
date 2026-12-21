import DominatingStarNeg
import DominatingStarStep
namespace Wow199.ZeroMask
open Wow199.Zero

def pairAllowed (a b : Nat) : Bool :=
  !(lastSix 6).any (treeOn (roll [a,b]))

def pairCheck (a : Nat) : Bool :=
  negativeMasks.all (fun b => !pairAllowed a b || compatible a b)

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem pair_checks : negativeMasks.all pairCheck = true := by decide +kernel

theorem compatible_of_no_tree (a b : Nat) (ha : a ∈ negativeMasks) (hb : b ∈ negativeMasks)
    (hf : pairAllowed a b = true) : compatible a b = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pair_checks a ha) b hb
  simpa [hf] using h

theorem compatible_of_realization {V : Type} {B : V → V → Bool} {f : Nat → V}
    {a b : Nat} (ha : a ∈ negativeMasks) (hb : b ∈ negativeMasks)
    (hfree : Wow199.K14.SixTreeFree B)
    (hr : Realizes (fun x y => B x y = true) (roll [a,b]) f) :
    compatible a b = true := by
  apply compatible_of_no_tree a b ha hb
  have hlen : 6+1 = (roll [a,b]).length := by simp [length_roll]
  have h := no_tree_in_lastSix hfree hr hlen
  simp [pairAllowed, h]

def negativeAllowed (a : Nat) : Bool :=
  !(lastSix 5).any (treeOn (roll [a]))

theorem negative_rows : (List.range 16).all (fun a =>
    !(negativeAllowed a) || a == 0 || negativeMasks.contains a) = true := by decide +kernel

theorem negative_mask_of_realization {V : Type} {B : V → V → Bool} {f : Nat → V}
    {a : Nat} (ha : a < 16) (hn : a ≠ 0)
    (hfree : Wow199.K14.SixTreeFree B)
    (hr : Realizes (fun x y => B x y = true) (roll [a]) f) :
    a ∈ negativeMasks := by
  have hlen : 5+1 = (roll [a]).length := by simp [length_roll]
  have h := no_tree_in_lastSix hfree hr hlen
  have hv := List.all_eq_true.mp negative_rows a (List.mem_range.mpr ha)
  simpa [negativeAllowed,h,hn] using hv

#print axioms negative_mask_of_realization
#print axioms compatible_of_realization
end Wow199.ZeroMask

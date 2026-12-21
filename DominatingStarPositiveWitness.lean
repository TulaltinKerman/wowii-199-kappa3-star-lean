import DominatingStarNeg
import DominatingStarStep
namespace Wow199.ZeroMask
open Wow199.Zero

def legalPos (a p : Nat) : Bool :=
  !((lastSix 7).any (treeOn (roll [a,15-a,16+p])))

def checkedPos (a : Nat) : Bool :=
  (List.range 16).all (fun p =>
    !legalPos a p || (p == a || p == 15-a || p == 15))

def fullAllowed (a t : Nat) : Bool :=
  !((lastSix 7).any (treeOn (roll [a,16+a,t])))

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem positive_rows : pairs.all checkedPos = true := by decide +kernel
theorem full_rows : pairs.all (fun a =>
    !fullAllowed a 15 && !fullAllowed a 31) = true := by decide +kernel

theorem pos_mask_of_realization {V : Type} {B : V → V → Bool} {f : Nat → V}
    {a p : Nat} (ha : a ∈ pairs) (hp : p < 16)
    (hfree : Wow199.K14.SixTreeFree B)
    (hr : Realizes (fun x y => B x y = true) (roll [a,15-a,16+p]) f) :
    p = a ∨ p = 15-a ∨ p = 15 := by
  have hlen : 7+1 = (roll [a,15-a,16+p]).length := by simp [length_roll]
  have h := no_tree_in_lastSix hfree hr hlen
  have v := List.all_eq_true.mp (List.all_eq_true.mp positive_rows a ha) p
    (List.mem_range.mpr hp)
  simpa [legalPos,h,Bool.or_eq_true_iff,or_assoc] using v

theorem no_full_of_realization {V : Type} {B : V → V → Bool} {f : Nat → V}
    {a t : Nat} (ha : a ∈ pairs) (ht : t = 15 ∨ t = 31)
    (hfree : Wow199.K14.SixTreeFree B)
    (hr : Realizes (fun x y => B x y = true) (roll [a,16+a,t]) f) : False := by
  have hlen : 7+1 = (roll [a,16+a,t]).length := by simp [length_roll]
  have h := no_tree_in_lastSix hfree hr hlen
  have hx : fullAllowed a t = true := by simp [fullAllowed,h]
  have hbad := Bool.and_eq_true_iff.mp (List.all_eq_true.mp full_rows a ha)
  rcases ht with rfl | rfl
  · simp [hx] at hbad
  · simp [hx] at hbad

#print axioms pos_mask_of_realization
#print axioms no_full_of_realization
end Wow199.ZeroMask

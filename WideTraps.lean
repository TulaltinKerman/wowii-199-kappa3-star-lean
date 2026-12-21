import WideHost
import DominatingStarNegWitness
namespace Wow199.Splice
open Wow199.Zero Wow199.ZeroMask Wow199.K14

def gateRows : List Nat := [7,11,13,14,19,21,22,23,25,26,27,28,29,30]
private def a9 : List (List Nat) := [[8,7,6,5,1,0],[8,7,6,5,3,2],[8,7,6,5,2,0],[8,7,6,5,3,1],[8,7,6,5,3,0],[8,7,6,5,2,1],[8,7,5,2,1,0],[8,7,6,2,1,0],[8,7,5,3,1,0],[8,7,6,3,1,0],[8,7,5,3,2,0],[8,7,6,3,2,0],[8,7,5,3,2,1],[8,7,6,3,2,1]]
private def a8 : List (List Nat) := [[7,6,3,2,1,0],[7,6,5,2,1,0]]
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem sub9 : a9 ⊆ lastSix 8 := by
  intro t ht
  simp only [a9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem sub8 : a8 ⊆ lastSix 7 := by
  intro t ht
  simp only [a8,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> decide +kernel

private theorem gateway_table : pairs.all (fun a =>
    gateRows.all (fun p => p == a+16 || p == 31-a ||
      (List.range 4).all (fun d => a9.any (treeOn (roll [a,15-a,0,p+128+32*d]))))) = true := by
  decide +kernel

private theorem shared_table : pairs.all (fun a =>
    (List.range 2).all (fun d => a8.any (treeOn (roll [0,a+48,63-a+64*d])))) = true := by
  decide +kernel

theorem forced_gate_row {V : Type} {B : V → V → Bool} {f : Nat → V} (free : SixTreeFree B)
    {a p d : Nat} (ha : a ∈ pairs) (hp : p ∈ gateRows) (hd : d < 4)
    (h : Realizes (fun x y => B x y = true) (roll [a,15-a,0,p+128+32*d]) f) :
    p = a+16 ∨ p = 31-a := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp gateway_table a ha) p hp
  rcases Bool.or_eq_true_iff.mp test with ok|bad
  · simpa using ok
  have yes := List.all_eq_true.mp bad d (List.mem_range.mpr hd)
  obtain ⟨w,hw,tree⟩ := List.any_eq_true.mp yes
  have no := no_tree_in_lastSix free h (show 8+1 = (roll [a,15-a,0,p+128+32*d]).length by simp [length_roll])
  exact False.elim (Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr ⟨w,sub9 hw,tree⟩)))

theorem shared_pairs_impossible {V : Type} {B : V → V → Bool} {f : Nat → V} (free : SixTreeFree B)
    {a d : Nat} (ha : a ∈ pairs) (hd : d < 2)
    (h : Realizes (fun x y => B x y = true) (roll [0,a+48,63-a+64*d]) f) : False := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp shared_table a ha) d (List.mem_range.mpr hd)
  obtain ⟨w,hw,tree⟩ := List.any_eq_true.mp yes
  have no := no_tree_in_lastSix free h (show 7+1 = (roll [0,a+48,63-a+64*d]).length by simp [length_roll])
  exact Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr ⟨w,sub8 hw,tree⟩))

theorem few_negatives_table : gen 3 5 = [] := by decide +kernel
#print axioms forced_gate_row
#print axioms shared_pairs_impossible
#print axioms few_negatives_table
end Wow199.Splice

import Lean
namespace Wow199.LocalBits

/-- A Boolean adjacency row, with the first list entry as the low bit. -/
def rowOf : List Bool → Nat
  | [] => 0
  | h::t => 2 * rowOf t + (if h then 1 else 0)

theorem rowOf_bound (bs : List Bool) : rowOf bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons h t ih =>
    simp only [List.length_cons, Nat.pow_succ, rowOf]
    cases h <;> simp_all <;> omega

theorem rowOf_testBit (bs : List Bool) (i : Nat) :
    (rowOf bs).testBit i = bs[i]?.getD false := by
  induction bs generalizing i with
  | nil => simp [rowOf]
  | cons h t ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases h <;> simp [rowOf] <;> omega
    | succ i =>
      simp only [Nat.testBit_succ, List.getElem?_cons_succ, rowOf]
      have q : (2*rowOf t + (if h then 1 else 0))/2 = rowOf t := by
        cases h <;> simp <;> omega
      rw [q, ih]

#print axioms rowOf_testBit
end Wow199.LocalBits

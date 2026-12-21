import Lean

namespace Wow199.ZeroMask

def mask4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) +
  (if b2 then 4 else 0) + (if b3 then 8 else 0)

def mask5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  mask4 b0 b1 b2 b3 + (if b4 then 16 else 0)

theorem mask4_bits (b0 b1 b2 b3 : Bool) (i : Nat) (hi : i < 4) :
    (mask4 b0 b1 b2 b3).testBit i = [b0,b1,b2,b3][i] := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem mask5_bits (b0 b1 b2 b3 b4 : Bool) (i : Nat) (hi : i < 5) :
    (mask5 b0 b1 b2 b3 b4).testBit i = [b0,b1,b2,b3,b4][i] := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem mask4_bound (b0 b1 b2 b3 : Bool) : mask4 b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem mask5_bound (b0 b1 b2 b3 b4 : Bool) : mask5 b0 b1 b2 b3 b4 < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem mask4_eq_zero (b0 b1 b2 b3 : Bool) :
    mask4 b0 b1 b2 b3 = 0 ↔ b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

#print axioms mask5_bits
#print axioms mask4_eq_zero
end Wow199.ZeroMask

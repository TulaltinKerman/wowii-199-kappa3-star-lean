import Lean

namespace Wow199.Resolution

/-- Bit 2*i of a cube fixes variable i to false. Bit 2*i+1 fixes it to true.
An inconsistent cube is never matched. -/
def Matches (v : Nat → Bool) (w : Nat) : Prop :=
  ∀ i : Nat, w.testBit i = true → v (i/2) = decide (i%2 = 1)

def Denied (v : Nat → Bool) (w : Nat) : Prop := ¬ Matches v w

def cut (w i : Nat) := w ^^^ (w &&& (1 <<< i))

def resolve (a b p : Nat) : Nat := cut a (2*p) ||| cut b (2*p+1)

theorem Matches.left {v : Nat → Bool} {a b : Nat} (h : Matches v (a ||| b)) : Matches v a := by
  exact fun i hi => h i (by simp [hi])

theorem Matches.right {v : Nat → Bool} {a b : Nat} (h : Matches v (a ||| b)) : Matches v b := by
  exact fun i hi => h i (by simp [hi])

theorem Matches.lit {v : Nat → Bool} {i : Nat} {x : Bool}
    (h : Matches v (1 <<< (2*i + x.toNat))) : v i = x := by
  have z := h (2*i+x.toNat) (by simp [Nat.shiftLeft_eq])
  cases x
  · simpa [Nat.mul_comm 2] using z
  · change v ((2*i+1)/2) = decide ((2*i+1)%2 = 1) at z
    rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at z
    exact z

theorem Matches.sub {v : Nat → Bool} {a b : Nat}
    (e : a &&& b = a) (h : Matches v b) : Matches v a := by
  intro i hi
  apply h
  have q := congrArg (fun n : Nat => n.testBit i) e
  simpa [hi] using q

private theorem restore {v : Nat → Bool} {w p : Nat} (h : Matches v (cut w p))
    (z : v (p/2) = decide (p%2 = 1)) : Matches v w := by
  intro i hi
  by_cases eq : p = i
  · exact eq ▸ z
  · apply h
    simp [cut,Nat.shiftLeft_eq,hi,eq]

theorem step (v : Nat → Bool) (a b p : Nat) (ha : Denied v a) (hb : Denied v b) :
    Denied v (resolve a b p) := by
  intro h
  unfold resolve at h
  cases hx : v p with
  | false => exact ha (restore h.left (by simpa [Nat.mul_comm 2] using hx))
  | true => exact hb (restore h.right (by
      rw [show (2*p+1)/2=p by omega,show (2*p+1)%2=1 by omega]; exact hx))

theorem empty (v : Nat → Bool) (h : Denied v 0) : False := by
  apply h
  intro i e
  simp at e

#print axioms step
end Wow199.Resolution

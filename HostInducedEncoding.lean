import HostBitRows
import DominatingStarSelected

namespace Wow199.LocalBits
open Wow199.Zero Wow199.ZeroMask
variable {V : Type}

def hostRow (B : V → V → Bool) (S : List V) (x : V) : Nat :=
  rowOf (S.map (B x))

theorem hostRow_testBit (B : V → V → Bool) (S : List V) (x d : V)
    {i : Nat} (hi : i < S.length) :
    (hostRow B S x).testBit i = B x (lab d S i) := by
  unfold hostRow lab
  rw [rowOf_testBit, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem hostRow_realizes_snoc {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {d x : V} {S : List V} {g : List Nat}
    (hlen : S.length = g.length) (bounded : RowBounded g)
    (real : Realizes (fun u v => B u v = true) g (lab d S)) (fresh : x ∉ S) :
    let g' := add g (hostRow B S x)
    Realizes (fun u v => B u v = true) g' (lab d (S++[x])) ∧
      RowBounded g' ∧ (S++[x]).length = g'.length := by
  dsimp only
  have hrow (i : Nat) (hi : g.length ≤ i) : (hostRow B S x).testBit i = false := by
    apply Nat.testBit_lt_two_pow
    have h0 := rowOf_bound (S.map (B x))
    rw [List.length_map, hlen] at h0
    exact Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) hi)
  refine ⟨realize_snoc sym loop hlen bounded real fresh
      (fun _ hi => (hostRow_testBit _ _ _ _ hi).symm) (hrow _ (Nat.le_refl _)),
      bounded_add _ _ bounded hrow, ?_⟩
  simp [length_add,hlen]

/-- Encode any prescribed list of remaining host vertices, one row at a time. -/
def encodeHost (B : V → V → Bool) (S : List V) (g : List Nat) : List V → List Nat
  | [] => g
  | x::xs => encodeHost B (S++[x]) (add g (hostRow B S x)) xs

theorem encodeHost_realizes {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {d : V} (xs S : List V) (g : List Nat)
    (hlen : S.length = g.length) (bounded : RowBounded g)
    (real : Realizes (fun u v => B u v = true) g (lab d S))
    (nd : (S++xs).Nodup) :
    let g' := encodeHost B S g xs
    Realizes (fun u v => B u v = true) g' (lab d (S++xs)) ∧
      RowBounded g' ∧ (S++xs).length = g'.length := by
  induction xs generalizing S g with
  | nil => simpa [encodeHost] using And.intro real (And.intro bounded hlen)
  | cons x xs ih =>
    have fresh : x ∉ S := by
      intro h
      exact (List.nodup_append.mp nd).2.2 x h x (by simp) rfl
    obtain ⟨nreal,nb,nlen⟩ := hostRow_realizes_snoc sym loop hlen bounded real fresh
    have nd' : ((S++[x])++xs).Nodup := by simpa [List.append_assoc] using nd
    simpa only [encodeHost,List.append_assoc,List.singleton_append] using
      ih (S++[x]) _ nlen nb nreal nd'

#print axioms hostRow_realizes_snoc
#print axioms encodeHost_realizes
end Wow199.LocalBits

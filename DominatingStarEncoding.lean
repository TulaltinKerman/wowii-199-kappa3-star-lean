import DominatingStarLift
import DominatingStarRows
namespace Wow199.Zero
variable {V : Type}

def RowBounded (g : List Nat) : Prop :=
  ∀ i j, i < g.length → g.length ≤ j → adj g i j = false

theorem stars_bounded : RowBounded stars := by
  intro i j hi hj
  have hij : i < 5 ∧ 5 ≤ j := by simpa [stars] using And.intro hi hj
  have hp : 32 ≤ 2 ^ j := by
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) hij.2
  unfold adj
  have hv : (stars[i]?.getD 0) < 32 := by
    have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide
  exact Nat.testBit_lt_two_pow (by omega)

theorem bounded_add (g : List Nat) (r : Nat) (h : RowBounded g)
    (hr : ∀ j, g.length ≤ j → r.testBit j = false) : RowBounded (add g r) := by
  intro i j hi hj
  rw [length_add] at hi hj
  by_cases hi' : i < g.length
  · have hg := h i j hi' (by omega)
    unfold adj at hg ⊢
    rw [get_add_old hi', List.getElem?_eq_getElem hi'] at *
    simp only [Option.getD_some] at *
    split <;> simp_all [bit_eq_two_pow, Nat.testBit_two_pow_of_ne (by omega : g.length ≠ j)]
  · have eq : i = g.length := by omega
    rw [eq, adj_add_lastRow]
    exact hr j (by omega)

theorem realizes_add {E : V → V → Prop} {g : List Nat} {f : Nat → V} {r : Nat}
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (real : Realizes E g f) (bounded : RowBounded g)
    (fresh : ∀ i, i < g.length → f i ≠ f g.length)
    (row : ∀ i, i < g.length → (E (f g.length) (f i) ↔ r.testBit i = true))
    (hdiag : r.testBit g.length = false) :
    Realizes E (add g r) f := by
  constructor
  · intro i j hi hj he
    rw [length_add] at hi hj
    by_cases hi' : i < g.length
    · by_cases hj' : j < g.length
      · exact real.inj i j hi' hj' he
      · have eq : j = g.length := by omega
        exact False.elim (fresh i hi' (eq ▸ he))
    · have eq : i = g.length := by omega
      by_cases hj' : j < g.length
      · exact False.elim (fresh j hj' (eq ▸ he.symm))
      · omega
  · intro i j hi hj
    rw [length_add] at hi hj
    by_cases hi' : i < g.length
    · by_cases hj' : j < g.length
      · rw [adj_add_old hi' hj']
        exact real.edgeIff i j hi' hj'
      · have eq : j = g.length := by omega
        subst j
        rw [adj_add_lastCol hi' (bounded i g.length hi' (by omega))]
        exact ⟨fun e => (row i hi').mp (sym _ _ e),
               fun e => sym _ _ ((row i hi').mpr e)⟩
    · have eq : i = g.length := by omega
      subst i
      rw [adj_add_lastRow]
      by_cases hj' : j < g.length
      · exact row j hj'
      · have eq : j = g.length := by omega
        subst j
        simp [hdiag, irr]

#print axioms bounded_add
#print axioms realizes_add
end Wow199.Zero

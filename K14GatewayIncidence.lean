import K14GatewayStructure

namespace Wow199.K14

def encodeMask (s : Nat → Bool) : Nat :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) +
    (if s 3 then 8 else 0) + (if s 4 then 16 else 0)

theorem encodeMask_lt (s : Nat → Bool) : encodeMask s < 32 := by
  unfold encodeMask
  split <;> split <;> split <;> split <;> split <;> decide

theorem encodeMask_bit (s : Nat → Bool) (i : Nat) (hi : i < 5) :
    (encodeMask s).testBit i = s i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
    cases h3 : s 3 <;> cases h4 : s 4 <;>
    simp only [encodeMask, h0, h1, h2, h3, h4, Bool.false_eq_true,
      ite_false, ite_true] <;> decide

structure GatewayIncidence {V : Type} (adj : V → V → Bool) (f : Nat → V) : Prop where
  sym : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false
  inj : ∀ i j, gatewayLabel i = true → gatewayLabel j = true → f i = f j → i = j
  spokes : ∀ j, 0 < j → j < 5 → adj (f 0) (f j) = true
  independentLeaves : ∀ i j, 0 < i → i < 5 → 0 < j → j < 5 →
    adj (f i) (f j) = false
  touch : ∃ i, i < 5 ∧ adj (f i) (f 5) = true
  remote : ∀ i, i < 5 → adj (f i) (f 7) = false
  enters : adj (f 5) (f 7) = true

private theorem gateway_incidence_sorted {V : Type} (adj : V → V → Bool)
    (f : Nat → V) (d : GatewayIncidence adj f) (i j : Nat) (hij : i ≤ j)
    (hi : gatewayLabel i = true) (hj : gatewayLabel j = true) :
    adj (f i) (f j) = edge (encodeMask fun i => adj (f i) (f 5)) 0 false i j := by
  have hi' : i < 8 ∧ i ≠ 6 := of_decide_eq_true hi
  have hj' : j < 8 ∧ j ≠ 6 := of_decide_eq_true hj
  have hcase : j < 5 ∨ j = 5 ∨ j = 7 := by
    have := hj'.1
    have := hj'.2
    omega
  unfold edge
  rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
  rcases hcase with h | rfl | rfl
  · have h5 : (j == 5) = false := by simp [show j ≠ 5 by omega]
    have h6 : (j == 6) = false := by simp [show j ≠ 6 by omega]
    have h7 : (j == 7) = false := by simp [show j ≠ 7 by omega]
    have h8 : (j == 8) = false := by simp [show j ≠ 8 by omega]
    simp only [h5, h6, h7, h8, Bool.and_false, Bool.false_and, Bool.or_false]
    by_cases h0 : i = 0
    · subst i
      by_cases h0 : j = 0
      · subst j; simp [d.loopless]
      · have hj1 : 1 ≤ j := by omega
        have hj4 : j ≤ 4 := by omega
        simpa [hj1, hj4] using d.spokes j (by omega) h
    · have hi0 : (i == 0) = false := by simp [h0]
      simp only [hi0, Bool.false_and]
      exact d.independentLeaves i j (by omega) (by omega) (by omega) h
  · by_cases hh : i < 5
    · have hi4 : i ≤ 4 := by omega
      simpa [hi4] using (encodeMask_bit (fun i => adj (f i) (f 5)) i hh).symm
    · have : i = 5 := by omega
      subst i
      simp [d.loopless]
  · have hcase : i < 5 ∨ i = 5 ∨ i = 7 := by
      have := hi'.2
      omega
    rcases hcase with h | rfl | rfl
    · have h5 : (i == 5) = false := by simp [show i ≠ 5 by omega]
      simpa [h5] using d.remote i h
    · simp [d.enters]
    · simp [d.loopless]

theorem gateway_incidence_model {V : Type} (adj : V → V → Bool)
    (f : Nat → V) (d : GatewayIncidence adj f) (i j : Nat)
    (hi : gatewayLabel i = true) (hj : gatewayLabel j = true) :
    adj (f i) (f j) = edge (encodeMask fun i => adj (f i) (f 5)) 0 false i j := by
  by_cases h : i ≤ j
  · exact gateway_incidence_sorted adj f d i j h hi hj
  · rw [d.sym (f i) (f j), gateway_incidence_sorted adj f d j i (by omega) hj hi]
    simp [edge, Nat.min_comm, Nat.max_comm]

/-- Full structural consequence for one gateway, stated directly with the
induced-star incidence in a Boolean graph on any type. -/
theorem gateway_structure {V : Type} (adj : V → V → Bool)
    (hfree : SixTreeFree adj) (f : Nat → V) (d : GatewayIncidence adj f)
    (R : V → Prop) (hdisj : ∀ v, R v → ∀ i, i < 6 → f i ≠ v)
    (hremote : ∀ v, R v → ∀ i, i < 5 → adj (f i) v = false)
    (hu : R (f 7)) :
    (encodeMask fun i => adj (f i) (f 5)) ∈ masks ∧
      (∀ v, R v → (adj (f 5) v = true ↔ RestrictedReach adj R (f 7) v)) ∧
      (∀ v w, RestrictedReach adj R (f 7) v → RestrictedReach adj R (f 7) w →
        v ≠ w → adj v w = true) := by
  let s := fun i => adj (f i) (f 5)
  have hpos : encodeMask s ≠ 0 := by
    intro he
    obtain ⟨i, hi, hs⟩ := d.touch
    have h := encodeMask_bit s i hi
    rw [he] at h
    change (0 : Nat).testBit i = adj (f i) (f 5) at h
    simp [hs] at h
  exact gateway_mask_and_component adj hfree d.sym d.loopless f (encodeMask s)
    (encodeMask_lt s) hpos d.inj (gateway_incidence_model adj f d) R hdisj hremote hu

#print axioms gateway_structure
end Wow199.K14


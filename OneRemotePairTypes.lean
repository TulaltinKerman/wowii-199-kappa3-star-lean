import OneRemoteSingleRows

namespace Wow199.OneRemote
open Wow199.Zero

/-- The two opposite triple-leaf types are adjacent exactly when
their contact bits at the fixed gateway agree. -/
theorem opposite_types_edge_iff_contact_agrees {V : Type} {B : V → V → Bool}
    {f : Nat → V} (a b e : Bool) (hfree : Wow199.K14.SixTreeFree B)
    (emb : Realizes (fun x y => B x y = true)
      (roll [0,51,23 + (if a then 64 else 0),
        27 + (if b then 64 else 0) + (if e then 128 else 0)]) f) :
    e = (a == b) := by
  cases a <;> cases b <;> cases e
  · exact False.elim (no_realization_of_certificate hfree witness_67 emb)
  · rfl
  · rfl
  · exact False.elim (no_realization_of_certificate hfree witness_68 emb)
  · rfl
  · exact False.elim (no_realization_of_certificate hfree witness_69 emb)
  · exact False.elim (no_realization_of_certificate hfree witness_70 emb)
  · rfl

def tripleCounterRows : List Nat := [69, 70, 71, 73, 74, 75, 79, 81, 82, 83, 85, 86, 87, 89, 90, 91, 95]

private theorem gateway_touch_rows_exact :
    legalSingle.filter (fun r => 64 ≤ r) = tripleCounterRows := by decide +kernel

/-- A vertex that sees the gateway must hit the triple represented by
[23,87,87]. Here the final row has no bits at those three vertices. -/
theorem independent_triple_forces_extra_contact {V : Type} {B : V → V → Bool}
    {f : Nat → V} {r : Nat} (hr : r ∈ legalSingle) (hge : 64 ≤ r)
    (hfree : Wow199.K14.SixTreeFree B) :
    ¬ Realizes (fun x y => B x y = true) (roll [0,51,23,87,87,r]) f := by
  have h : r ∈ tripleCounterRows := by
    rw [← gateway_touch_rows_exact]
    exact List.mem_filter.mpr ⟨hr, decide_eq_true hge⟩
  simp only [tripleCounterRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_realization_of_certificate hfree witness_71
  · exact no_realization_of_certificate hfree witness_72
  · exact no_realization_of_certificate hfree witness_73
  · exact no_realization_of_certificate hfree witness_74
  · exact no_realization_of_certificate hfree witness_75
  · exact no_realization_of_certificate hfree witness_76
  · exact no_realization_of_certificate hfree witness_77
  · exact no_realization_of_certificate hfree witness_78
  · exact no_realization_of_certificate hfree witness_79
  · exact no_realization_of_certificate hfree witness_80
  · exact no_realization_of_certificate hfree witness_81
  · exact no_realization_of_certificate hfree witness_82
  · exact no_realization_of_certificate hfree witness_83
  · exact no_realization_of_certificate hfree witness_84
  · exact no_realization_of_certificate hfree witness_85
  · exact no_realization_of_certificate hfree witness_86
  · exact no_realization_of_certificate hfree witness_87

#print axioms opposite_types_edge_iff_contact_agrees
#print axioms independent_triple_forces_extra_contact
end Wow199.OneRemote

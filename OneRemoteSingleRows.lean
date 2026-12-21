import OneRemoteWitnessTable

namespace Wow199.OneRemote
open Wow199.Zero

/-- External vertices meeting the star; bit six records contact with the gateway. -/
def candidateRows : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def rejectedSingle : List Nat := [67, 5, 6, 7, 9, 10, 11, 76, 13, 77, 14, 78, 15, 17, 18, 19, 84, 21, 22, 88, 25, 26, 92, 29, 93, 30, 94, 31]

def legalSingle : List Nat := [3, 12, 20, 23, 24, 27, 28, 69, 70, 71, 73, 74, 75, 79, 81, 82, 83, 85, 86, 87, 89, 90, 91, 95]

private theorem singles_partition :
    candidateRows.all (fun r => rejectedSingle.contains r || legalSingle.contains r) = true := by
  decide +kernel

theorem rejected_single_impossible {V : Type} {B : V → V → Bool} {f : Nat → V}
    {r : Nat} (hr : r ∈ rejectedSingle)
    (hfree : Wow199.K14.SixTreeFree B) :
    ¬ Realizes (fun x y => B x y = true) (roll [0,51,r]) f := by
  simp only [rejectedSingle, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_realization_of_certificate hfree witness_22
  · exact no_realization_of_certificate hfree witness_23
  · exact no_realization_of_certificate hfree witness_24
  · exact no_realization_of_certificate hfree witness_25
  · exact no_realization_of_certificate hfree witness_26
  · exact no_realization_of_certificate hfree witness_27
  · exact no_realization_of_certificate hfree witness_28
  · exact no_realization_of_certificate hfree witness_29
  · exact no_realization_of_certificate hfree witness_30
  · exact no_realization_of_certificate hfree witness_31
  · exact no_realization_of_certificate hfree witness_32
  · exact no_realization_of_certificate hfree witness_33
  · exact no_realization_of_certificate hfree witness_34
  · exact no_realization_of_certificate hfree witness_35
  · exact no_realization_of_certificate hfree witness_36
  · exact no_realization_of_certificate hfree witness_37
  · exact no_realization_of_certificate hfree witness_38
  · exact no_realization_of_certificate hfree witness_39
  · exact no_realization_of_certificate hfree witness_40
  · exact no_realization_of_certificate hfree witness_41
  · exact no_realization_of_certificate hfree witness_42
  · exact no_realization_of_certificate hfree witness_43
  · exact no_realization_of_certificate hfree witness_44
  · exact no_realization_of_certificate hfree witness_45
  · exact no_realization_of_certificate hfree witness_46
  · exact no_realization_of_certificate hfree witness_47
  · exact no_realization_of_certificate hfree witness_48
  · exact no_realization_of_certificate hfree witness_49

theorem allowed_single_row {V : Type} {B : V → V → Bool} {f : Nat → V}
    {r : Nat} (hr : r ∈ candidateRows)
    (hfree : Wow199.K14.SixTreeFree B)
    (emb : Realizes (fun x y => B x y = true) (roll [0,51,r]) f) :
    r ∈ legalSingle := by
  have h := List.all_eq_true.mp singles_partition r hr
  rcases Bool.or_eq_true_iff.mp h with hBad | hGood
  · exact False.elim (rejected_single_impossible (List.contains_iff_mem.mp hBad) hfree emb)
  · exact List.contains_iff_mem.mp hGood

private theorem rows_below_64 :
    legalSingle.filter (fun r => r < 64) = [3, 12, 20, 23, 24, 27, 28] := by decide +kernel

theorem missing_gateway_row {r : Nat} (h : r ∈ legalSingle) (lt : r < 64) :
    r ∈ ([3, 12, 20, 23, 24, 27, 28] : List Nat) := by
  rw [← rows_below_64]
  exact List.mem_filter.mpr ⟨h, decide_eq_true lt⟩

#print axioms allowed_single_row
#print axioms missing_gateway_row
end Wow199.OneRemote

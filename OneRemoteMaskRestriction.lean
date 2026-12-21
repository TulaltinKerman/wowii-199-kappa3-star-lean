import OneRemotePairTypes

namespace Wow199.OneRemote
open Wow199.Zero

theorem nonzero_star_mask_not_singleton {V : Type} {B : V → V → Bool}
    {f : Nat → V} {m : Nat} (free : Wow199.K14.SixTreeFree B)
    (emb : Realizes (fun x y => B x y = true) (roll [m]) f) :
    m ∉ ([1,2,4,8,16] : List Nat) := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact no_realization_of_certificate free witness_00 emb
  · exact no_realization_of_certificate free witness_02 emb
  · exact no_realization_of_certificate free witness_05 emb
  · exact no_realization_of_certificate free witness_09 emb
  · exact no_realization_of_certificate free witness_15 emb

private theorem mask_candidates :
    (List.range 32).all (fun m => m == 0 ||
      ([1,2,4,8,16] : List Nat).contains m ||
      (candidateRows.contains m && candidateRows.contains (m+64))) = true := by
  decide +kernel

/-- The single-gateway mask restriction now follows from the stated contact
conditions, without a separate assumption that the row is in the candidate table. -/
theorem allowed_single_mask {V : Type} {B : V → V → Bool}
    {f g : Nat → V} {m : Nat} (hm : m < 32) (positive : m ≠ 0) (touch : Bool)
    (free : Wow199.K14.SixTreeFree B)
    (starEmb : Realizes (fun x y => B x y = true) (roll [m]) f)
    (gatewayEmb : Realizes (fun x y => B x y = true)
       (roll [0,51,m+(if touch then 64 else 0)]) g) :
    m+(if touch then 64 else 0) ∈ legalSingle := by
  have mask := List.all_eq_true.mp mask_candidates m (List.mem_range.mpr hm)
  have hne := nonzero_star_mask_not_singleton free starEmb
  have hb : (([1,2,4,8,16] : List Nat).contains m) = false := by
    cases h : ([1,2,4,8,16] : List Nat).contains m
    · rfl
    · exact False.elim (hne (List.contains_iff_mem.mp h))
  have hz : (m == 0) = false := by
    cases e : (m == 0)
    · rfl
    · exact False.elim (positive (beq_iff_eq.mp e))
  simp only [hz, hb, Bool.false_or] at mask
  have hp := Bool.and_eq_true_iff.mp mask
  apply allowed_single_row _ free gatewayEmb
  cases touch
  · simpa using List.contains_iff_mem.mp hp.1
  · simpa using List.contains_iff_mem.mp hp.2

#print axioms allowed_single_mask
end Wow199.OneRemote

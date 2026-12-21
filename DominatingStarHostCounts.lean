import DominatingStarDoubleBound
import DominatingStarBridge

namespace Wow199.ZeroMask
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type}

theorem noFive_of_sixTreeFree {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) :
    ∀ c l, ¬ IsStar (fun x y => B x y = true) c l 5 := by
  intro c l star
  obtain ⟨hlen,hnd,hi,adj⟩ := star
  cases l with
  | nil => simp at hlen
  | cons d tail =>
    have hcd : B c d = true := adj d (by simp)
    have hnd' : (c :: d :: (tail ++ [])).Nodup := by
      simp only [List.append_nil, List.nodup_cons] at *
      refine ⟨fun hc => ?_,hnd⟩
      have e := adj c hc
      simp [loop] at e
    have h := double_pendant_bound free sym loop c d hcd tail [] hnd'
      (fun x hx => ⟨adj x (by simp [hx]),Bool.eq_false_iff.mpr (hi d (by simp) x (by simp [hx]))⟩)
      (by simp)
      (fun x hx y hy => Bool.eq_false_iff.mpr (hi x (by simpa using (List.mem_cons_of_mem d (by simpa using hx)))
        y (by simpa using (List.mem_cons_of_mem d (by simpa using hy)))))
    simp at hlen h
    omega

private theorem filter_partition_length (P : List V) (p : V → Bool) :
    (P.filter p).length + (P.filter (fun x => !p x)).length = P.length := by
  induction P with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons,List.length_cons]
    cases p x <;> simp <;> omega

theorem opposite_pendant_count {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (c i : V) (ci : B c i = true) (P D : List V)
    (nd : (P++D).Nodup)
    (indep : ∀ x ∈ P++D, ∀ y ∈ P++D, B x y = false)
    (hc : c ∉ P++D)
    (pNear : ∀ x ∈ P, B c x = true)
    (dFar : ∀ x ∈ D, B c x = false)
    (touch : ∃ u ∈ D, B i u = true) :
    (D.filter (B i)).length + P.length ≤ 3 + (P.filter (B i)).length := by
  let L := P.filter (fun x => ! B i x)
  let R := D.filter (B i)
  have hLR : List.Sublist (L++R) (P++D) := List.filter_sublist.append List.filter_sublist
  have hi : i ∉ P++D := by
    intro hi
    obtain ⟨u,hu,hu'⟩ := touch
    have he := indep i hi u (by simp [hu])
    simp [hu'] at he
  have hci : c ≠ i := by intro eq; subst i; simp [loop] at ci
  have hnd : (c :: i :: (L++R)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_,fun h => hi (hLR.subset h),nd.sublist hLR⟩
    intro h
    cases List.mem_cons.mp h with
    | inl h => exact hci h
    | inr h => exact hc (hLR.subset h)
  have h := double_pendant_bound free sym loop c i ci L R hnd
    (fun x hx => by
      have h := List.mem_filter.mp hx
      exact ⟨pNear x h.1, by simpa using h.2⟩)
    (fun x hx => by
      have h := List.mem_filter.mp hx
      exact ⟨dFar x h.1,h.2⟩)
    (fun x hx y hy => indep x (hLR.subset hx) y (hLR.subset hy))
  have hc' := filter_partition_length P (B i)
  dsimp [L,R] at h
  omega

#print axioms noFive_of_sixTreeFree
#print axioms opposite_pendant_count
end Wow199.ZeroMask

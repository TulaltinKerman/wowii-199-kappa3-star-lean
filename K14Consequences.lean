import K14Certificate

namespace Wow199.K14

theorem partner_check : partnerCheck = true := by decide

theorem partner_properties (a b : Nat) (ha : a ∈ masks) (hb : b ∈ masks) :
    (!nonedgeRule a a) = true ∧ nonedgeRule a b = (b == partner a) := by
  have h := (List.all_eq_true.mp partner_check) a ha
  have hh := Bool.and_eq_true_iff.mp h
  exact ⟨hh.1, beq_iff_eq.mp ((List.all_eq_true.mp hh.2) b hb)⟩

theorem no_three_pairwise_nonadjacent (a b c : Nat)
    (ha : a ∈ masks) (hb : b ∈ masks) (hc : c ∈ masks)
    (hab : allowed a b false = true) (hac : allowed a c false = true)
    (hbc : allowed b c false = true) : False := by
  have hab' : nonedgeRule a b = true := necessary_rule a b false ha hb hab
  have hac' : nonedgeRule a c = true := necessary_rule a c false ha hc hac
  rw [(partner_properties a b ha hb).2] at hab'
  rw [(partner_properties a c ha hc).2] at hac'
  have heq : b = c := (beq_iff_eq.mp hab').trans (beq_iff_eq.mp hac').symm
  subst c
  have hb' : nonedgeRule b b = true := necessary_rule b b false hb hb hbc
  have h := (partner_properties b b hb hb).1
  simp [hb'] at h

theorem terminal_endpoint_bound (xs : List Nat)
    (valid : ∀ a ∈ xs, a ∈ masks)
    (unmergeable : xs.Pairwise (fun a b => allowed a b false = true)) :
    xs.length ≤ 2 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons c xs =>
        have h1 := List.pairwise_cons.mp unmergeable
        have h2 := List.pairwise_cons.mp h1.2
        exact False.elim (no_three_pairwise_nonadjacent a b c
          (valid a (by simp)) (valid b (by simp)) (valid c (by simp))
          (h1.1 b (by simp)) (h1.1 c (by simp)) (h2.1 c (by simp)))

#print axioms terminal_endpoint_bound
#print axioms six_enumerated
#print axioms necessary_rule
#print axioms no_three_pairwise_nonadjacent

end Wow199.K14

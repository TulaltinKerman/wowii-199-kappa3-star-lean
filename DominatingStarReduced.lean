import DominatingStarNeg
namespace Wow199.ZeroMask

/-- The degree constraints from the two-center six-tree obstruction. -/
structure Counts (centerIn : Bool) (D P : List Nat) : Prop where
  size : D.length + P.length + (if centerIn then 1 else 0) = 5
  maxP : P.length ≤ 3
  centerNoP : centerIn = true → P = []
  bareCap : P = [] → ∀ i ∈ leaves, degree D i ≤ 2
  ordinaryCap : ∀ i ∈ leaves, 0 < degree D i → degree D i + degree P i ≤ 3
  oppositeCap : ∀ i ∈ leaves, 0 < degree D i → degree D i + P.length ≤ 3 + degree P i

/-- The two local positive-mask consequences of having complementary negatives. -/
structure PositiveRules (D P : List Nat) : Prop where
  restriction : ∀ a, a ∈ pairs → a ∈ D → 15-a ∈ D → ∀ p ∈ P,
    p = a ∨ p = 15-a ∨ p = 15
  noFullWithPair : ∀ a, a ∈ pairs → a ∈ D → 15-a ∈ D → ∀ p ∈ P,
    (p = a ∨ p = 15-a) → 15 ∉ D ∧ 15 ∉ P

theorem count_neg_le_two {z D P} (h : Counts z D P) :
    ∀ i ∈ leaves, degree D i ≤ 2 := by
  intro i hi
  by_cases h0 : P = []
  · exact h.bareCap h0 i hi
  · have hv : 0 < P.length := List.length_pos_iff.mpr h0
    by_cases hd : 0 < degree D i
    · have h1 := h.ordinaryCap i hi hd
      have h2 := h.oppositeCap i hi hd
      omega
    · omega

private theorem full_degree (P : List Nat) (i : Nat) (hi : i ∈ leaves)
    (allFull : ∀ p ∈ P, p = 15) : degree P i = P.length := by
  unfold degree
  have h : P.filter (fun p => p.testBit i) = P := by
    apply List.filter_eq_self.mpr
    intro p hp
    rw [allFull p hp]
    simp [leaves] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rw [h]

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem deg2_table : (gen 2 3).all (fun l =>
    leaves.all (fun i => degree l i == 2)) = true := by decide +kernel

private theorem deg1_table : (gen 1 2).all (fun l =>
    leaves.all (fun i => degree l i == 1)) = true := by decide +kernel

/-- The compressed hand-proof restrictions force complementary negative
pairs and a three-element positive list supported on the same pairs,
with repetition in the latter. No native computation is used. -/
theorem repeated_pair_forced {z D P} (cnt : Counts z D P) (rules : PositiveRules D P)
    (hmask : ∀ a ∈ D, a ∈ negativeMasks)
    (hpair : D.Pairwise (fun a b => compatible a b = true)) :
    ∃ a, a ∈ pairs ∧ a ∈ D ∧ (15-a) ∈ D ∧
      P.length = 3 ∧ (∀ p ∈ P, p = a ∨ p = 15-a) ∧ ¬ P.Nodup := by
  have hd2 := count_neg_le_two cnt
  have hd3 := negative_at_most_three D hmask hpair hd2
  have hc : z = false := by
    cases z
    · rfl
    · have h := cnt.size
      have h0 := cnt.centerNoP rfl
      simp [h0] at h
      omega
  have hsize := cnt.size
  rw [hc] at hsize
  simp at hsize
  have hmax := cnt.maxP
  have hb2 : 2 ≤ P.length := by omega
  have hb3 : P.length = 3 := by
    by_cases hh : P.length = 3
    · exact hh
    · have hp2 : P.length = 2 := by omega
      have dl3 : D.length = 3 := by omega
      have hform := complementary_pair_and_full D dl3 hmask hpair hd2
      obtain ⟨hfull, hfind⟩ := Bool.and_eq_true_iff.mp hform
      have hf : 15 ∈ D := List.contains_iff_mem.mp hfull
      obtain ⟨a, ha, h⟩ := List.any_eq_true.mp hfind
      obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
      have hA' := List.contains_iff_mem.mp hA
      have hB' := List.contains_iff_mem.mp hB
      have allFull : ∀ p ∈ P, p = 15 := by
        intro p hp
        rcases rules.restriction a ha hA' hB' p hp with e | e | e
        · exact False.elim ((rules.noFullWithPair a ha hA' hB' p hp (Or.inl e)).1 hf)
        · exact False.elim ((rules.noFullWithPair a ha hA' hB' p hp (Or.inr e)).1 hf)
        · exact e
      have he := accepted 2 D hmask hpair hd2
      rw [dl3] at he
      have hdo : degree D 0 = 2 := beq_iff_eq.mp
        (List.all_eq_true.mp (List.all_eq_true.mp deg2_table D he) 0 (by decide))
      have hpo := full_degree P 0 (by decide) allFull
      have h1 := cnt.ordinaryCap 0 (by decide) (by omega)
      omega
  have dl2 : D.length = 2 := by omega
  have hd1 : ∀ i ∈ leaves, degree D i ≤ 1 := by
    intro i hi
    by_cases hd : degree D i > 0
    · have h1 := cnt.ordinaryCap i hi hd
      have h2 := cnt.oppositeCap i hi hd
      omega
    · omega
  have hform := complementary_pair D dl2 hmask hpair hd1
  have he := accepted 1 D hmask hpair hd1
  rw [dl2] at he
  have hdo : degree D 0 = 1 := beq_iff_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp deg1_table D he) 0 (by decide))
  have hpo : degree P 0 ≤ 2 := by
    have h := cnt.ordinaryCap 0 (by decide) (by omega)
    omega
  have two : ∃ a b, D = [a,b] := by
    cases D with
    | nil => simp at dl2
    | cons a tail =>
      cases tail with
      | nil => simp at dl2
      | cons b tail =>
        have ht : tail.length = 0 := by change tail.length + 1 + 1 = 2 at dl2; omega
        have ht' := List.eq_nil_iff_length_eq_zero.mpr ht
        subst tail
        exact ⟨a,b,rfl⟩
  obtain ⟨a,b,heq⟩ := two
  have hpa : a ∈ pairs := by
    rw [heq] at hform
    simpa [cap1shape, Bool.and_eq_true_iff] using
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hform).1).1
  have hab : a+b = 15 := by
    rw [heq] at hform
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hform).2
  have haD : a ∈ D := by simp [heq]
  have hbD : 15-a ∈ D := by
    have h : 15-a = b := by omega
    simp [h,heq]
  have noFull : 15 ∉ P := by
    intro h15
    have hforce : ∀ p ∈ P, p = 15 := by
      intro p hp
      rcases rules.restriction a hpa haD hbD p hp with e | e | e
      · exact False.elim ((rules.noFullWithPair a hpa haD hbD p hp (Or.inl e)).2 h15)
      · exact False.elim ((rules.noFullWithPair a hpa haD hbD p hp (Or.inr e)).2 h15)
      · exact e
    have hh := full_degree P 0 (by decide) hforce
    omega
  have support : ∀ p ∈ P, p = a ∨ p = 15-a := by
    intro p hp
    rcases rules.restriction a hpa haD hbD p hp with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (noFull (e ▸ hp))
  refine ⟨a,hpa,haD,hbD,hb3,support,?_⟩
  intro nd
  have sub : P ⊆ [a,15-a] := by
    intro p hp
    simpa using support p hp
  have h := nd.length_le_of_subset sub
  simp at h
  omega

#print axioms count_neg_le_two
#print axioms repeated_pair_forced
end Wow199.ZeroMask

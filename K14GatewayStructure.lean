import K14RemoteClique

namespace Wow199.K14

def rootKind (a : Nat) : Bool := pairMasks.contains a

def rootSelect (a i : Nat) : Nat :=
  let leaves := [1,2,3,4]
  let order := if rootKind a then
      [5,0] ++ leaves.filter (fun j => !a.testBit j)
    else 5 :: leaves.filter a.testBit
  order[i]?.getD 0

private theorem root_selection_check :
    masks.all (fun a =>
      (List.range 4).all (fun i =>
        (rootSelect a i < 6) && (i == 0 || rootSelect a i < 5) &&
        (List.range 4).all (fun j =>
          ((rootSelect a i == rootSelect a j) == (i == j)) &&
          (edge a 0 false (rootSelect a i) (rootSelect a j) ==
            baseEdge (rootKind a) i j)))) = true := by
  decide +kernel

private theorem root_selection_properties (a : Nat) (ha : a ∈ masks) (i : Nat) (hi : i < 4) :
    rootSelect a i < 6 ∧ (0 < i → rootSelect a i < 5) ∧
    (∀ j, j < 4 →
      (rootSelect a i = rootSelect a j → i = j) ∧
        edge a 0 false (rootSelect a i) (rootSelect a j) = baseEdge (rootKind a) i j) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp root_selection_check a ha) i
    (List.mem_range.mpr hi)
  have h₁ := Bool.and_eq_true_iff.mp h
  have h₂ := Bool.and_eq_true_iff.mp h₁.1
  refine ⟨of_decide_eq_true h₂.1, ?_, ?_⟩
  · intro hip
    rcases Bool.or_eq_true_iff.mp h₂.2 with eq | ok
    · have he := beq_iff_eq.mp eq
      omega
    · exact of_decide_eq_true ok
  · intro j hj
    have q := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁.2 j (List.mem_range.mpr hj))
    refine ⟨?_, beq_iff_eq.mp q.2⟩
    intro eq
    have q' := beq_iff_eq.mp q.1
    rw [eq] at q'
    exact beq_iff_eq.mp (by simpa using q'.symm)

theorem root_zero (a : Nat) : rootSelect a 0 = 5 := by
  unfold rootSelect
  split <;> rfl

theorem rooted_base_from_gateway {V : Type} (adj : V → V → Bool)
    (sym : ∀ x y, adj x y = adj y x) (noloop : ∀ x, adj x x = false)
    (f : Nat → V) (a : Nat) (ha : a ∈ masks)
    (hinj : ∀ i j, i < 6 → j < 6 → f i = f j → i = j)
    (edges : ∀ i j, i < 6 → j < 6 → adj (f i) (f j) = edge a 0 false i j) :
    RootBase adj (fun i => f (rootSelect a i)) (rootKind a) := by
  constructor
  · exact sym
  · exact noloop
  · intro i j hi hj eq
    have h := root_selection_properties a ha i hi
    have h' := root_selection_properties a ha j hj
    exact (h.2.2 j hj).1 (hinj _ _ h.1 h'.1 eq)
  · intro i j hi hj
    have h := root_selection_properties a ha i hi
    have h' := root_selection_properties a ha j hj
    exact (edges _ _ h.1 h'.1).trans (h.2.2 j hj).2

/-- Once gateway 5 sees a remote vertex, its neighbors in R are exactly
that entire component, and that component is a clique.
The adjacency on labels 0..5 is the star-plus-gateway induced model. -/
theorem gateway_component_of_model {V : Type} (adj : V → V → Bool)
    (hfree : SixTreeFree adj) (sym : ∀ x y, adj x y = adj y x)
    (noloop : ∀ x, adj x x = false)
    (f : Nat → V) (a : Nat) (ha : a ∈ masks)
    (hinj : ∀ i j, i < 6 → j < 6 → f i = f j → i = j)
    (edges : ∀ i j, i < 6 → j < 6 → adj (f i) (f j) = edge a 0 false i j)
    (R : V → Prop) (hdisj : ∀ v, R v → ∀ i, i < 6 → f i ≠ v)
    (hremote : ∀ v, R v → ∀ i, i < 5 → adj (f i) v = false)
    (u : V) (hu : R u) (hneigh : adj (f 5) u = true) :
    (∀ v, R v → (adj (f 5) v = true ↔ RestrictedReach adj R u v)) ∧
      (∀ v w, RestrictedReach adj R u v → RestrictedReach adj R u w →
        v ≠ w → adj v w = true) := by
  let g := fun i => f (rootSelect a i)
  have hbase := rooted_base_from_gateway adj sym noloop f a ha hinj edges
  have hbaseOut (v : V) (hv : R v) : OutsideBase adj g v := by
    refine ⟨fun i hi => hdisj v hv _ (root_selection_properties a ha i hi).1, ?_⟩
    exact fun i hp hi => hremote v hv _ ((root_selection_properties a ha i hi).2.1 hp)
  have hh : adj (g 0) u = true := by simpa [g, root_zero] using hneigh
  refine ⟨?_, ?_⟩
  · intro v hv
    simpa [g, root_zero] using neighbor_iff_component adj hfree g (rootKind a)
      hbase R hbaseOut u v hu hv hh
  · intro v w hv hw hn
    exact component_clique adj hfree g (rootKind a) hbase R hbaseOut u v w hh hv hw hn


theorem gateway_mask_and_component {V : Type} (adj : V → V → Bool)
    (hfree : SixTreeFree adj) (sym : ∀ x y, adj x y = adj y x)
    (noloop : ∀ x, adj x x = false)
    (f : Nat → V) (a : Nat) (ha : a < 32) (ha0 : a ≠ 0)
    (hinj : ∀ i j, gatewayLabel i = true → gatewayLabel j = true → f i = f j → i = j)
    (edges : ∀ i j, gatewayLabel i = true → gatewayLabel j = true →
       adj (f i) (f j) = edge a 0 false i j)
    (R : V → Prop) (hdisj : ∀ v, R v → ∀ i, i < 6 → f i ≠ v)
    (hremote : ∀ v, R v → ∀ i, i < 5 → adj (f i) v = false)
    (hu : R (f 7)) :
    a ∈ masks ∧
      (∀ v, R v → (adj (f 5) v = true ↔ RestrictedReach adj R (f 7) v)) ∧
      (∀ v w, RestrictedReach adj R (f 7) v → RestrictedReach adj R (f 7) w →
        v ≠ w → adj v w = true) := by
  have ham := gateway_mask_of_model adj hfree f a ha ha0 hinj edges
  have hlabel (i : Nat) (hi : i < 6) : gatewayLabel i = true := by
    simp [gatewayLabel, show i < 8 by omega, show i ≠ 6 by omega]
  have hneigh : adj (f 5) (f 7) = true := edges 5 7 (by decide) (by decide)
  have h := gateway_component_of_model adj hfree sym noloop f a ham
    (fun i j hi hj => hinj i j (hlabel i hi) (hlabel j hj))
    (fun i j hi hj => edges i j (hlabel i hi) (hlabel j hj))
    R hdisj hremote (f 7) hu hneigh
  exact ⟨ham, h⟩

#print axioms gateway_mask_and_component
#print axioms rooted_base_from_gateway
#print axioms gateway_component_of_model
end Wow199.K14


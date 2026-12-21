import K14Consequences
namespace Wow199.K14

/-- A (Boolean) graph on an arbitrary type has no induced six-vertex
tree, in the same finite edge-count and reachability representation as
the certificate. The labels in the list need not be consecutive. -/
def SixTreeFree {V : Type} (adj : V → V → Bool) : Prop :=
  ∀ (f : Nat → V) (s : List Nat), s.length = 6 → (s.map f).Nodup →
    treeOn (fun i j => adj (f i) (f j)) s = false

private theorem count_congr (a b : Nat → Nat → Bool) (s : List Nat)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i j = b i j) :
    countEdges a s = countEdges b s := by
  unfold countEdges
  have aux (t : List Nat) (ht : t ⊆ s) (n : Nat) :
      t.foldl (fun n u => n + (s.filter (fun v => (u < v) && a u v)).length) n =
        t.foldl (fun n u => n + (s.filter (fun v => (u < v) && b u v)).length) n := by
    induction t generalizing n with
    | nil => rfl
    | cons u us ih =>
      simp only [List.foldl_cons]
      have hf : s.filter (fun v => (u < v) && a u v) =
          s.filter (fun v => (u < v) && b u v) :=
        List.filter_congr (fun v hv => by rw [h u (ht (by simp)) v hv])
      rw [hf]
      exact ih (fun x hx => ht (by simp [hx])) _
  exact aux s (fun _ hx => hx) 0

private theorem any_congr_mem (a b : Nat → Bool) (s : List Nat)
    (h : ∀ i ∈ s, a i = b i) : s.any a = s.any b := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, List.any_cons, h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]

private theorem flood_congr (a b : Nat → Nat → Bool) (s : List Nat)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i j = b i j) (n : Nat) (r : List Nat)
    (hr : r ⊆ s) : flood a s n r = flood b s n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [flood]
    have hf : s.filter (fun v => r.contains v || r.any (a v)) =
        s.filter (fun v => r.contains v || r.any (b v)) :=
      List.filter_congr (fun v hv => by
        rw [any_congr_mem (a v) (b v) r (fun x hx => h v hv x (hr hx))])
    rw [hf]
    exact ih _ (fun _ hx => (List.mem_filter.mp hx).1)

theorem treeOn_congr (a b : Nat → Nat → Bool) (s : List Nat) (hn : s ≠ [])
    (h : ∀ i ∈ s, ∀ j ∈ s, a i j = b i j) : treeOn a s = treeOn b s := by
  unfold treeOn
  rw [count_congr a b s h, flood_congr a b s h 5 [s.head!]]
  cases s with
  | nil => contradiction
  | cons x xs =>
    intro i hi
    have hh : (x :: xs).head! = x := rfl
    simpa [hh] using (List.mem_cons.mpr (Or.inl ((List.mem_singleton.mp hi).trans hh)) : i ∈ x :: xs)

private theorem six_properties : six.all (fun s =>
    (s.length == 6) && (decide s.Nodup) && s.all (fun i => decide (i < 9))) = true := by
  decide +kernel

theorem local_model_allowed {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (hinj : ∀ i j, i < 9 → j < 9 → f i = f j → i = j)
    (a b : Nat) (e : Bool)
    (hedge : ∀ i j, i < 9 → j < 9 → adj (f i) (f j) = edge a b e i j) :
    allowed a b e = true := by
  unfold allowed
  rw [Bool.not_eq_true']
  apply List.any_eq_false.mpr
  intro s hs
  have hp := List.all_eq_true.mp six_properties s hs
  have hp₁ := Bool.and_eq_true_iff.mp hp
  have hp₂ := Bool.and_eq_true_iff.mp hp₁.1
  have hlen : s.length = 6 := beq_iff_eq.mp hp₂.1
  have hnodup : s.Nodup := of_decide_eq_true hp₂.2
  have hbound (i : Nat) (hi : i ∈ s) : i < 9 :=
    of_decide_eq_true (List.all_eq_true.mp hp₁.2 i hi)
  have hmap : (s.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hnodup.imp_of_mem (fun hi hj hne eq =>
      hne (hinj _ _ (hbound _ hi) (hbound _ hj) eq))
  have hnonempty : s ≠ [] := by intro he; rw [he] at hlen; contradiction
  have h := hfree f s hlen hmap
  rw [treeOn_congr _ _ s hnonempty (fun i hi j hj =>
    hedge i j (hbound i hi) (hbound j hj))] at h
  rw [h]
  decide

theorem remote_pair_rule {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (hinj : ∀ i j, i < 9 → j < 9 → f i = f j → i = j)
    (a b : Nat) (e : Bool) (ha : a ∈ masks) (hb : b ∈ masks)
    (hedge : ∀ i j, i < 9 → j < 9 → adj (f i) (f j) = edge a b e i j) :
    rule a b e = true :=
  necessary_rule a b e ha hb (local_model_allowed adj hfree f hinj a b e hedge)


/-- Induced star and two gateways with one private remote witness each.
All cross nonedges incident to witnesses are explicit hypotheses. -/
structure StarPairData {V : Type} (adj : V → V → Bool) (f : Nat → V)
    (a b : Nat) (e : Bool) : Prop where
  sym : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false
  inj : ∀ i j, i < 9 → j < 9 → f i = f j → i = j
  spokes : ∀ j, 0 < j → j < 5 → adj (f 0) (f j) = true
  leafNonedges : ∀ i j, 0 < i → i < 5 → 0 < j → j < 5 →
    adj (f i) (f j) = false
  gatewayA : ∀ i, i < 5 → adj (f i) (f 5) = a.testBit i
  gatewayB : ∀ i, i < 5 → adj (f i) (f 6) = b.testBit i
  between : adj (f 5) (f 6) = e
  remote : ∀ i j, i ≤ j → 7 ≤ j → j < 9 →
    adj (f i) (f j) = ((i == 5) && (j == 7) || (i == 6) && (j == 8))

private theorem beqF {x y : Nat} (h : x ≠ y) : (x == y) = false := by
  cases e : (x == y)
  · rfl
  · exact False.elim (h (beq_iff_eq.mp e))

private theorem star_pair_sorted {V : Type} (adj : V → V → Bool) (f : Nat → V)
    (a b : Nat) (e : Bool) (d : StarPairData adj f a b e)
    (i j : Nat) (hij : i ≤ j) (hj : j < 9) :
    adj (f i) (f j) = edge a b e i j := by
  unfold edge
  rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
  have hh : j < 5 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j := by omega
  rcases hh with h | rfl | rfl | h
  · have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    have h7 : j ≠ 7 := by omega
    have h8 : j ≠ 8 := by omega
    by_cases hi : i = 0
    · subst i
      by_cases h0 : j = 0
      · subst j
        simp [d.loopless]
      · have hjp : 0 < j := by omega
        simpa [beqF h5, beqF h6,
          beqF h7, beqF h8,
          show 1 ≤ j by omega, show j ≤ 4 by omega] using d.spokes j hjp h
    · have hip : 0 < i := by omega
      have hjp : 0 < j := by omega
      simpa [beqF hi, beqF h5,
        beqF h6, beqF h7,
        beqF h8] using d.leafNonedges i j hip (by omega) hjp h
  · by_cases hi : i = 5
    · subst i
      simp [d.loopless]
    · have h4 : i ≤ 4 := by omega
      simpa [h4] using d.gatewayA i (by omega)
  · have hi : i < 5 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi with hi | rfl | rfl
    · have h4 : i ≤ 4 := by omega
      have h5 : i ≠ 5 := by omega
      simpa [h4, beqF h5] using d.gatewayB i hi
    · simp [d.between]
    · simp [d.loopless]
  · have h4 : ¬ j ≤ 4 := by omega
    have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    simpa [h4, beqF h5, beqF h6]
      using d.remote i j hij h hj

theorem remote_pair_rule_of_star {V : Type} (adj : V → V → Bool)
    (hfree : SixTreeFree adj) (f : Nat → V) (a b : Nat) (e : Bool)
    (ha : a ∈ masks) (hb : b ∈ masks) (d : StarPairData adj f a b e) :
    rule a b e = true := by
  apply remote_pair_rule adj hfree f d.inj a b e ha hb
  intro i j hi hj
  by_cases h : i ≤ j
  · exact star_pair_sorted adj f a b e d i j h hj
  · have h' : j ≤ i := by omega
    rw [d.sym (f i) (f j), star_pair_sorted adj f a b e d j i h' hi]
    simp [edge, Nat.min_comm, Nat.max_comm]


/-- Labels of the one-gateway model: the star, gateway 5, and its private
witness 7. Label 6 (the second gateway in the pair model) is omitted. -/
def gatewayLabel (i : Nat) : Bool := decide (i < 8 ∧ i ≠ 6)

def gatewaySix : List (List Nat) := six.filter (fun s => s.all gatewayLabel)

private theorem gateway_kernel_check :
    (List.range 32).all (fun a =>
      (a == 0) || masks.contains a || gatewaySix.any (treeOn (edge a 0 false))) = true := by
  decide +kernel

theorem gateway_mask_of_model {V : Type} (adj : V → V → Bool)
    (hfree : SixTreeFree adj) (f : Nat → V) (a : Nat) (ha : a < 32) (h0 : a ≠ 0)
    (hinj : ∀ i j, gatewayLabel i = true → gatewayLabel j = true → f i = f j → i = j)
    (hedge : ∀ i j, gatewayLabel i = true → gatewayLabel j = true →
      adj (f i) (f j) = edge a 0 false i j) : a ∈ masks := by
  have hchk := List.all_eq_true.mp gateway_kernel_check a (List.mem_range.mpr ha)
  rcases Bool.or_eq_true_iff.mp hchk with hm | hw
  · rcases Bool.or_eq_true_iff.mp hm with eq | hm
    · exact (h0 (beq_iff_eq.mp eq)).elim
    · exact List.contains_iff_mem.mp hm
  · obtain ⟨s, hs, hsTree⟩ := List.any_eq_true.mp hw
    obtain ⟨hs₁, hs₂⟩ := List.mem_filter.mp hs
    have hp := List.all_eq_true.mp six_properties s hs₁
    have hp' := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1
    have hlen : s.length = 6 := beq_iff_eq.mp hp'.1
    have hn : s.Nodup := of_decide_eq_true hp'.2
    have hsBound (i : Nat) (hi : i ∈ s) : gatewayLabel i = true :=
      List.all_eq_true.mp hs₂ i hi
    have hmap : (s.map f).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hn.imp_of_mem (fun hi hj ne eq =>
        ne (hinj _ _ (hsBound _ hi) (hsBound _ hj) eq))
    have hnonempty : s ≠ [] := by intro he; rw [he] at hlen; contradiction
    have h := hfree f s hlen hmap
    rw [treeOn_congr _ _ s hnonempty (fun i hi j hj =>
      hedge i j (hsBound i hi) (hsBound j hj)), hsTree] at h
    contradiction

#print axioms gateway_mask_of_model
#print axioms remote_pair_rule
#print axioms remote_pair_rule_of_star

end Wow199.K14


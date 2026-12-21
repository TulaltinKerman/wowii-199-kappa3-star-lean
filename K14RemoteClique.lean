import K14GraphBridge

namespace Wow199.K14

def baseEdge (b : Bool) (i j : Nat) : Bool :=
  let x := min i j
  let y := max i j
  if b then (x == 1 && (y == 2 || y == 3)) || (x == 0 && y == 1)
  else x == 0 && (y == 1 || y == 2 || y == 3)

def extensionEdge (b tail : Bool) (i j : Nat) : Bool :=
  let x := min i j
  let y := max i j
  baseEdge b x y || (x == 0 && y == 4) ||
    (!tail && x == 0 && y == 5) || (tail && x == 4 && y == 5)

private theorem all_extension_trees (b tail : Bool) :
    treeOn (extensionEdge b tail) [5,4,3,2,1,0] = true := by
  cases b <;> cases tail <;> decide +kernel

structure RootBase {V : Type} (adj : V → V → Bool) (f : Nat → V) (b : Bool) : Prop where
  sym : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false
  inj : ∀ i j, i < 4 → j < 4 → f i = f j → i = j
  edge : ∀ i j, i < 4 → j < 4 → adj (f i) (f j) = baseEdge b i j

def OutsideBase {V : Type} (adj : V → V → Bool) (f : Nat → V) (v : V) : Prop :=
  (∀ i, i < 4 → f i ≠ v) ∧ (∀ i, 0 < i → i < 4 → adj (f i) v = false)

private theorem extMask_sorted {V : Type} (adj : V → V → Bool)
    (f : Nat → V) (b tail : Bool) (d : RootBase adj f b) (u v : V)
    (ou : OutsideBase adj f u) (ov : OutsideBase adj f v)
    (hu : adj (f 0) u = true) (hv : adj (f 0) v = !tail)
    (huv : adj u v = tail) (i j : Nat) (hij : i ≤ j) (hj : j < 6) :
    adj (if i < 4 then f i else if i = 4 then u else v)
      (if j < 4 then f j else if j = 4 then u else v) = extensionEdge b tail i j := by
  unfold extensionEdge
  rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
  have hd : j < 4 ∨ j = 4 ∨ j = 5 := by omega
  rcases hd with hd | rfl | rfl
  · have hi : i < 4 := by omega
    have h4 : (j == 4) = false := by simp [show j ≠ 4 by omega]
    have h5 : (j == 5) = false := by simp [show j ≠ 5 by omega]
    simpa [hi, hd, h4, h5] using d.edge i j hi hd
  · have hb : baseEdge b i 4 = false := by simp [baseEdge, Nat.min_eq_left hij, Nat.max_eq_right hij]
    have hi : i < 4 ∨ i = 4 := by omega
    rcases hi with hi | rfl
    · by_cases hi0 : i = 0
      · subst i
        simpa [hb] using hu
      · have hiz : (i == 0) = false := by simp [hi0]
        simpa [hi, hb, hiz] using ou.2 i (by omega) hi
    · simpa [hb] using d.loopless u
  · have hb : baseEdge b i 5 = false := by simp [baseEdge, Nat.min_eq_left hij, Nat.max_eq_right hij]
    have hi : i < 4 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi with hi | rfl | rfl
    · by_cases hi0 : i = 0
      · subst i
        simpa [hb] using hv
      · have hiz : (i == 0) = false := by simp [hi0]
        have hi4 : (i == 4) = false := by simp [show i ≠ 4 by omega]
        simpa [hi, hb, hiz, hi4, show i ≠ 4 by omega] using ov.2 i (by omega) hi
    · simpa [hb] using huv
    · simpa [hb] using d.loopless v

theorem remote_extension_forbidden {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (b tail : Bool) (d : RootBase adj f b) (u v : V)
    (ou : OutsideBase adj f u) (ov : OutsideBase adj f v)
    (ne : u ≠ v) (hu : adj (f 0) u = true) (hv : adj (f 0) v = !tail)
    (huv : adj u v = tail) : False := by
  let g := fun i : Nat => if i < 4 then f i else if i = 4 then u else v
  have hinj (i j : Nat) (hi : i < 6) (hj : j < 6) (h : g i = g j) : i = j := by
    have hi' : i < 4 ∨ i = 4 ∨ i = 5 := by omega
    have hj' : j < 4 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi' with hi' | rfl | rfl <;> rcases hj' with hj' | rfl | rfl
    · exact d.inj i j hi' hj' (by simpa [g, hi', hj'] using h)
    · exact (ou.1 i hi' (by simpa [g, hi'] using h)).elim
    · exact (ov.1 i hi' (by simpa [g, hi'] using h)).elim
    · exact (ou.1 j hj' (by simpa [g, hj'] using h.symm)).elim
    · rfl
    · exact (ne (by simpa [g] using h)).elim
    · exact (ov.1 j hj' (by simpa [g, hj'] using h.symm)).elim
    · exact (ne (by simpa [g] using h.symm)).elim
    · rfl
  let s : List Nat := [5,4,3,2,1,0]
  have hbound (i : Nat) (hi : i ∈ s) : i < 6 := by
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have hsN : s.Nodup := by decide
  have hnodup : (s.map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hsN.imp_of_mem (fun hi hj hn h => hn (hinj _ _ (hbound _ hi) (hbound _ hj) h))
  have hh := hfree g s (by decide) hnodup
  rw [treeOn_congr _ (extensionEdge b tail) s (by decide)] at hh
  · rw [show treeOn (extensionEdge b tail) s = true by exact all_extension_trees b tail] at hh
    contradiction
  · intro i hi j hj
    by_cases hij : i ≤ j
    · exact extMask_sorted adj f b tail d u v ou ov hu hv huv i j hij (hbound j hj)
    · have hji : j ≤ i := by omega
      change adj (g i) (g j) = extensionEdge b tail i j
      rw [d.sym (g i) (g j), extMask_sorted adj f b tail d u v ou ov hu hv huv j i hji (hbound i hi)]
      simp [extensionEdge, Nat.min_comm, Nat.max_comm]

inductive RestrictedReach {V : Type} (adj : V → V → Bool) (R : V → Prop) : V → V → Prop
  | refl (u : V) (hu : R u) : RestrictedReach adj R u u
  | step {u v w : V} (h : RestrictedReach adj R u v) (hw : R w)
      (edge : adj v w = true) : RestrictedReach adj R u w

theorem RestrictedReach.right_mem {V : Type} {adj : V → V → Bool} {R : V → Prop}
    {u v : V} (h : RestrictedReach adj R u v) : R v := by
  cases h with
  | refl hu => exact hu
  | step _ hw _ => exact hw

theorem complete_to_component {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (b : Bool) (d : RootBase adj f b)
    (R : V → Prop) (hout : ∀ v, R v → OutsideBase adj f v)
    (u v : V) (reach : RestrictedReach adj R u v) (hu : adj (f 0) u = true) :
    adj (f 0) v = true := by
  induction reach with
  | refl _ => exact hu
  | @step y z hry hz eyz ih =>
    have hy : R y := hry.right_mem
    cases hzAdj : adj (f 0) z
    · have hz' : adj (f 0) z = !true := hzAdj
      have hne : y ≠ z := by intro equ; subst z; rw [d.loopless] at eyz; contradiction
      exact (remote_extension_forbidden adj hfree f b true d y z
        (hout y hy) (hout z hz) hne ih hz' eyz).elim
    · rfl

theorem gateway_neighbors_clique {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (b : Bool) (d : RootBase adj f b) (u v : V)
    (ou : OutsideBase adj f u) (ov : OutsideBase adj f v) (ne : u ≠ v)
    (hu : adj (f 0) u = true) (hv : adj (f 0) v = true) : adj u v = true := by
  cases huv : adj u v
  · exact (remote_extension_forbidden adj hfree f b false d u v ou ov ne hu hv huv).elim
  · rfl

/-- A gateway touches exactly the remote component of any one of its
remote neighbors: the forward direction rules out crossing components,
and the reverse direction propagates along a path in the remote set. -/
theorem neighbor_iff_component {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (b : Bool) (d : RootBase adj f b)
    (R : V → Prop) (hout : ∀ v, R v → OutsideBase adj f v)
    (u v : V) (hRu : R u) (hRv : R v) (hu : adj (f 0) u = true) :
    adj (f 0) v = true ↔ RestrictedReach adj R u v := by
  constructor
  · intro hv
    by_cases same : u = v
    · subst v; exact .refl u hRu
    · exact .step (.refl u hRu) hRv
        (gateway_neighbors_clique adj hfree f b d u v (hout u hRu) (hout v hRv) same hu hv)
  · intro reach
    exact complete_to_component adj hfree f b d R hout u v reach hu

/-- The entire component touched by a gateway is a clique. -/
theorem component_clique {V : Type} (adj : V → V → Bool) (hfree : SixTreeFree adj)
    (f : Nat → V) (b : Bool) (d : RootBase adj f b)
    (R : V → Prop) (hout : ∀ v, R v → OutsideBase adj f v)
    (u v w : V) (hu : adj (f 0) u = true) (hv : RestrictedReach adj R u v)
    (hw : RestrictedReach adj R u w) (hne : v ≠ w) : adj v w = true :=
  gateway_neighbors_clique adj hfree f b d v w
    (hout v hv.right_mem) (hout w hw.right_mem) hne
    (complete_to_component adj hfree f b d R hout u v hv hu)
    (complete_to_component adj hfree f b d R hout u w hw hu)

#print axioms complete_to_component
#print axioms neighbor_iff_component
#print axioms component_clique
#print axioms gateway_neighbors_clique
end Wow199.K14


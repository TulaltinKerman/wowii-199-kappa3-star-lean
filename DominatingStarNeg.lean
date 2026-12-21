import Lean
namespace Wow199.ZeroMask

def leaves : List Nat := [0,1,2,3]
def pairs : List Nat := [3,5,6,9,10,12]
def negativeMasks : List Nat := [3,5,6,7,9,10,11,12,13,14,15]

def degree (l : List Nat) (i : Nat) : Nat := (l.filter (fun a => a.testBit i)).length

def degreeBound (cap : Nat) (l : List Nat) : Bool :=
  leaves.all (fun i => decide (degree l i ≤ cap))

/-- Two size-two contacts must be disjoint; a larger contact must contain a size-two contact. -/
def compatible (a b : Nat) : Bool :=
  if pairs.contains a then
    if pairs.contains b then (a &&& b) == 0 else (a &&& b) == a
  else if pairs.contains b then (a &&& b) == b else true

def gen (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    (gen cap n).flatMap fun r =>
      (negativeMasks.filter (fun a => r.all (compatible a) && degreeBound cap (a :: r))).map
        (fun a => a :: r)

theorem accepted (cap : Nat) (l : List Nat)
    (hmask : ∀ a ∈ l, a ∈ negativeMasks)
    (hpair : l.Pairwise (fun a b => compatible a b = true))
    (hdeg : ∀ i ∈ leaves, degree l i ≤ cap) :
    l ∈ gen cap l.length := by
  induction l with
  | nil => simp [gen]
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.pairwise_cons.mp hpair
    have sub (b : Nat) (hb : b ∈ r) : b ∈ a :: r := by simp [hb]
    have hd (i : Nat) (hi : i ∈ leaves) : degree r i ≤ cap := by
      have h := hdeg i hi
      unfold degree at h ⊢
      rw [List.filter_cons] at h
      split at h <;> simp_all <;> omega
    have hrec := ih (fun b hb => hmask b (sub b hb)) hr hd
    apply List.mem_flatMap.mpr
    refine ⟨r,hrec,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hmask a (by simp),?_⟩,rfl⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ha,
      List.all_eq_true.mpr (fun i hi => decide_eq_true (hdeg i hi))⟩

def cap1shape (l : List Nat) : Bool :=
  match l with | [a,b] => pairs.contains a && pairs.contains b && (a+b == 15)
               | _ => false

def cap2shape (l : List Nat) : Bool :=
  l.contains 15 && pairs.any (fun a => l.contains a && l.contains (15-a))

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem table_no_four : gen 2 4 = [] := by decide +kernel
theorem table_no_five : gen 2 5 = [] := by decide +kernel
theorem table_pairs : (gen 1 2).length = 6 ∧ (gen 1 2).all cap1shape = true := by
  decide +kernel
theorem table_three : (gen 2 3).length = 18 ∧ (gen 2 3).all cap2shape = true := by
  decide +kernel

theorem negative_at_most_three (l : List Nat)
    (hmask : ∀ a ∈ l, a ∈ negativeMasks)
    (hpair : l.Pairwise (fun a b => compatible a b = true))
    (hdeg : ∀ i ∈ leaves, degree l i ≤ 2) :
    l.length ≤ 3 := by
  by_cases hl : l.length ≤ 3
  · exact hl
  · let r := l.take 4
    have hsub : List.Sublist r l := List.take_sublist 4 l
    have hlen : r.length = 4 := by simp [r]; omega
    have hr := accepted 2 r (fun a ha => hmask a (hsub.subset ha)) (hpair.sublist hsub)
      (fun i hi => by
        have le := (hsub.filter (fun a => a.testBit i)).length_le
        exact Nat.le_trans le (hdeg i hi))
    rw [hlen,table_no_four] at hr
    simp at hr

theorem complementary_pair (l : List Nat) (hlen : l.length = 2)
    (hmask : ∀ a ∈ l, a ∈ negativeMasks)
    (hpair : l.Pairwise (fun a b => compatible a b = true))
    (hdeg : ∀ i ∈ leaves, degree l i ≤ 1) : cap1shape l = true := by
  have h := accepted 1 l hmask hpair hdeg
  rw [hlen] at h
  exact List.all_eq_true.mp table_pairs.2 l h

theorem complementary_pair_and_full (l : List Nat) (hlen : l.length = 3)
    (hmask : ∀ a ∈ l, a ∈ negativeMasks)
    (hpair : l.Pairwise (fun a b => compatible a b = true))
    (hdeg : ∀ i ∈ leaves, degree l i ≤ 2) : cap2shape l = true := by
  have h := accepted 2 l hmask hpair hdeg
  rw [hlen] at h
  exact List.all_eq_true.mp table_three.2 l h

#print axioms negative_at_most_three
#print axioms complementary_pair
#print axioms complementary_pair_and_full
end Wow199.ZeroMask

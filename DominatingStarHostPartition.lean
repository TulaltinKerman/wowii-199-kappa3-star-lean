import DominatingStarBare
import DominatingStarReduced
namespace Wow199.ZeroMask
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type}

def positives [BEq V] (B : V → V → Bool) (c : V) (W : List V) : List V :=
  (W.erase c).filter (B c)

def negatives [BEq V] (B : V → V → Bool) (c : V) (W : List V) : List V :=
  (W.erase c).filter (fun x => ! B c x)

theorem mask_degree_eq (l : List V) (m : V → Nat) (i : Nat) (q : V → Bool)
    (h : ∀ x, (m x).testBit i = q x) :
    degree (l.map m) i = (l.filter q).length := by
  unfold degree
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  exact List.filter_congr (fun x _ => h x)

theorem counts_of_partition [DecidableEq V] {B : V → V → Bool}
    (free : SixTreeFree B) (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (dom : ∀ c l, IsStar (fun x y => B x y = true) c l 4 →
      Dominates (fun x y => B x y = true) c l)
    (W : List V) (hlen : W.length = 5) (hnd : W.Nodup)
    (hind : Independent (fun x y => B x y = true) W)
    (c : V) (leaf : Nat → V) (m : V → Nat)
    (spoke : ∀ i ∈ leaves, B c (leaf i) = true)
    (test : ∀ i ∈ leaves, ∀ v, (m v).testBit i = B (leaf i) v) :
    Counts (decide (c ∈ W)) ((negatives B c W).map m) ((positives B c W).map m) := by
  let P := positives B c W
  let D := negatives B c W
  have perm : (P++D).Perm (W.erase c) := List.filter_append_perm _ _
  have npd : (P++D).Nodup := perm.nodup_iff.mpr (hnd.sublist (List.erase_sublist))
  have nc : c ∉ P++D := by
    intro h
    exact ((hnd.mem_erase_iff).mp (perm.mem_iff.mp h)).1 rfl
  have sub : P++D ⊆ W := fun v hv => List.mem_of_mem_erase (perm.mem_iff.mp hv)
  have subP : P ⊆ W := fun v hv => sub (List.mem_append_left _ hv)
  have subD : D ⊆ W := fun v hv => sub (List.mem_append_right _ hv)
  have hdegHost (v : V) : (W.filter (B v)).length ≤ 3 := by
    simpa using independent_five_neighbor_bound (fun x y => B x y = true)
      (noFive_of_sixTreeFree free sym loop) dom W hlen hnd hind v
  have near (v : V) (h : v ∈ P) : B c v = true := (List.mem_filter.mp h).2
  have far (v : V) (h : v ∈ D) : B c v = false := by
    simpa using (List.mem_filter.mp h).2
  have Dnd : D.Nodup := (List.nodup_append.mp npd).2.1
  have Pnd : P.Nodup := (List.nodup_append.mp npd).1
  have size0 : P.length + D.length = (W.erase c).length := by simpa using perm.length_eq
  have deq (i) (hi : i ∈ leaves) : degree (D.map m) i = (D.filter (B (leaf i))).length :=
    mask_degree_eq D m i (B (leaf i)) (test i hi)
  have peq (i) (hi : i ∈ leaves) : degree (P.map m) i = (P.filter (B (leaf i))).length :=
    mask_degree_eq P m i (B (leaf i)) (test i hi)
  constructor
  · change (D.map m).length + (P.map m).length + (if decide (c ∈ W) then 1 else 0) = 5
    simp only [List.length_map, decide_eq_true_eq]
    by_cases hc : c ∈ W
    · simp [hc, List.length_erase_of_mem hc, hlen] at size0 ⊢
      omega
    · simp [hc, List.erase_of_not_mem hc, hlen] at size0 ⊢
      omega
  · change (P.map m).length ≤ 3
    rw [List.length_map]
    have s : P ⊆ W.filter (B c) := fun x hx => List.mem_filter.mpr ⟨subP hx,near x hx⟩
    exact Nat.le_trans (Pnd.length_le_of_subset s) (hdegHost c)
  · intro hc
    change P.map m = []
    simp only [List.map_eq_nil_iff]
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    exact hind c (of_decide_eq_true hc) p (subP hp) (near p hp)
  · intro hp i hi
    change P.map m = [] at hp
    have hp' := List.map_eq_nil_iff.mp hp
    change degree (D.map m) i ≤ 2
    rw [deq i hi]
    have ic : B (leaf i) c = true := (sym _ _).trans (spoke i hi)
    have dInd : Independent (fun x y => B x y = true) D :=
      independent_mono hind subD
    have hcD : c ∉ D := fun e => nc (List.mem_append_right _ e)
    by_cases hcW : c ∈ W
    · have dl : D.length = 4 := by simpa [hp', List.length_erase_of_mem hcW, hlen] using size0
      have dh : (c::D).Nodup := List.nodup_cons.mpr ⟨hcD,Dnd⟩
      have di : Independent (fun x y => B x y = true) (c::D) :=
        independent_mono hind (fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hcW) (fun e => subD e))
      exact bare_center_cap free sym loop dom c (leaf i) ic D dl dh di
    · have dl : D.length = 5 := by simpa [hp',List.erase_of_not_mem hcW, hlen] using size0
      exact bare_no_center_cap free sym loop dom c (leaf i) ic D dl Dnd dInd hcD far
  · intro i hi _
    change degree (D.map m) i + degree (P.map m) i ≤ 3
    rw [deq i hi,peq i hi]
    have s : (P++D).filter (B (leaf i)) ⊆ W.filter (B (leaf i)) := by
      intro v hv
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hv
      exact List.mem_filter.mpr ⟨sub h1,h2⟩
    have hh := Nat.le_trans ((List.filter_sublist.nodup npd).length_le_of_subset s) (hdegHost (leaf i))
    simp [Nat.add_comm] at hh
    exact hh
  · intro i hi hd
    change 0 < degree (D.map m) i at hd
    change degree (D.map m) i + (P.map m).length ≤ 3 + degree (P.map m) i
    rw [deq i hi] at hd
    rw [deq i hi, peq i hi, List.length_map]
    have t := List.length_pos_iff_exists_mem.mp hd
    obtain ⟨u,hu⟩ := t
    have hu' := List.mem_filter.mp hu
    exact opposite_pendant_count free sym loop c (leaf i) (spoke i hi) P D npd
      (fun x hx y hy => Bool.eq_false_iff.mpr (hind x (sub hx) y (sub hy))) nc near far
      ⟨u,hu'.1,hu'.2⟩

#print axioms mask_degree_eq
#print axioms counts_of_partition
end Wow199.ZeroMask

import CubeTests
import PacketReduction
import Mathlib.Data.List.Nodup

namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

structure Good (g : List Nat) : Prop where
  bound : RowBounded g
  sym : ∀ i < g.length, ∀ j < g.length, adj g i j = adj g j i

theorem Good.more {g : List Nat} (good : Good g) {x : Nat}
    (hx : x < 2^g.length) : Good (add g x) := by
  constructor
  · refine bounded_add g x good.bound ?_
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))
  intro i hi j hj
  rw [length_add] at hi hj
  by_cases li : i < g.length
  · by_cases lj : j < g.length
    · rw [adj_add_old li lj,adj_add_old lj li,good.sym i li j lj]
    · rw [show j=g.length by omega,adj_add_lastRow,adj_add_lastCol li (good.bound i _ li (by omega))]
  · rw [show i=g.length by omega]
    by_cases lj : j < g.length
    · rw [adj_add_lastRow,adj_add_lastCol lj (good.bound j _ lj (by omega))]
    · rw [show j=g.length by omega]

theorem goodStars : Good stars := by
  refine ⟨stars_bounded,?_⟩
  intro i hi j hj
  change i < 5 at hi
  change j < 5 at hj
  have cases5 (a : Nat) (ha : a < 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases cases5 i hi with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j hj with rfl|rfl|rfl|rfl|rfl <;> decide

theorem addedLength (g l : List Nat) : (l.foldl add g).length = g.length + l.length := by
  induction l generalizing g with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons,ih,length_add,List.length_cons]; omega

theorem unchanged {g : List Nat} (l : List Nat) {i j : Nat} (hi : i < g.length)
    (hj : j < g.length) : adj (l.foldl add g) i j = adj g i j := by
  induction l generalizing g with
  | nil => rfl
  | cons x t ih =>
    rw [List.foldl_cons,ih (by rw [length_add]; omega) (by rw [length_add]; omega),
      adj_add_old hi hj]

theorem Good.extend {g : List Nat} (good : Good g) (l : List Nat)
    (small : ∀ x ∈ l, x < 2^g.length) : Good (l.foldl add g) := by
  induction l generalizing g with
  | nil => exact good
  | cons x t ih =>
    refine ih (good.more (small x (by simp))) ?_
    intro y hy
    rw [length_add]
    exact Nat.lt_of_lt_of_le (small y (by simp [hy])) (Nat.pow_le_pow_right (by decide) (by omega))

theorem addedLast {g l : List Nat} {i j : Nat} (hi : i < l.length) (hj : j ≤ g.length+i) :
    adj (l.foldl add g) (g.length+i) j = (l[i]?.getD 0).testBit j := by
  induction l generalizing g i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      rw [List.foldl_cons,Nat.add_zero,unchanged t (by rw [length_add]; omega)
        (by rw [length_add]; omega),adj_add_lastRow]; rfl
    | succ i =>
      rw [List.foldl_cons,show g.length+i.succ = (add g x).length+i by rw [length_add]; omega,
        ih (by simpa using hi) (by rw [length_add]; omega)]
      rfl

theorem addedIndependent {g l : List Nat} (good : Good g) (small : ∀ x ∈ l, x < 2^g.length)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    adj (l.foldl add g) (g.length+i) (g.length+j) = false := by
  have upper (a b : Nat) (ha : a < l.length) (le : b ≤ a) :
      adj (l.foldl add g) (g.length+a) (g.length+b) = false := by
    rw [addedLast ha (by omega),List.getElem?_eq_getElem ha,Option.getD_some]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _ (List.getElem_mem ha))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases Nat.le_total j i with h|h
  · exact upper _ _ hi h
  · rw [(good.extend l small).sym _ (by rw [addedLength]; omega) _ (by rw [addedLength]; omega)]
    exact upper _ _ hj h

/-- A projection to a distinct ordered pair of leaves is realized by renaming.
The other two leaves remain distinguishable. -/
structure Leaves (p : Nat → Nat) : Prop where
  inj : Function.Injective p
  fixed : ∀ i, 4 ≤ i → p i = i
  perm : ([0,1,2,3].map p).Perm [0,1,2,3]

theorem Leaves.small {p : Nat → Nat} (h : Leaves p) {i : Nat} (hi : i < 4) : p i < 4 := by
  by_contra hh
  have e := h.inj (h.fixed _ (Nat.le_of_not_lt hh))
  omega

theorem Leaves.lt {p : Nat → Nat} (h : Leaves p) {i n : Nat} (h4 : 4 ≤ n) (hi : i < n) : p i < n := by
  by_cases a : i < 4
  · have := h.small a; omega
  rw [h.fixed _ (by omega)]; exact hi

private def exch (a b i : Nat) := if i = a then b else if i = b then a else i

private theorem exchange {a b : Nat} (ha : a < 4) (hb : b < 4) : Leaves (exch a b) := by
  have inv (i : Nat) : exch a b (exch a b i) = i := by unfold exch; split_ifs <;> omega
  have inj : Function.Injective (exch a b) := fun i j h => by rw [← inv i, h, inv]
  have fixed (i : Nat) (hi : 4 ≤ i) : exch a b i = i := by unfold exch; split_ifs <;> omega
  have nd : [0,1,2,3].Nodup := by decide
  refine ⟨inj,fixed,(List.perm_ext_iff_of_nodup (nd.map inj) nd).mpr ?_⟩
  intro i
  have iff (j : Nat) : j ∈ [0,1,2,3] ↔ j < 4 := by simp; omega
  have lt (j : Nat) (hj : j < 4) : exch a b j < 4 := by unfold exch; split_ifs <;> omega
  rw [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (iff _).mpr (lt _ ((iff _).mp hj))
  · exact fun hi => ⟨_,(iff _).mpr (lt _ ((iff _).mp hi)),inv i⟩

theorem project {x y : Nat} (hx : x < 4) (hy : y < 4) (ne : x ≠ y) :
    ∃ p, Leaves p ∧ p 0 = x ∧ p 1 = y := by
  have a := exchange (by decide : 0 < 4) hx
  have b := exchange (by decide : 1 < 4) (a.small hy)
  refine ⟨exch 0 x ∘ exch 1 (exch 0 x y), ⟨a.inj.comp b.inj,?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [Function.comp_apply,b.fixed _ hi,a.fixed _ hi]
  · rw [←List.map_map]
    exact (b.perm.map _).trans a.perm
  · have nz : 0 ≠ exch 0 x y := by unfold exch; split_ifs <;> omega
    have e : exch 1 (exch 0 x y) 0 = 0 := by rw [exch,if_neg (by decide),if_neg nz]
    rw [Function.comp_apply,e,exch,if_pos rfl]
  · simp only [Function.comp_apply]; unfold exch; split_ifs <;> omega

end Wow199.Resolution

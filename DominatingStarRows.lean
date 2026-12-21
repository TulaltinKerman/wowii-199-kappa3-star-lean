import DominatingStarLocal

namespace Wow199.Zero
theorem bit_eq_two_pow (i : Nat) : bit i = 2^i := by
  simp [bit, Nat.shiftLeft_eq]

theorem length_add (g : List Nat) (r : Nat) : (add g r).length = g.length + 1 := by simp [add]

theorem get_add_old {g : List Nat} {r i : Nat} (hi : i < g.length) :
    (add g r)[i]? = some (if r.testBit i then g[i] ||| bit g.length else g[i]) := by
  unfold add
  rw [List.getElem?_append_left (by simpa)]
  rw [List.getElem?_map]
  have hz : i < g.zipIdx.length := by simpa
  rw [List.getElem?_eq_getElem hz, List.getElem_zipIdx hz]
  simp

theorem get_add_last (g : List Nat) (r : Nat) : (add g r)[g.length]? = some r := by
  unfold add
  rw [List.getElem?_append_right (by simp)]
  simp

theorem adj_add_old {g : List Nat} {r i j : Nat} (hi : i < g.length) (hj : j < g.length) :
    adj (add g r) i j = adj g i j := by
  unfold adj
  rw [get_add_old hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  split <;> simp [bit_eq_two_pow, Nat.testBit_two_pow_of_ne (by omega : g.length ≠ j)]

theorem adj_add_lastRow {g : List Nat} {r j : Nat} :
    adj (add g r) g.length j = r.testBit j := by simp [adj, get_add_last]

theorem adj_add_lastCol {g : List Nat} {r i : Nat} (hi : i < g.length)
    (h : adj g i g.length = false) :
    adj (add g r) i g.length = r.testBit i := by
  unfold adj at h ⊢
  rw [get_add_old hi, List.getElem?_eq_getElem hi] at *
  simp only [Option.getD_some] at *
  split <;> simp_all [bit_eq_two_pow, Nat.testBit_two_pow_self]

theorem length_roll (rs : List Nat) : (roll rs).length = 5 + rs.length := by
  have f (g : List Nat) (rs : List Nat) : (rs.foldl add g).length = g.length + rs.length := by
    induction rs generalizing g with
    | nil => simp
    | cons x xs ih => simp [ih, length_add]; omega
  simpa [roll, stars] using f stars rs

#print axioms adj_add_old
#print axioms adj_add_lastCol
#print axioms length_roll
end Wow199.Zero

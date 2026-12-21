import DominatingStarDouble

namespace Wow199.ZeroMask
open Wow199.K14
variable {V : Type}

/-- If two adjacent centers see disjoint independent private leaves, at
most three private leaves can appear under the induced-six-tree restriction. -/
theorem double_pendant_bound {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (c d : V) (cd : B c d = true) (l r : List V)
    (dists : (c :: d :: (l ++ r)).Nodup)
    (left : ∀ x ∈ l, B c x = true ∧ B d x = false)
    (right : ∀ x ∈ r, B c x = false ∧ B d x = true)
    (indep : ∀ x ∈ l ++ r, ∀ y ∈ l ++ r, B x y = false) :
    l.length + r.length ≤ 3 := by
  by_cases h : l.length + r.length ≤ 3
  · exact h
  exfalso
  let k := min l.length 4
  let L := l.take k
  let R := r.take (4-k)
  let S := c :: d :: (L ++ R)
  let f := fun i : Nat => S[i]?.getD c
  have hk : k ≤ 4 := Nat.min_le_right _ _
  have hkl : k ≤ l.length := Nat.min_le_left _ _
  have hkr : 4-k ≤ r.length := by
    have q : 4 ≤ l.length + r.length := by omega
    simp only [k]
    omega
  have hLl : L.length = k := by simp [L, Nat.min_eq_left hkl]
  have hRl : R.length = 4-k := by simp [R, Nat.min_eq_left hkr]
  have hS : S.length = 6 := by
    change (c :: d :: (L ++ R)).length = 6
    simp only [List.length_cons, List.length_append, hLl, hRl]
    omega
  have hnd : S.Nodup :=
    dists.sublist (((List.take_sublist k l).append (List.take_sublist (4-k) r)).cons_cons d |>.cons_cons c)
  have get (i : Nat) (hi : i < 6) :
      f i = S[i]'(by omega) := by simp [f, List.getElem?_eq_getElem (by omega : i < S.length)]
  have hinj (i j : Nat) (hi : i < 6) (hj : j < 6) (he : f i = f j) : i = j := by
    rw [get i hi,get j hj] at he
    exact hnd.eq_of_getElem_eq (by omega) (by omega) he
  have fc : f 0 = c := rfl
  have fd : f 1 = d := rfl
  have pend (j : Nat) (hj : 2 ≤ j) (hj6 : j < 6) :
      f j ∈ L ++ R := by
    have hq : j-2 < (L ++ R).length := by simp [hLl,hRl]; omega
    have he : f j = (L ++ R)[j-2] := by
      obtain ⟨n,hn⟩ : ∃ n, j = n + 2 := ⟨j-2,by omega⟩
      subst j
      have hq' : n < (L ++ R).length := by omega
      simp [f,S,List.getElem?_eq_getElem hq']
    rw [he]
    exact List.getElem_mem hq
  have group (j : Nat) (hj : 2 ≤ j) (hj6 : j < 6) :
      if j < 2+k then f j ∈ l else f j ∈ r := by
    have p := pend j hj hj6
    have hq : j-2 < (L ++ R).length := by simp [hLl,hRl]; omega
    have he : f j = (L ++ R)[j-2] := by
      obtain ⟨n,hn⟩ : ∃ n, j = n + 2 := ⟨j-2,by omega⟩
      subst j
      have hq' : n < (L ++ R).length := by omega
      simp [f,S,List.getElem?_eq_getElem hq']
    by_cases hlt : j < 2+k
    · rw [ite_eq_left hlt, he, List.getElem_append_left (by omega : j-2 < L.length)]
      exact (List.take_sublist k l).subset (List.getElem_mem _)
    · rw [ite_eq_right hlt, he, List.getElem_append_right (by omega : L.length ≤ j-2)]
      exact (List.take_sublist (4-k) r).subset (List.getElem_mem _)
  have pend' (j : Nat) (hj : 2 ≤ j) (hj6 : j < 6) : f j ∈ l ++ r :=
    ((List.take_sublist k l).append (List.take_sublist (4-k) r)).subset (pend j hj hj6)
  have esymm (i j : Nat) : doubleEdge k i j = doubleEdge k j i := by
    simp only [doubleEdge, Nat.min_comm, Nat.max_comm]
  have sorted (i j : Nat) (hij : i ≤ j) (hj : j < 6) : B (f i) (f j) = doubleEdge k i j := by
    unfold doubleEdge
    rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hp
    · have e : i = 0 := by omega
      subst i
      simp [loop, show 1 < 2+k by omega]
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp [fc,fd,cd]
      · simp [loop, show 1 < 2+k by omega]
    · by_cases hjk : j < 2+k
      · have hf := group j hp hj
        rw [ite_eq_left hjk] at hf
        obtain ⟨ha,hb⟩ := left (f j) hf
        have hnot : ¬ 2+k ≤ j := by omega
        rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
        · simp [fc,ha,hp,hjk]
        · simp [fd,hb,hnot]
        · have he := indep (f i) (pend' i hi (by omega)) (f j) (pend' j hp hj)
          simp [he,show i ≠ 0 by omega,show i ≠ 1 by omega]
      · have hf := group j hp hj
        rw [ite_eq_right hjk] at hf
        obtain ⟨ha,hb⟩ := right (f j) hf
        have hle : 2+k ≤ j := by omega
        rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
        · simp [fc,ha,hjk,show j ≠ 1 by omega]
        · simp [fd,hb,hle,hj]
        · have he := indep (f i) (pend' i hi (by omega)) (f j) (pend' j hp hj)
          simp [he,show i ≠ 0 by omega,show i ≠ 1 by omega]
  apply doubleStar_forbidden free f hinj k hk
  intro i j hi hj
  by_cases h : i ≤ j
  · exact sorted i j h hj
  · rw [sym (f i) (f j), esymm i j]
    exact sorted j i (by omega) hi

#print axioms double_pendant_bound
end Wow199.ZeroMask

import DominatingStarSelected

namespace Wow199.ZeroMask
open Wow199.Zero Wow199.ZeroBridge
variable {V : Type}

theorem star_matrix {i j : Nat} (hi : i < 5) (hj : j < 5) :
    adj stars i j = ((i == 4 && j < 4) || (j == 4 && i < 4)) := by
  have h1 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  have h2 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem realizes_star_frame {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (c : V) (l : List V) (star : IsStar (fun x y => B x y = true) c l 4) :
    (l++[c]).length = 5 ∧ (l++[c]).Nodup ∧
      Realizes (fun x y => B x y = true) stars (lab c (l++[c])) := by
  obtain ⟨hl, hnd, hind, hc⟩ := star
  have hlen : (l++[c]).length = 5 := by simp [hl]
  have hnod : (l++[c]).Nodup := by
    refine List.nodup_append.mpr ⟨hnd,by simp,?_⟩
    intro x hx y hy e
    simp at hy
    subst y
    subst x
    have h := hc c hx
    simp [loop] at h
  let f := lab c (l++[c])
  have hf4 : f 4 = c := by rw [←hl]; exact lab_last
  have hmem (i : Nat) (hi : i < 4) : f i ∈ l := by
    change lab c (l++[c]) i ∈ l
    rw [lab_append_left (by omega)]
    exact lab_mem (by omega)
  refine ⟨hlen,hnod,?_⟩
  change Realizes (fun x y => B x y = true) stars f
  constructor
  · intro i j hi hj he
    change i < 5 at hi
    change j < 5 at hj
    exact lab_injective hnod (by omega) (by omega) he
  · intro i j hi hj
    change i < 5 at hi
    change j < 5 at hj
    rw [star_matrix hi hj]
    by_cases h4i : i = 4
    · subst i
      rw [hf4]
      by_cases h4j : j = 4
      · subst j
        simp [hf4,loop]
      · have h : j < 4 := by omega
        simp [hc (f j) (hmem j h),h]
    · have h : i < 4 := by omega
      by_cases h4j : j = 4
      · subst j
        rw [hf4,sym (f i) c]
        simp [hc (f i) (hmem i h),h]
      · have h' : j < 4 := by omega
        have hn := hind (f i) (hmem i h) (f j) (hmem j h')
        simp [h4i,h4j,hn]

end Wow199.ZeroMask

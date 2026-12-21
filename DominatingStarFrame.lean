import DominatingStarNoFive
import StarFrameEncoding

namespace Wow199.ZeroMask
open Wow199.Zero Wow199.ZeroBridge Wow199.K14
variable {V : Type}

theorem independence_bound_of_dominating_stars [DecidableEq V] {B : V → V → Bool}
    (free : SixTreeFree B) (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (dom : ∀ c l, IsStar (fun x y => B x y = true) c l 4 →
      Dominates (fun x y => B x y = true) c l)
    (existsStar : ∃ c l, IsStar (fun x y => B x y = true) c l 4)
    (W : List V) (hw : W.Nodup) (hi : Independent (fun x y => B x y = true) W) :
    W.length ≤ 4 := by
  by_cases h : W.length ≤ 4
  · exact h
  · exfalso
    obtain ⟨c,l,star⟩ := existsStar
    obtain ⟨hl,hn,real⟩ := realizes_star_frame sym loop c l star
    have sub := List.take_sublist 5 W
    exact no_independent_five_of_dominating_star free sym loop dom
      (l++[c]) c hl hn real (W.take 5)
      (by simp [List.length_take]; omega) (hw.sublist sub) (independent_mono hi sub.subset)

#print axioms realizes_star_frame
#print axioms independence_bound_of_dominating_stars
end Wow199.ZeroMask

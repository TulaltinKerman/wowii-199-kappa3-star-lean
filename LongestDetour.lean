import LongestSuccessors
import K14RemoteBoundary
namespace Wow199.Splice
open Wow199.K14
variable {V : Type} {B : V → V → Bool} {R : V → Prop}

theorem restricted_trans {x y z : V}
    (a : RestrictedReach B R x y) (b : RestrictedReach B R y z) :
    RestrictedReach B R x z := by
  induction b with
  | refl _ => exact a
  | step _ h e ih => exact .step ih h e

theorem restricted_left_mem {x y : V} (h : RestrictedReach B R x y) : R x := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem restricted_rev (sym : ∀ u v, B u v = B v u) {x y : V}
    (h : RestrictedReach B R x y) : RestrictedReach B R y x := by
  induction h with
  | refl hx => exact .refl _ hx
  | @step a b hR hb e ih =>
    have e' : B b a = true := (sym b a).trans e
    exact restricted_trans (.step (.refl b hb) hR.right_mem e') ih

theorem path_of_restricted {u v : V} (h : RestrictedReach B R u v) :
    ∃ p, VertexPath (fun x y => B x y = true) p ∧
      p.head? = some u ∧ p.getLast? = some v ∧ ∀ x ∈ p, R x := by
  classical
  induction h with
  | refl hx =>
    exact ⟨[u],⟨by simp,.one u⟩,rfl,rfl,by simpa using hx⟩
  | @step a b hR hb e ih =>
    obtain ⟨p,hp,ph,pt,pr⟩ := ih
    by_cases hmem : b ∈ p
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨p.take (i+1),vertexPath_take hp _,?_,?_,?_⟩
      · rwa [List.head?_take,ite_eq_right (by omega)]
      · rw [cut_last hi,he]
      · exact fun x hx => pr x ((List.take_sublist _ _).subset hx)
    · have pv : VertexPath (fun x y => B x y = true) [b] := ⟨by simp,.one b⟩
      have pb : Boundary (fun x y => B x y = true) p [b] := by
        intro x y hx hy
        rw [pt] at hx
        have ex : a=x := Option.some.inj hx
        have ey : b=y := Option.some.inj hy
        subst x; subst y
        exact e
      have pd : PieceDisjoint p [b] := by
        intro x hx y hy eq
        have eb : y=b := by simpa using hy
        exact hmem ((eq.trans eb) ▸ hx)
      refine ⟨p++[b],join hp pv pd pb,?_,List.getLast?_concat,?_⟩
      · simp [List.head?_append,ph]
      · intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact pr x hx
        · have he := List.mem_singleton.mp hx
          exact he.symm ▸ hb

theorem component_detour (sym : ∀ u v, B u v = B v u) {p : List V} {z u v : V}
    (uR : RestrictedReach B (fun x => x ∉ p) z u)
    (vR : RestrictedReach B (fun x => x ∉ p) z v) :
    ∃ q, VertexPath (fun x y => B x y = true) q ∧ q ≠ [] ∧
      PieceDisjoint p q ∧ q.head? = some u ∧ q.getLast? = some v := by
  have rr := restricted_trans (restricted_rev sym uR) vR
  obtain ⟨q,hq,head,last,notP⟩ := path_of_restricted rr
  have ne : q ≠ [] := by intro h; rw [h] at head; contradiction
  exact ⟨q,hq,ne,fun x hx y hy eq => notP y hy (eq ▸ hx),head,last⟩

#print axioms path_of_restricted
#print axioms component_detour
end Wow199.Splice

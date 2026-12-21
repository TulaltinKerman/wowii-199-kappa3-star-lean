import GrowFree
import ChooseRows
import PathPull
namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

variable {m n : Nat} {e : Bool} {p : Nat → Nat} {w t : List Pair}

def injectSlot (p g : Nat → Nat) (x : Nat) : Nat :=
  if x < 8 then p x else 8+g (x-8)

theorem injSlot (hp : Leaves p) {g : Nat → Nat} (hg : Function.Injective g) :
    Function.Injective (injectSlot p g) := by
  intro x y eq
  unfold injectSlot at eq
  split_ifs at eq with a b c
  · exact hp.inj eq
  · have := hp.lt (show 4 ≤ 8 by decide) a; omega
  · have := hp.lt (show 4 ≤ 8 by decide) c; omega
  · have := hg (Nat.add_left_cancel eq); omega

theorem noTreeOf (hp : Leaves p) (c : Candidate m n e w) (f : relates w t)
    (l : List Nat) (n6 : l.length = 6) (nd : (l.map slot).Nodup)
    (sub : ∀ x ∈ l, x < 8+2*t.length) (gr : grows (pack p m n e t) l = true) : False := by
  obtain ⟨ts,legal,small,g,inj,ok⟩ := projectedRows c f nd sub
  let F := injectSlot p g ∘ slot
  let G := roll (seed m n e)
  have len : G.length = 8 := seedLength
  have eqG : roll (seed m n e ++ ts) = ts.foldl add G := by rw [roll,List.foldl_append]; rfl
  have sm : ∀ u ∈ ts, u < 2^G.length := by rw [len]; exact small
  have good : Good G := seedGood c.left c.right
  have low (x : Nat) (hx : x < 8) : F x = p x := by simp [F,injectSlot,slot,hx]
  have high (x : Nat) (hx : 8 ≤ x) : F x = G.length + g ((x-8)/2) := by
    simp only [F,Function.comp_apply,slot,ite_eq_right (show ¬x<8 by omega),injectSlot,
      ite_eq_right (show ¬8+(x-8)/2<8 by omega),Nat.add_sub_cancel_left,len]
  have range (x : Nat) (hx : x ∈ l) : F x < (ts.foldl add G).length := by
    rw [addedLength]
    by_cases h : x < 8
    · rw [low x h,len]
      have := hp.lt (show 4 ≤ 8 by decide) h
      omega
    · rw [high x (by omega)]
      have := (ok x hx (by omega)).1
      omega
  have cross (x y : Nat) (h : x < 8) (hy : y ∈ l) (u : 8 ≤ y) :
      edge (pack p m n e t) x y = adj (ts.foldl add G) (F y) (F x) := by
    rw [crossEdge h u,low _ h,high _ u,addedLast (ok y hy u).1
      (by have := hp.lt (show 4 ≤ 8 by decide) h; omega),(ok y hy u).2]
  refine forbidden (f:=F) legal n6 gr ?_ (by rw [eqG]; exact range) ?_
  · rw [show F = injectSlot p g ∘ slot by rfl,←List.map_map]
    exact nd.map (injSlot hp inj)
  intro x hx y hy
  rw [eqG]
  by_cases a : x < 8
  · by_cases b : y < 8
    · rw [low x a,low y b,unchanged ts (by rw [len]; exact hp.lt (by decide) a)
        (by rw [len]; exact hp.lt (by decide) b)]
      exact seedEdge hp c.left c.right a b
    rw [(good.extend ts sm).sym _ (range x hx) _ (range y hy)]
    exact cross x y a hy (by omega)
  by_cases b : y < 8
  · rw [edgeSym]; exact cross y x b hx (by omega)
  rw [high x (by omega),high y (by omega),addedIndependent good sm
    (ok x hx (by omega)).1 (ok y hy (by omega)).1]
  rw [edge,upperEdge,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem frameOfCandidate (c : Candidate m n e w) (bad : ¬HasOrder (pool (seed m n e) w)) :
    ∃ v, Frame w.length v := by
  obtain ⟨p,t,hp,f,hi,hj,sort⟩ := normalize c
  rw [f.len]
  refine ⟨pack p m n e t,baseOf hp c.left c.right c.wide,⟨hi,hj⟩,allHits hp f c,sort,
    noTreeOf hp c f,?_⟩
  intro l perm _ ch
  exact bad (f.order (decoded hp c.left c.right l perm ch))

theorem partition (bad : FiniteGap) :
    (∃ v, Frame 3 v) ∨ (∃ v, Frame 4 v) ∨ (∃ v, Frame 5 v) := by
  obtain ⟨m,n,e,w,c,fail⟩ := bad
  have cases : w.length=3 ∨ w.length=4 ∨ w.length=5 := by have := c.size; omega
  have f := frameOfCandidate c fail
  rcases cases with h|h|h <;> rw [h] at f
  · exact .inl f
  · exact .inr (.inl f)
  · exact .inr (.inr f)

#print axioms frameOfCandidate
#print axioms partition
end Wow199.Resolution

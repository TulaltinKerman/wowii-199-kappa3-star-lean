import OneRemoteMaskRestriction
import StarFrameEncoding
import DominatingStarMaskBits

namespace Wow199.OneRemote
open Wow199.Zero Wow199.ZeroMask Wow199.ZeroBridge Wow199.K14
variable {V : Type}

/-- The seven vertices that seed the same-pair local model, in order:
four leaves, center, a remote witness, and a gateway seeing the first two leaves. -/
def pairFrame (a b d e c q p : V) : List V := [a,b,d,e,c,q,p]

private theorem lab_pair_frame (a b d e c q p : V) :
    let f := lab c (pairFrame a b d e c q p)
    f 0 = a ∧ f 1 = b ∧ f 2 = d ∧ f 3 = e ∧ f 4 = c ∧ f 5 = q ∧ f 6 = p :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem base_bounded : RowBounded (roll [0,51]) := by
  apply bounded_add
  · apply bounded_add stars 0 stars_bounded
    simp
  · intro j hj
    have hj' : 6 ≤ j := hj
    apply Nat.testBit_lt_two_pow
    have hz := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hj'
    omega

theorem realizes_pair_frame {B : V → V → Bool} (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) {a b d e c q p : V}
    (star : IsStar (fun x y => B x y = true) c [a,b,d,e] 4)
    (qFresh : q ∉ [a,b,d,e,c]) (pFresh : p ∉ [a,b,d,e,c,q])
    (qRemote : ∀ v ∈ ([a,b,d,e,c] : List V), B q v = false)
    (pa : B p a = true) (pb : B p b = true) (pd : B p d = false)
    (pe : B p e = false) (pc : B p c = true) (pq : B p q = true) :
    Realizes (fun x y => B x y = true) (roll [0,51]) (lab c (pairFrame a b d e c q p)) := by
  have star0 := (realizes_star_frame sym loop c [a,b,d,e] star).2.2
  have st : Realizes (fun x y => B x y = true) stars (lab c [a,b,d,e,c]) := star0
  have qr : Realizes (fun x y => B x y = true) (add stars 0) (lab c [a,b,d,e,c,q]) := by
    apply realize_snoc sym loop (by rfl) stars_bounded st qFresh
    · intro i hi
      simpa using qRemote (lab c [a,b,d,e,c] i) (lab_mem hi)
    · decide
  show Realizes (fun x y => B x y = true) (add (add stars 0) 51)
    (lab c ([a,b,d,e,c,q] ++ [p]))
  have qBound : RowBounded (add stars 0) := by
    apply bounded_add stars 0 stars_bounded
    simp
  apply realize_snoc sym loop (by rfl) qBound qr pFresh
  · intro i hi
    change i < 6 at hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pa
    · exact pb
    · exact pd
    · exact pe
    · exact pc
    · exact pq
  · decide

def hostMask (B : V → V → Bool) (x a b d e c : V) : Nat :=
  mask5 (B x a) (B x b) (B x d) (B x e) (B x c)

private theorem hostMask_nonzero {B : V → V → Bool} {x a b d e c : V}
    (contact : ∃ v ∈ ([a,b,d,e,c] : List V), B x v = true) :
    hostMask B x a b d e c ≠ 0 := by
  obtain ⟨v,hv,h⟩ := contact
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl <;>
    simp [hostMask,mask5,mask4,h] <;> omega

set_option maxHeartbeats 1500000 in
private theorem row7_bits (b0 b1 b2 b3 b4 b6 : Bool) (i : Nat) (hi : i < 7) :
    (mask5 b0 b1 b2 b3 b4 + (if b6 then 64 else 0)).testBit i =
      [b0,b1,b2,b3,b4,false,b6][i] := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b6 <;> rfl

theorem realizes_pair_frame_extension {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {x a b d e c q p : V}
    (base : Realizes (fun u v => B u v = true) (roll [0,51])
      (lab c (pairFrame a b d e c q p))) (fresh : x ∉ pairFrame a b d e c q p)
    (missq : B x q = false) :
    Realizes (fun u v => B u v = true)
      (roll [0,51,hostMask B x a b d e c + (if B x p then 64 else 0)])
      (lab c (pairFrame a b d e c q p ++ [x])) := by
  apply realize_snoc sym loop (by rfl) base_bounded base fresh
  · intro i hi
    have h := row7_bits (B x a) (B x b) (B x d) (B x e) (B x c) (B x p) i hi
    unfold hostMask
    rw [h]
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by change i < 7 at hi; omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact missq
  · have h : hostMask B x a b d e c < 32 := mask5_bound _ _ _ _ _
    apply Nat.testBit_lt_two_pow
    change hostMask B x a b d e c + (if B x p then 64 else 0) < 128
    split <;> omega

theorem pair_gateway_mask_rule_in_host {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {x a b d e c q p : V}
    (star : IsStar (fun u v => B u v = true) c [a,b,d,e] 4)
    (qFresh : q ∉ [a,b,d,e,c]) (pFresh : p ∉ [a,b,d,e,c,q])
    (qRemote : ∀ v ∈ ([a,b,d,e,c] : List V), B q v = false)
    (pa : B p a = true) (pb : B p b = true) (pd : B p d = false)
    (pe : B p e = false) (pc : B p c = true) (pq : B p q = true)
    (fresh : x ∉ pairFrame a b d e c q p)
    (contact : ∃ v ∈ ([a,b,d,e,c] : List V), B x v = true)
    (missq : B x q = false) :
    hostMask B x a b d e c + (if B x p then 64 else 0) ∈ legalSingle := by
  let m := hostMask B x a b d e c
  have mb : m < 32 := mask5_bound (B x a) (B x b) (B x d) (B x e) (B x c) 
  have mn : m ≠ 0 := hostMask_nonzero contact
  have st : Realizes (fun u v => B u v = true) stars (lab c [a,b,d,e,c]) :=
    (realizes_star_frame sym loop c [a,b,d,e] star).2.2
  have emb1 : Realizes (fun u v => B u v = true) (roll [m]) (lab c [a,b,d,e,c,x]) := by
    apply realize_snoc sym loop (by rfl) stars_bounded st
    · intro hh
      exact fresh (by simpa [pairFrame] using (List.mem_append_left [q,p] hh))
    · intro i hi
      have h := mask5_bits (B x a) (B x b) (B x d) (B x e) (B x c) i hi
      change B x (lab c [a,b,d,e,c] i) = (hostMask B x a b d e c).testBit i
      unfold hostMask
      rw [h]
      have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by change i < 5 at hi; omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> rfl
    · exact Nat.testBit_lt_two_pow mb
  have base := realizes_pair_frame sym loop star qFresh pFresh qRemote pa pb pd pe pc pq
  have emb2 := realizes_pair_frame_extension sym loop base fresh missq
  exact allowed_single_mask mb mn (B x p) free emb1 emb2

theorem missing_pair_gateway_masks_in_host {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {x a b d e c q p : V}
    (star : IsStar (fun u v => B u v = true) c [a,b,d,e] 4)
    (qFresh : q ∉ [a,b,d,e,c]) (pFresh : p ∉ [a,b,d,e,c,q])
    (qRemote : ∀ v ∈ ([a,b,d,e,c] : List V), B q v = false)
    (pa : B p a = true) (pb : B p b = true) (pd : B p d = false)
    (pe : B p e = false) (pc : B p c = true) (pq : B p q = true)
    (fresh : x ∉ pairFrame a b d e c q p)
    (contact : ∃ v ∈ ([a,b,d,e,c] : List V), B x v = true)
    (missq : B x q = false) (missp : B x p = false) :
    hostMask B x a b d e c ∈ ([3,12,20,23,24,27,28] : List Nat) := by
  have good := pair_gateway_mask_rule_in_host sym loop free star qFresh pFresh qRemote
    pa pb pd pe pc pq fresh contact missq
  simp [missp] at good
  exact missing_gateway_row good (by
    have h := mask5_bound (B x a) (B x b) (B x d) (B x e) (B x c)
    exact Nat.lt_trans h (by decide))

/-- These five star-contact types cannot meet any same-pair gateway
at which the local row is legal. -/
theorem fixed_types_never_touch {m : Nat} {t : Bool}
    (hm : m ∈ ([3,12,20,24,28] : List Nat))
    (legal : m + (if t then 64 else 0) ∈ legalSingle) :
    t = false := by
  cases t
  · rfl
  · exfalso
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    all_goals revert legal; decide

#print axioms realizes_pair_frame
#print axioms realizes_pair_frame_extension
#print axioms pair_gateway_mask_rule_in_host
#print axioms missing_pair_gateway_masks_in_host
#print axioms fixed_types_never_touch
end Wow199.OneRemote

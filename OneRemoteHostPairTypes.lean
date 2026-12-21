import OneRemoteHostRows
import HostInducedEncoding

namespace Wow199.OneRemote
open Wow199.Zero Wow199.ZeroMask Wow199.LocalBits Wow199.ZeroBridge Wow199.K14
variable {V : Type}

private theorem row7_arithmetic (b0 b1 b2 b3 b4 b6 : Bool) :
    rowOf [b0,b1,b2,b3,b4,false,b6] =
      mask5 b0 b1 b2 b3 b4 + (if b6 then 64 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b6 <;> rfl

private theorem row8_arithmetic (b0 b1 b2 b3 b4 b6 b7 : Bool) :
    rowOf [b0,b1,b2,b3,b4,false,b6,b7] =
      mask5 b0 b1 b2 b3 b4 + (if b6 then 64 else 0) + (if b7 then 128 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b6 <;> cases b7 <;> rfl

theorem opposite_types_in_host {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {u v a b d e c q p : V}
    (base : Realizes (fun x y => B x y = true) (roll [0,51])
      (lab c (pairFrame a b d e c q p)))
    (uf : u ∉ pairFrame a b d e c q p) (vf : v ∉ pairFrame a b d e c q p)
    (ne : v ≠ u) (uq : B u q = false) (vq : B v q = false)
    (um : hostMask B u a b d e c = 23) (vm : hostMask B v a b d e c = 27) :
    B u v = (B u p == B v p) := by
  let S := pairFrame a b d e c q p
  let g := roll [0,51]
  have r1 : hostRow B S u = 23 + (if B u p then 64 else 0) := by
    change rowOf [B u a,B u b,B u d,B u e,B u c,B u q,B u p] = _
    rw [uq,row7_arithmetic]
    change hostMask B u a b d e c + _ = _
    rw [um]
  have r2 : hostRow B (S++[u]) v =
      27 + (if B v p then 64 else 0) + (if B v u then 128 else 0) := by
    change rowOf [B v a,B v b,B v d,B v e,B v c,B v q,B v p,B v u] = _
    rw [vq,row8_arithmetic]
    change hostMask B v a b d e c + _ + _ = _
    rw [vm]
  have bd : RowBounded g := base_bounded
  obtain ⟨her,heb,hel⟩ := hostRow_realizes_snoc sym loop (by rfl : S.length = g.length) bd base uf
  have vFresh : v ∉ S++[u] := by simp [vf,ne,S]
  have emb := (hostRow_realizes_snoc sym loop hel heb her vFresh).1
  rw [r2,r1] at emb
  rw [sym u v]
  exact opposite_types_edge_iff_contact_agrees (B u p) (B v p) (B v u) free emb

/-- Two distinct vertices of the same listed type cannot both miss this
gateway unless they are adjacent. This supplies both the clique and the
common-missed-gateway exclusions in the paper proof. -/
theorem same_type_common_miss_forces_edge {B : V → V → Bool}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {u v a b d e c q p : V}
    (base : Realizes (fun x y => B x y = true) (roll [0,51])
      (lab c (pairFrame a b d e c q p)))
    (uf : u ∉ pairFrame a b d e c q p) (vf : v ∉ pairFrame a b d e c q p)
    (ne : v ≠ u) (uq : B u q = false) (vq : B v q = false)
    (up : B u p = false) (vp : B v p = false)
    {m : Nat} (hm : m ∈ ([3,12,20,23,24,27] : List Nat))
    (um : hostMask B u a b d e c = m) (vm : hostMask B v a b d e c = m) :
    B u v = true := by
  cases edge : B u v
  · exfalso
    have euv : B v u = false := (sym v u).trans edge
    let S := pairFrame a b d e c q p
    let g := roll [0,51]
    have r1 : hostRow B S u = m := by
      change rowOf [B u a,B u b,B u d,B u e,B u c,B u q,B u p] = _
      rw [uq,row7_arithmetic,up]
      exact um
    have r2 : hostRow B (S++[u]) v = m := by
      change rowOf [B v a,B v b,B v d,B v e,B v c,B v q,B v p,B v u] = _
      rw [vq,row8_arithmetic,vp,euv]
      exact vm
    obtain ⟨her,heb,hel⟩ := hostRow_realizes_snoc sym loop
      (by rfl : S.length = g.length) (show RowBounded g from base_bounded) base uf
    have vFresh : v ∉ S++[u] := by simp [vf,ne,S]
    have emb := (hostRow_realizes_snoc sym loop hel heb her vFresh).1
    rw [r2,r1] at emb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact no_realization_of_certificate free witness_50 emb
    · exact no_realization_of_certificate free witness_51 emb
    · exact no_realization_of_certificate free witness_52 emb
    · exact no_realization_of_certificate free witness_54 emb
    · exact no_realization_of_certificate free witness_53 emb
    · exact no_realization_of_certificate free witness_55 emb
  · rfl

#print axioms opposite_types_in_host
#print axioms same_type_common_miss_forces_edge
end Wow199.OneRemote

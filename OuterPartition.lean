import ExceptionalExterior

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {c i j s t z : V}

def OuterMask (B : V → V → Bool) (c i j s t : V) (n : Nat) (x : V) : Prop :=
  PairExterior B [i,j,s,t,c] x ∧ ¬ PairF B [i,j,s,t,c] x ∧ hostMask B x i j s t c = n

theorem outer_partition (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    {x : V} (ho : x ∉ [i,j,s,t,c]) (hr : ¬ StarRemote B [i,j,s,t,c] x)
    (hg : ¬ StarGateway B [i,j,s,t,c] x) (hf : ¬ PairF B [i,j,s,t,c] x) :
    ∃ n ∈ ([3,12,20,23,24,27,28] : List Nat), OuterMask B c i j s t n x := by
  have ext : PairExterior B [i,j,s,t,c] x := ⟨ho,hr,hg⟩
  exact ⟨_,(exterior_masks sym loop free star pair ext hf).1,ext,hf,rfl⟩

theorem outer_mask_disjoint {x : V} {m n : Nat}
    (xm : OuterMask B c i j s t m x) (xn : OuterMask B c i j s t n x) :
    m = n := xm.2.2.symm.trans xn.2.2

theorem outer_misses_gateway {m : Nat} {x p : V}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (hx : OuterMask B c i j s t m x) (hp : StarGateway B [i,j,s,t,c] p)
    (hm : m ∈ ([3,12,20,24,28] : List Nat)) : B x p = false :=
  fixed_types_never_touch (show hostMask B x i j s t c ∈ _ from hx.2.2.symm ▸ hm)
    (exterior_row sym loop free star pair hx.1 hp)

theorem outer_omits_some_gateway {m : Nat} {x : V}
    (hx : OuterMask B c i j s t m x) :
    ∃ p, StarGateway B [i,j,s,t,c] p ∧ B x p = false := by
  classical
  by_cases h : ∃ p, StarGateway B [i,j,s,t,c] p ∧ B x p = false
  · exact h
  · exfalso
    apply hx.2.1
    refine ⟨hx.1,?_⟩
    intro p hp
    cases hB : B x p
    · exact (h ⟨p,hp,hB⟩).elim
    · rfl

theorem star_mask_bits {x : V} {m : Nat} (h : hostMask B x i j s t c = m) :
    B x i = m.testBit 0 ∧ B x j = m.testBit 1 ∧ B x s = m.testBit 2 ∧
      B x t = m.testBit 3 ∧ B x c = m.testBit 4 := by
  have h0 (b : Nat) (hb : b < 5) := mask5_bits (B x i) (B x j) (B x s) (B x t) (B x c) b hb
  change mask5 _ _ _ _ _ = m at h
  rw [h] at h0
  exact ⟨(h0 0 (by decide)).symm,(h0 1 (by decide)).symm,(h0 2 (by decide)).symm,
    (h0 3 (by decide)).symm,(h0 4 (by decide)).symm⟩


theorem outer_projections (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (rz : StarRemote B [i,j,s,t,c] z) :
    (∀ x y m, x ≠ y → m ∈ ([3,12,20,24] : List Nat) →
      OuterMask B c i j s t m x → OuterMask B c i j s t m y → B x y = true) ∧
    (∀ x y m, m ∈ ([20,24,28] : List Nat) →
      OuterMask B c i j s t 3 x → OuterMask B c i j s t m y → B x y = false) ∧
    (∀ x y m, m ∈ ([3,12,20,24,28] : List Nat) →
      OuterMask B c i j s t 23 x → OuterMask B c i j s t m y →
      (m ≠ 3 ∧ m ≠ 12 ∧ m ≠ 28) ∧
      (m = 20 → B x y = true) ∧ (m = 24 → B x y = false)) ∧
    (∀ x y m, m ∈ ([3,12,20,24,28] : List Nat) →
      OuterMask B c i j s t 27 x → OuterMask B c i j s t m y →
      (m ≠ 3 ∧ m ≠ 12 ∧ m ≠ 28) ∧
      (m = 24 → B x y = true) ∧ (m = 20 → B x y = false)) := by
  have cn : ¬ StarRemote B [i,j,s,t,c] c := fun h => h.1 (by simp)
  have cb : ¬ StarGateway B [i,j,s,t,c] c := by
    rintro ⟨_,q,qr,e⟩
    rw [qr.2 c (by simp)] at e
    contradiction
  obtain ⟨p,_,_,hp,_,_,_,_,_⟩ := boundary_has_three B conn (StarRemote B [i,j,s,t,c]) z c rz cn cb
  refine ⟨?_,?_,?_,?_⟩
  · intro x y m ne hm hx hy
    exact ordinary_three_cliques sym loop free star pair hp hx.1 hy.1 ne hm hx.2.2 hy.2.2
  · intro x y m hm hx hy
    exact ordinary_A_anticomplete sym loop free star pair hp hx.1 hy.1 hx.2.2 (hy.2.2.symm ▸ hm)
  · intro x y m hm hx hy
    obtain ⟨q,hq,miss⟩ := outer_omits_some_gateway hx
    exact exceptional_left_rules sym loop free star pair hq hx.1 hy.1 miss hx.2.2 hm hy.2.2
  · intro x y m hm hx hy
    obtain ⟨q,hq,miss⟩ := outer_omits_some_gateway hx
    exact exceptional_right_rules sym loop free star pair hq hx.1 hy.1 miss hx.2.2 hm hy.2.2

#print axioms outer_partition
#print axioms outer_projections
#print axioms star_mask_bits
end Wow199.Splice

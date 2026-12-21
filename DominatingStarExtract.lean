import DominatingStarReduced
import DominatingStarSelected
import DominatingStarMaskBits

namespace Wow199.ZeroMask
open Wow199.Zero
variable {V : Type}

theorem complementary_in_negative {z D P} (cnt : Counts z D P)
    (hm : ∀ a ∈ D, a ∈ negativeMasks)
    (hp : D.Pairwise (fun a b => compatible a b = true)) :
    ∃ a, a ∈ pairs ∧ a ∈ D ∧ (15-a) ∈ D := by
  have hd2 := count_neg_le_two cnt
  have hd3 := negative_at_most_three D hm hp hd2
  have hs := cnt.size
  have hmax := cnt.maxP
  have hz : z = false := by
    cases z
    · rfl
    · have h0 := cnt.centerNoP rfl
      simp [h0] at hs
      omega
  simp [hz] at hs
  by_cases hP : P.length = 2
  · have hD : D.length = 3 := by omega
    have h := complementary_pair_and_full D hD hm hp hd2
    obtain ⟨a,ha,h2⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨haD,hbD⟩ := Bool.and_eq_true_iff.mp h2
    exact ⟨a,ha,List.contains_iff_mem.mp haD,List.contains_iff_mem.mp hbD⟩
  · have hP' : P.length = 3 := by omega
    have hD : D.length = 2 := by omega
    have hd1 : ∀ i ∈ leaves, degree D i ≤ 1 := by
      intro i hi
      by_cases hd : 0 < degree D i
      · have h1 := cnt.ordinaryCap i hi hd
        have h2 := cnt.oppositeCap i hi hd
        omega
      · omega
    have h := complementary_pair D hD hm hp hd1
    cases D with
    | nil => simp at hD
    | cons a tail =>
      cases tail with
      | nil => simp at hD
      | cons b tail =>
        have ht : tail.length = 0 := by change tail.length+1+1=2 at hD; omega
        have ht' := List.eq_nil_iff_length_eq_zero.mpr ht
        subst tail
        have hh := Bool.and_eq_true_iff.mp h
        have hab : a+b=15 := beq_iff_eq.mp hh.2
        have hb : 15-a=b := by omega
        exact ⟨a,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hh.1).1,by simp,by simp [hb]⟩

def lc (B : V → V → Bool) (d : V) (S : List V) (x : V) : Nat :=
  mask4 (B x (lab d S 0)) (B x (lab d S 1)) (B x (lab d S 2)) (B x (lab d S 3))

def sc (B : V → V → Bool) (d : V) (S : List V) (x : V) : Nat :=
  mask5 (B x (lab d S 0)) (B x (lab d S 1)) (B x (lab d S 2)) (B x (lab d S 3))
    (B x (lab d S 4))

theorem lc_bit (B : V → V → Bool) (d : V) (S : List V) (x : V) (i : Nat) (hi : i < 4) :
    (lc B d S x).testBit i = B x (lab d S i) := by
  rw [lc, mask4_bits _ _ _ _ i hi]
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem sc_bit (B : V → V → Bool) (d : V) (S : List V) (x : V) (i : Nat) (hi : i < 5) :
    (sc B d S x).testBit i = B x (lab d S i) := by
  rw [sc, mask5_bits _ _ _ _ _ i hi]
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem complementary_hit (a : Nat) (ha : a ∈ pairs) (i : Nat) (hi : i < 4) :
    a.testBit i = true ∨ (15-a).testBit i = true := by
  have h : pairs.all (fun a =>
    (List.range 4).all (fun i => a.testBit i || (15-a).testBit i)) = true := by decide
  exact Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ha) i
    (List.mem_range.mpr hi))

theorem complementary_neq (a : Nat) : a ≠ 15-a := by omega

#print axioms complementary_in_negative
#print axioms sc_bit
#print axioms complementary_hit
end Wow199.ZeroMask

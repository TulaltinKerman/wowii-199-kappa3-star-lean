import DominatingStarReduced
import DominatingStarPositiveWitness
import DominatingStarRepeat

namespace Wow199.ZeroMask
open Wow199.Zero Wow199.ZeroBridge
variable {V : Type}

def Repeats (l : List Nat) (a : Nat) : Prop :=
  ∃ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
    i ≠ j ∧ l[i] = a ∧ l[j] = a

theorem repeats_of_not_nodup {l : List Nat} (h : ¬ l.Nodup) :
    ∃ a, a ∈ l ∧ Repeats l a := by
  classical
  by_cases ex : ∃ a, a ∈ l ∧ Repeats l a
  · exact ex
  · exfalso
    apply h
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    by_cases hij : i = j
    · exact hij
    · exact False.elim (ex ⟨l[i],List.getElem_mem hi,i,j,hi,hj,hij,rfl,eq.symm⟩)

private theorem pair_complement (a : Nat) (ha : a ∈ pairs) :
    15-a ∈ pairs := by
  have h : pairs.all (fun a => pairs.contains (15-a)) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)

/-- Only the selected vertices are needed for the local witness arguments.
This structure separates the host graph's incidence-extraction obligation
from the small certificate computations. -/
structure PositiveEmbeddings (B : V → V → Bool) (D P : List Nat) : Prop where
  bound : ∀ p ∈ P, p < 16
  atPairs : ∀ a ∈ pairs, a ∈ D → 15-a ∈ D → ∀ p ∈ P,
    ∃ f, Realizes (fun x y => B x y = true) (roll [a,15-a,16+p]) f
  withFullD : ∀ a ∈ pairs, a ∈ D → a ∈ P → 15 ∈ D →
    ∃ f, Realizes (fun x y => B x y = true) (roll [a,16+a,15]) f
  withFullP : ∀ a ∈ pairs, a ∈ D → a ∈ P → 15 ∈ P →
    ∃ f, Realizes (fun x y => B x y = true) (roll [a,16+a,31]) f
  duplicate : ∀ a ∈ pairs, a ∈ D → Repeats P a →
    ∃ f, Realizes (fun x y => B x y = true) (roll [a,16+a,16+a]) f

theorem positiveRules_of_embeddings {B : V → V → Bool} {D P : List Nat}
    (hf : Wow199.K14.SixTreeFree B) (dat : PositiveEmbeddings B D P) :
    PositiveRules D P := by
  constructor
  · intro a ha haD hbD p hp
    obtain ⟨f, hf'⟩ := dat.atPairs a ha haD hbD p hp
    exact pos_mask_of_realization ha (dat.bound p hp) hf hf'
  · intro a ha haD hbD p hp pair
    have hpa : p ∈ pairs := by rcases pair with rfl | rfl; exact ha; exact pair_complement a ha
    have hpD : p ∈ D := by rcases pair with rfl | rfl; exact haD; exact hbD
    constructor
    · intro ht
      obtain ⟨f,d⟩ := dat.withFullD p hpa hpD hp ht
      exact no_full_of_realization hpa (Or.inl rfl) hf d
    · intro ht
      obtain ⟨f,d⟩ := dat.withFullP p hpa hpD hp ht
      exact no_full_of_realization hpa (Or.inr rfl) hf d

theorem no_zero_case_data {B : V → V → Bool} {z D P}
    (hf : Wow199.K14.SixTreeFree B)
    (sym : ∀ i j, B i j = true → B j i = true) (irr : ∀ i, B i i ≠ true)
    (dom : ∀ c l, IsStar (fun x y => B x y = true) c l 4 →
      Dominates (fun x y => B x y = true) c l)
    (cnt : Counts z D P) (dat : PositiveEmbeddings B D P)
    (hmask : ∀ a ∈ D, a ∈ negativeMasks)
    (hpair : D.Pairwise (fun a b => compatible a b = true)) : False := by
  obtain ⟨a,ha,haD,hbD,_,hs,hnd⟩ := repeated_pair_forced cnt
    (positiveRules_of_embeddings hf dat) hmask hpair
  obtain ⟨p,hp,hr⟩ := repeats_of_not_nodup hnd
  have hpPairs : p ∈ pairs := by
    rcases hs p hp with rfl | rfl
    · exact ha
    · exact pair_complement a ha
  have hpD : p ∈ D := by
    rcases hs p hp with rfl | rfl
    · exact haD
    · exact hbD
  obtain ⟨f,hreal⟩ := dat.duplicate p hpPairs hpD hr
  exact no_realized_duplicate_mask hpPairs sym irr dom hreal

#print axioms repeats_of_not_nodup
#print axioms positiveRules_of_embeddings
#print axioms no_zero_case_data
end Wow199.ZeroMask

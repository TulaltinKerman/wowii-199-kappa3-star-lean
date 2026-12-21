import DominatingStarNeg
import DominatingStarLift
namespace Wow199.ZeroMask
open Wow199.Zero Wow199.ZeroBridge

theorem duplicate_masks_create_remote_star :
    pairs.all (fun a => hasRemoteStar (roll [a,16+a,16+a])) = true := by
  decide +kernel

theorem no_realized_duplicate_mask {V : Type} {E : V → V → Prop} {f : Nat → V}
    {a : Nat} (ha : a ∈ pairs)
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (hd : ∀ c l, IsStar E c l 4 → Dominates E c l)
    (hr : Realizes E (roll [a,16+a,16+a]) f) : False := by
  have hh := List.all_eq_true.mp duplicate_masks_create_remote_star a ha
  obtain ⟨c,l,hs,hn⟩ := hasRemoteStar_sound sym irr hr hh
  exact hn (hd c l hs)

#print axioms duplicate_masks_create_remote_star
#print axioms no_realized_duplicate_mask
end Wow199.ZeroMask

import GatewayDichotomy
import NonemptyExceptionalHost

namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}

private theorem permute_star {c : V} {l r : List V}
    (star : IsStar (EdgeOf B) c l 4) (p : l.Perm r) : IsStar (EdgeOf B) c r 4 :=
  ⟨p.length_eq.symm.trans star.1,p.nodup_iff.mp star.2.1,
    fun x hx y hy => star.2.2.1 x (p.mem_iff.mpr hx) y (p.mem_iff.mpr hy),
    fun x hx => star.2.2.2 x (p.mem_iff.mpr hx)⟩

private theorem gatewayBits {c i j s t x : V} {m : Nat}
    (h : gatewayMask B c i j s t x = m) :
    B c x = m.testBit 0 ∧ B i x = m.testBit 1 ∧ B j x = m.testBit 2 ∧
      B s x = m.testBit 3 ∧ B t x = m.testBit 4 := by
  have h0 (k : Nat) (hk : k < 5) := encodeMask_bit (fun n => B (lab c [c,i,j,s,t] n) x) k hk
  change encodeMask _ = m at h
  rw [h] at h0
  exact ⟨(h0 0 (by decide)).symm,(h0 1 (by decide)).symm,(h0 2 (by decide)).symm,
    (h0 3 (by decide)).symm,(h0 4 (by decide)).symm⟩

theorem traceable_of_constant_pair_mask [DecidableEq V] (univ : List V)
    (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t z : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    {m : Nat} (hm : m ∈ pairMasks)
    (constant : ∀ p, StarGateway B [i,j,s,t,c] p → gatewayMask B c i j s t p = m) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  have solve {a b d e : V} (p : ([i,j,s,t] : List V).Perm [a,b,d,e])
      (rule : ∀ x, StarGateway B [i,j,s,t,c] x →
        B a x = true ∧ B b x = true ∧ B d x = false ∧ B e x = false ∧ B c x = true) :
      ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
    have pp : ([i,j,s,t,c] : List V).Perm [a,b,d,e,c] := p.append_right [c]
    have r (v : V) := remote_perm (B := B) pp v
    apply traceable_same_pair_from_star univ nd all sym loop free conn (permute_star star p)
      ((r z).mp rz)
    intro x hx
    obtain ⟨a',b',d',e',c'⟩ := rule x ((gateway_perm pp x).mpr hx)
    exact ⟨(sym x a).trans a',(sym x b).trans b',(sym x d).trans d',
      (sym x e).trans e',(sym x c).trans c'⟩
  simp only [pairMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · apply solve (List.Perm.refl _)
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨b,d,e,f,a⟩
  · apply solve ((List.Perm.swap s j [t]).cons i)
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨b,e,d,f,a⟩
  · apply solve ((List.perm_middle (a := i) (l₁ := [j,s]) (l₂ := [t])).symm)
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨d,e,b,f,a⟩
  · apply solve ((List.perm_middle (a := t) (l₁ := [j,s]) (l₂ := [])).cons i)
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨b,f,d,e,a⟩
  · apply solve (show ([i,j,s,t] : List V).Perm [j,t,i,s] from
      (List.Perm.swap j i [s,t]).trans ((List.perm_middle (a := t) (l₁ := [i,s]) (l₂ := [])).cons j))
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨d,f,b,e,a⟩
  · apply solve (show ([i,j,s,t] : List V).Perm [s,t,i,j] from
      List.perm_append_comm (l₁ := [i,j]) (l₂ := [s,t]))
    intro x hx; obtain ⟨a,b,d,e,f⟩ := gatewayBits (constant x hx)
    exact ⟨e,f,b,d,a⟩

/-- Reduce the general one-remote case to two distinct gateways covering
at least three leaves. The complementary branch is now a proved path. -/
theorem traceable_or_wide_gateway_pair [DecidableEq V] (univ : List V)
    (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t z : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l) ∨
    (∃ p r, StarGateway B [i,j,s,t,c] p ∧ StarGateway B [i,j,s,t,c] r ∧ p ≠ r ∧
      3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) := by
  rcases gateway_pair_dichotomy sym loop free conn star rz with h | h
  · obtain ⟨m,hm,con⟩ := h
    exact Or.inl (traceable_of_constant_pair_mask univ nd all sym loop free conn star rz hm con)
  · exact Or.inr h

#print axioms traceable_of_constant_pair_mask
#print axioms traceable_or_wide_gateway_pair
end Wow199.Splice

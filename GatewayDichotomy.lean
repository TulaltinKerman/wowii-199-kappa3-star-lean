import GatewaySignatures

namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}

def leafCount (n : Nat) : Nat :=
  (if n.testBit 1 then 1 else 0) + (if n.testBit 2 then 1 else 0) +
  (if n.testBit 3 then 1 else 0) + (if n.testBit 4 then 1 else 0)

set_option maxHeartbeats 1500000 in
theorem narrow_legal_union {a b : Nat} (ha : a ∈ masks) (hb : b ∈ masks)
    (h : leafCount (a ||| b) < 3) :
    a = b ∧ a ∈ pairMasks := by
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert h <;> decide

def gatewayMask (B : V → V → Bool) (c i j s t p : V) : Nat :=
  encodeMask fun n => B (lab c [c,i,j,s,t] n) p

/-- If the gates are not all of one allowed positive pair type, there
are two distinct gates whose leaf masks cover at least three leaves. -/
theorem gateway_pair_dichotomy (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t z : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z) :
    (∃ m ∈ pairMasks, ∀ p, StarGateway B [i,j,s,t,c] p → gatewayMask B c i j s t p = m) ∨
    (∃ p r, StarGateway B [i,j,s,t,c] p ∧ StarGateway B [i,j,s,t,c] r ∧ p ≠ r ∧
      3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) := by
  classical
  have noR : ¬ StarRemote B [i,j,s,t,c] c := fun h => h.1 (by simp)
  have noB : ¬ StarGateway B [i,j,s,t,c] c := by
    rintro ⟨_,q,hq,e⟩
    rw [hq.2 c (by simp)] at e
    contradiction
  obtain ⟨p,r,_,hp,hr,_,ne,_,_⟩ := boundary_has_three B conn (StarRemote B [i,j,s,t,c])
    z c rz noR noB
  have masked (x : V) (hx : StarGateway B [i,j,s,t,c] x) : gatewayMask B c i j s t x ∈ masks := by
    obtain ⟨q,hq,e⟩ := hx.2
    exact (gateway_signature_from_star sym loop free star hx hq e).1
  by_cases wide : ∃ p r, StarGateway B [i,j,s,t,c] p ∧ StarGateway B [i,j,s,t,c] r ∧ p ≠ r ∧
      3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)
  · exact Or.inr wide
  have narrow (u v : V) (hu : StarGateway B [i,j,s,t,c] u)
      (hv : StarGateway B [i,j,s,t,c] v) (ne : u ≠ v) :=
    narrow_legal_union (masked u hu) (masked v hv) (show leafCount
      (gatewayMask B c i j s t u ||| gatewayMask B c i j s t v) < 3 from
        Nat.lt_of_not_ge (fun e => wide ⟨u,v,hu,hv,ne,e⟩))
  refine Or.inl ⟨gatewayMask B c i j s t p,(narrow p r hp hr ne).2,?_⟩
  intro u hu
  by_cases eq : u = p
  · rw [eq]
  · exact (narrow u p hu hp eq).1

#print axioms gateway_pair_dichotomy
end Wow199.Splice

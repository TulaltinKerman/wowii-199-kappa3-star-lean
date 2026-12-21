import PairHostFromStar

namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}

private def gatewaySlot (n : Nat) : Nat := if n = 7 then 6 else n

/-- Apply the checked gateway structure theorem to a gateway selected
directly from the actual star's remote boundary. -/
theorem gateway_signature_from_star (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {c i j s t p q : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hp : StarGateway B [i,j,s,t,c] p)
    (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) :
    encodeMask (fun n => B (lab c [c,i,j,s,t] n) p) ∈ masks ∧
    (∀ v, StarRemote B [i,j,s,t,c] v →
      (B p v = true ↔ RestrictedReach B (StarRemote B [i,j,s,t,c]) q v)) ∧
    (∀ v w, RestrictedReach B (StarRemote B [i,j,s,t,c]) q v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) q w → v ≠ w → B v w = true) := by
  let S : List V := [c,i,j,s,t]
  let L : List V := [c,i,j,s,t,p,q]
  let f (n : Nat) : V := lab c L (gatewaySlot n)
  have cnot : c ∉ [i,j,s,t] := by
    intro h
    have e := star.2.2.2 c h
    simp [EdgeOf,loop] at e
  have pnot : p ∉ S := by
    intro h
    have h' : p ∈ [i,j,s,t,c] := by
      simp [S] at h ⊢; rcases h with a|a|a|a|a <;> simp [a]
    rw [hq.2 p h'] at qp
    contradiction
  have qnot : q ∉ S := by
    intro h
    apply hq.1
    simp [S] at h ⊢; rcases h with a|a|a|a|a <;> simp [a]
  have pq : p ≠ q := fun e => hp.1 (e.symm ▸ hq)
  have nd : L.Nodup := by
    change (S++[p,q]).Nodup
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨cnot,star.2.1⟩,by simp [pq],?_⟩
    intro x hx y hy e
    subst x
    simp at hy
    rcases hy with rfl|rfl
    · exact pnot hx
    · exact qnot hx
  have f5 : f 5 = p := rfl
  have root (n : Nat) (h : n < 5) : f n = lab c S n := by
    change lab c (S++[p,q]) (gatewaySlot n) = lab c S n
    rw [show gatewaySlot n = n from by simp [gatewaySlot, show n ≠ 7 by omega]]
    exact lab_append_left (by simpa [S] using h)
  have fl (n : Nat) (hn : 0 < n) (hn5 : n < 5) : f n ∈ [i,j,s,t] := by
    have h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> simp [f,L,gatewaySlot,lab]
  have fm (n : Nat) (h : n < 5) : f n ∈ [i,j,s,t,c] := by
    by_cases e : n = 0
    · subst n; simp [f,L,gatewaySlot,lab]
    · have fr := fl n (by omega) h
      exact List.mem_append_left [c] fr
  have di : GatewayIncidence B f := by
    refine ⟨sym,loop,?_,?_,?_,?_,?_,(sym p q).trans qp⟩
    · intro a b ha hb hab
      have ha' : a < 8 ∧ a ≠ 6 := of_decide_eq_true ha
      have hb' : b < 8 ∧ b ≠ 6 := of_decide_eq_true hb
      have h : gatewaySlot a = gatewaySlot b := lab_injective nd
        (by change gatewaySlot a < 7; unfold gatewaySlot; split <;> omega)
        (by change gatewaySlot b < 7; unfold gatewaySlot; split <;> omega) hab
      unfold gatewaySlot at h
      split at h <;> split at h <;> omega
    · intro a ha h5
      exact star.2.2.2 _ (fl a ha h5)
    · intro a b an an5 bn bn5
      exact Bool.eq_false_iff.mpr (star.2.2.1 _ (fl a an an5) _ (fl b bn bn5))
    · have pR := hp.1
      have ex : ∃ n, n < 5 ∧ B (f n) p = true := by
        classical
        by_cases h : ∃ n, n < 5 ∧ B (f n) p = true
        · exact h
        · exfalso
          apply pR
          refine ⟨?_,?_⟩
          · intro m
            apply pnot
            simp [S] at m ⊢; rcases m with a|a|a|a|a <;> simp [a]
          · intro v hv
            have vmem : v ∈ S := by
              simp [S] at hv ⊢; rcases hv with a|a|a|a|a <;> simp [a]
            obtain ⟨n,hn,hnv⟩ := List.mem_iff_getElem.mp vmem
            have nh : n < 5 := by simpa [S] using hn
            have fvn : f n = v := (root n nh).trans (by simpa [lab,List.getElem?_eq_getElem hn] using hnv)
            apply Bool.eq_false_iff.mpr
            intro e
            exact h ⟨n,nh,(sym (f n) p).trans (by simpa only [fvn] using e)⟩
      exact ex
    · intro a ha
      exact (sym (f a) q).trans (hq.2 _ (fm a ha))
  have h := gateway_structure B free f di (StarRemote B [i,j,s,t,c])
    (by intro v hv a ha e
        by_cases h5 : a = 5
        · subst a; exact hp.1 ((f5.symm.trans e).symm ▸ hv)
        · have fm' := fm a (by omega)
          exact hv.1 (e ▸ fm'))
    (fun v hv a ha => (sym (f a) v).trans (hv.2 _ (fm a ha))) hq
  refine ⟨?_,h.2⟩
  simpa [encodeMask,f5,S,root 0 (by decide),root 1 (by decide),root 2 (by decide),
    root 3 (by decide),root 4 (by decide)] using h.1

#print axioms gateway_signature_from_star
end Wow199.Splice

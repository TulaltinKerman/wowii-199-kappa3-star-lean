import HostAssembly
import OneRemoteHostRows

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge

variable {V : Type} {B : V → V → Bool}

def StarRemote (B : V → V → Bool) (frame : List V) (x : V) : Prop :=
  x ∉ frame ∧ ∀ y ∈ frame, B x y = false

abbrev StarGateway (B : V → V → Bool) (frame : List V) :=
  Wow199.K14.Boundary B (StarRemote B frame)

def PairExterior (B : V → V → Bool) (frame : List V) (x : V) : Prop :=
  x ∉ frame ∧ ¬ StarRemote B frame x ∧ ¬ StarGateway B frame x

def PairF (B : V → V → Bool) (frame : List V) (x : V) : Prop :=
  PairExterior B frame x ∧ ∀ p, StarGateway B frame p → B x p = true

def CommonPair (B : V → V → Bool) (c i j s t : V) : Prop :=
  ∀ p, StarGateway B [i,j,s,t,c] p →
    B p i = true ∧ B p j = true ∧ B p s = false ∧ B p t = false ∧ B p c = true

private theorem gateway_out {frame : List V} {p : V}
    (hp : StarGateway B frame p) : p ∉ frame := by
  intro h
  obtain ⟨q,hq,e⟩ := hp.2
  rw [hq.2 p h] at e
  contradiction

private theorem see_star {frame : List V} {x : V} (h : PairExterior B frame x) :
    ∃ y ∈ frame, B x y = true := by
  classical
  by_cases hh : ∃ y ∈ frame, B x y = true
  · exact hh
  · exact False.elim (h.2.1 ⟨h.1,fun y hy => Bool.eq_false_iff.mpr (fun e => hh ⟨y,hy,e⟩)⟩)

theorem exterior_row (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {c i j s t x p : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (hx : PairExterior B [i,j,s,t,c] x) (hp : StarGateway B [i,j,s,t,c] p) :
    hostMask B x i j s t c + (if B x p then 64 else 0) ∈ legalSingle := by
  obtain ⟨q,hq,hqp⟩ := hp.2
  obtain ⟨pi,pj,ps,pt,pc⟩ := pair p hp
  have neq_q : x ≠ q := fun eq => hx.2.1 (eq.symm ▸ hq)
  have neq_p : x ≠ p := fun eq => hx.2.2 (eq.symm ▸ hp)
  have hpx : p ∉ [i,j,s,t,c,q] := by
    intro h
    have h' : p ∈ [i,j,s,t,c] ++ [q] := h
    rcases List.mem_append.mp h' with h1 | h2
    · exact gateway_out hp h1
    · have eq := List.mem_singleton.mp h2
      exact hp.1 (eq.symm ▸ hq)
  have fresh : x ∉ pairFrame i j s t c q p := by
    intro h
    have h' : x ∈ [i,j,s,t,c] ++ [q,p] := h
    rcases List.mem_append.mp h' with h1 | h2
    · exact hx.1 h1
    · simp at h2
      exact h2.elim neq_q neq_p
  have xq : B x q = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hx.2.2 ⟨hx.2.1,q,hq,(sym q x).trans h⟩
  exact pair_gateway_mask_rule_in_host sym loop free star hq.1 hpx hq.2 pi pj ps pt pc
    ((sym p q).trans hqp) fresh (see_star hx) xq

theorem exterior_sees_leaf (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {c i j s t x p : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (hx : PairExterior B [i,j,s,t,c] x) (hp : StarGateway B [i,j,s,t,c] p) :
    B x i = true ∨ B x j = true ∨ B x s = true ∨ B x t = true := by
  have r := exterior_row sym loop free star pair hx hp
  cases ai : B x i <;> cases aj : B x j <;> cases as' : B x s <;> cases at' : B x t <;>
    simp
  cases hc : B x c <;> cases hxp : B x p <;>
    simp [hostMask,Wow199.ZeroMask.mask5,Wow199.ZeroMask.mask4,ai,aj,as',at',hc,hxp,legalSingle] at r

/-- The seven masks of a nongateway outside the star, remote set and F.
The five ordinary masks have no contacts to any gateway. -/
theorem exterior_masks (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {c i j s t x : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (hx : PairExterior B [i,j,s,t,c] x) (nf : ¬ PairF B [i,j,s,t,c] x) :
    hostMask B x i j s t c ∈ ([3,12,20,23,24,27,28] : List Nat) ∧
      (hostMask B x i j s t c ∈ ([3,12,20,24,28] : List Nat) →
        ∀ p, StarGateway B [i,j,s,t,c] p → B x p = false) := by
  classical
  have ex : ∃ p, StarGateway B [i,j,s,t,c] p ∧ B x p = false := by
    by_cases h : ∃ p, StarGateway B [i,j,s,t,c] p ∧ B x p = false
    · exact h
    · exfalso
      apply nf
      refine ⟨hx,?_⟩
      intro p hp
      cases he : B x p
      · exact (h ⟨p,hp,he⟩).elim
      · rfl
  obtain ⟨p,hp,miss⟩ := ex
  have m := exterior_row sym loop free star pair hx hp
  have bound := Wow199.ZeroMask.mask5_bound (B x i) (B x j) (B x s) (B x t) (B x c)
  change hostMask B x i j s t c < 32 at bound
  rw [miss] at m
  have short : hostMask B x i j s t c ∈ ([3,12,20,23,24,27,28] : List Nat) := by
    simp [legalSingle] at m ⊢
    omega
  refine ⟨short,?_⟩
  intro same a ha
  have r := exterior_row sym loop free star pair hx ha
  cases ha' : B x a
  · rfl
  · simp [ha',legalSingle] at r
    simp at same
    omega

/-- Build the same-pair host from the actual vertex set. The three lists are
computed from the star, not supplied as witness lists. -/
theorem pair_host_from_star [DecidableEq V] (univ : List V) (nd : univ.Nodup)
    (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t z : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (pair : CommonPair B c i j s t) :
    ∃ xs gate remote, PairHost B xs gate remote c i j s t ∧
      (∀ x, x ∈ xs ↔ PairF B [i,j,s,t,c] x) ∧
      (∀ x, x ∈ gate ↔ StarGateway B [i,j,s,t,c] x) ∧
      (∀ x, x ∈ remote ↔ StarRemote B [i,j,s,t,c] x) := by
  classical
  let frame : List V := [i,j,s,t,c]
  let xs := univ.filter fun x => decide (PairF B frame x)
  let gate := univ.filter fun x => decide (StarGateway B frame x)
  let remote := univ.filter fun x => decide (StarRemote B frame x)
  have xmem (x : V) : x ∈ xs ↔ PairF B frame x := by simp [xs,all]
  have gmem (x : V) : x ∈ gate ↔ StarGateway B frame x := by simp [gate,all]
  have rmem (x : V) : x ∈ remote ↔ StarRemote B frame x := by simp [remote,all]
  have rfree (x : V) (h : x ∈ frame) : ¬ StarRemote B frame x := fun a => a.1 h
  have gfree (x : V) (h : x ∈ frame) : ¬ StarGateway B frame x :=
    fun a => gateway_out a h
  have bdr (p : V) : Wow199.K14.Boundary B (fun x => x ∈ remote) p ↔ StarGateway B frame p := by
    constructor
    · rintro ⟨out,q,hq,e⟩
      exact ⟨fun h => out ((rmem p).mpr h),q,(rmem q).mp hq,e⟩
    · rintro ⟨out,q,hq,e⟩
      exact ⟨fun h => out ((rmem p).mp h),q,(rmem q).mpr hq,e⟩
  obtain ⟨p,_,_,hp,_,_,_,_,_⟩ := boundary_has_three B conn (StarRemote B frame) z c rz
    (rfree c (by simp [frame])) (gfree c (by simp [frame]))
  obtain ⟨hlen,sn,si,se⟩ := star
  have aij : i ≠ j := fun e => (List.nodup_cons.mp sn).1 (by simp [e])
  have ast : s ≠ t := fun e => (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp sn).2).2).1 (by simp [e])
  have sa (u : V) (hu : u ∈ [i,j,s,t]) : B c u = true := se u hu
  have sid (u : V) (hu : u ∈ [i,j,s,t]) (v : V) (hv : v ∈ [i,j,s,t]) : B u v = false :=
    Bool.eq_false_iff.mpr (si u hu v hv)
  refine ⟨xs,gate,remote,?_,xmem,gmem,rmem⟩
  refine ⟨free,sym,loop,conn,nd.filter _,nd.filter _,nd.filter _,?_,?_,?_,aij,
    sa i (by simp),sa j (by simp),sa s (by simp),sa t (by simp),ast,
    sid s (by simp) t (by simp),?_,?_,?_,?_,?_,sid,?_⟩
  · intro h
    have q := (rmem z).mpr rz
    simp [h] at q
  · intro v; exact (gmem v).trans (bdr v).symm
  · refine ⟨?_,?_,?_⟩ <;> intro h <;> exact ((xmem _).mp h).1.1 (by simp [frame])
  · exact ⟨fun h => gfree s (by simp [frame]) ((gmem s).mp h),
      fun h => rfree s (by simp [frame]) ((rmem s).mp h)⟩
  · exact ⟨fun h => gfree t (by simp [frame]) ((gmem t).mp h),
      fun h => rfree t (by simp [frame]) ((rmem t).mp h)⟩
  · intro x hx h
    have no (y : V) (hy : y ∈ frame) : ¬ (y ∈ gate ∨ y ∈ remote) :=
      fun a => a.elim (fun b => gfree y hy ((gmem y).mp b))
        (fun b => rfree y hy ((rmem y).mp b))
    rcases hx with hx | hc | hi | hj
    · have xx := ((xmem x).mp hx).1
      exact h.elim (fun a => xx.2.2 ((gmem x).mp a)) (fun a => xx.2.1 ((rmem x).mp a))
    · subst x; exact no c (by simp [frame]) h
    · subst x; exact no i (by simp [frame]) h
    · subst x; exact no j (by simp [frame]) h
  · intro x hx v hv
    have vv := (gmem v).mp hv
    obtain ⟨vi,vj,_,_,vc⟩ := pair v vv
    rcases hx with hx | hc | hi | hj
    · exact ((xmem x).mp hx).2 v vv
    · subst x; exact (sym c v).trans vc
    · subst x; exact (sym i v).trans vi
    · subst x; exact (sym j v).trans vj
  · intro v hv
    obtain ⟨_,_,vs,vt,_⟩ := pair v ((gmem v).mp hv)
    exact ⟨(sym s v).trans vs,(sym t v).trans vt⟩
  · intro x hx
    simpa only [sym i x, sym j x, sym s x, sym t x] using exterior_sees_leaf sym loop free ⟨hlen,sn,si,se⟩ pair ((xmem x).mp hx).1 hp

/-- The middle path on the original vertex predicates, with either a
flexible leaf or any prescribed vertex of F at its far end. -/
theorem pair_middle_from_star [DecidableEq V] (univ : List V) (nd : univ.Nodup)
    (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t z : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (rz : StarRemote B [i,j,s,t,c] z)
    (pair : CommonPair B c i j s t) :
    let frame : List V := [i,j,s,t,c]
    let mid : V → Prop := fun x =>
      (PairF B frame x ∨ x = c ∨ x = i ∨ x = j) ∨ StarGateway B frame x ∨ StarRemote B frame x
    (∃ r l, (r = i ∨ r = j) ∧ SpanningEnds (EdgeOf B) mid c r l) ∧
      (∀ e, PairF B frame e → ∃ l, SpanningEnds (EdgeOf B) mid c e l) := by
  obtain ⟨xs,gate,remote,h,xsM,gateM,remoteM⟩ :=
    pair_host_from_star univ nd all sym loop free conn star rz pair
  constructor
  · obtain ⟨r,l,hr,hl⟩ := h.flexible
    exact ⟨r,l,hr,by simpa only [SpanningEnds,PlusGate,Outside,xsM,gateM,remoteM] using hl⟩
  · intro e he
    obtain ⟨l,hl⟩ := h.prescribed ((xsM e).mpr he)
    exact ⟨l,by simpa only [SpanningEnds,PlusGate,Outside,xsM,gateM,remoteM] using hl⟩

#print axioms pair_middle_from_star
#print axioms exterior_row
#print axioms exterior_sees_leaf
#print axioms exterior_masks
#print axioms pair_host_from_star
end Wow199.Splice

import WowMulti
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

def LocalPairs (B : V → V → Bool) (c i j s t : V) : Prop :=
  ∀ q, StarRemote B [i,j,s,t,c] q → ∃ a ∈ pairMasks, ∀ p,
    StarGateway B [i,j,s,t,c] p → B q p = true → gatewayMask B c i j s t p = a

variable {c i j s t : V}

theorem LocalPairs.mem (d : LocalPairs B c i j s t) {p : V}
    (hp : StarGateway B [i,j,s,t,c] p) : gatewayMask B c i j s t p ∈ pairMasks := by
  obtain ⟨q,hq,qp⟩ := hp.2
  obtain ⟨a,ha,h⟩ := d q hq
  rw [h p hp qp]
  exact ha

theorem LocalPairs.cross (d : LocalPairs B c i j s t) (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {p r q v : V} (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r)
    (hq : StarRemote B [i,j,s,t,c] q) (hv : StarRemote B [i,j,s,t,c] v)
    (qp : B q p = true) (vr : B v r = true)
    (diff : gatewayMask B c i j s t p ≠ gatewayMask B c i j s t r) :
    gatewayMask B c i j s t r = 32 - gatewayMask B c i j s t p ∧ B p r = false ∧
      B q v = false ∧ B p v = false ∧ B r q = false := by
  let F := [i,j,s,t,c]
  let S := [c,i,j,s,t]
  let L := [c,i,j,s,t,p,r,q,v]
  let f := lab c L
  have none (x : V) (hx : StarRemote B F x) (a : B x p = true) (b : B x r = true) : False := by
    obtain ⟨z,_,e⟩ := d x hx
    exact diff ((e _ hp a).trans (e _ hr b).symm)
  have pv : B p v = false := Bool.eq_false_iff.mpr (fun a => none _ hv ((sym v p).trans a) vr)
  have rq : B r q = false := Bool.eq_false_iff.mpr (fun a => none _ hq qp ((sym q r).trans a))
  have qv : B q v = false := Bool.eq_false_iff.mpr (fun a => by
    have e := ((gateway_signature_from_star sym loop free star hp hq qp).2.1 v hv).mpr
      (.step (.refl _ hq) hv a)
    rw [pv] at e; contradiction)
  have nd : L.Nodup := by
    have sf : ∀ x ∈ S, x ∈ F := by
      intro x hx
      simp [S] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [F]
    have pr : p ≠ r := fun e => diff (by rw [e])
    have qv' : q ≠ v := fun e => by subst v; exact none _ hq qp vr
    have sep (x : V) (g : StarGateway B F x) (y : V) (m : StarRemote B F y) : x ≠ y :=
      fun e => g.1 (e.symm ▸ m)
    change (S++[p,r,q,v]).Nodup
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => ?_,star.2.1⟩,
      by simp [pr,qv',sep _ hp _ hq,sep _ hp _ hv,sep _ hr _ hq,sep _ hr _ hv],?_⟩
    · exact Bool.eq_false_iff.mp (loop c) (star.2.2.2 c h)
    · intro x hx y hy e
      subst x
      have a := sf _ hx
      simp at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact gate_outside hp a
      · exact gate_outside hr a
      · exact hq.1 a
      · exact hv.1 a
  have fl (a : Nat) (ha : 0 < a) (h : a < 5) : f a ∈ [i,j,s,t] := by
    have h : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> simp [f,L,lab]
  have fm (a : Nat) (h : a < 5) : f a ∈ F := by
    by_cases eq : a=0
    · subst a; simp [f,L,F,lab]
    exact List.mem_append_left [c] (fl a (by omega) h)
  let mask := gatewayMask B c i j s t
  have hit (x : V) (a : Nat) (h : a < 5) : B (f a) x = (mask x).testBit a := by
    have z : f a = lab c S a := lab_append_left (i:=a) (S:=S) (T:=[p,r,q,v]) (by change a < 5; exact h)
    rw [z]
    exact (encodeMask_bit (fun k => B (lab c S k) x) a h).symm
  have model : StarPairData B f (mask p) (mask r) (B p r) := by
    refine ⟨sym,loop,fun a b ha hb => lab_injective nd ha hb,
      fun a ha h => star.2.2.2 _ (fl a ha h),
      fun a b ha h hb k => Bool.eq_false_iff.mpr (star.2.2.1 _ (fl a ha h) _ (fl b hb k)),
      hit p,hit r,rfl,?_⟩
    intro a b le lo hi
    by_cases h : a < 5
    · have na : a ≠ 5 := by omega
      have nb : a ≠ 6 := by omega
      simp only [beq_eq_false_iff_ne.mpr na,beq_eq_false_iff_ne.mpr nb,Bool.false_and,Bool.or_false]
      have cases : b=7 ∨ b=8 := by omega
      rcases cases with rfl|rfl
      · exact (sym (f a) q).trans (hq.2 _ (fm _ h))
      · exact (sym (f a) v).trans (hv.2 _ (fm _ h))
    have cases : b=7 ∨ b=8 := by omega
    have ac : a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
    have pq := (sym p q).trans qp
    have rv := (sym r v).trans vr
    rcases cases with rfl|rfl <;> rcases ac with rfl|rfl|rfl|rfl <;>
      first | omega | exact pq | exact rv | exact pv | exact rq | exact qv | exact loop _ 
  have rulePair (a b : Nat) (e : Bool) (ha : a ∈ pairMasks) (hb : b ∈ pairMasks) :
      a ∈ masks ∧ b ∈ masks ∧ (rule a b e = true → a ≠ b → b=32-a ∧ e=false) := by
    simp only [pairMasks,List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> cases e <;> decide
  obtain ⟨mp,mr,out⟩ := rulePair (mask p) (mask r) (B p r) (d.mem hp) (d.mem hr)
  obtain ⟨diff',miss⟩ := out (remote_pair_rule_of_star B free f _ _ _ mp mr model) diff
  exact ⟨diff',miss,qv,pv,rq⟩

#print axioms LocalPairs.cross
end Wow199.Multi

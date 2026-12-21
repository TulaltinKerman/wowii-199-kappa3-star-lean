import SixPins
import TwoSides
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000
open Wow199.OneRemote
variable {R G H : V → Prop}

structure Zone (B : V → V → Bool) (c i j s t : V) (R G H : V → Prop) : Prop where
  star : IsStar (EdgeOf B) c [i,j,s,t] 4
  sym : ∀ x y, B x y = B y x
  loop : ∀ x, B x x = false
  free : SixTreeFree B
  conn : AvoidTwoConnected B
  rem : ∀ x, R x ↔ StarRemote B [i,j,s,t,c] x
  gates : ∀ p, StarGateway B [i,j,s,t,c] p ↔ G p ∨ H p
  left : ∀ p, G p → Left B c i j s t p
  right : ∀ p, H p → Left B c s t i j p
  first : ∃ p, G p
  second : ∃ p, H p
  diff : ∀ p, G p → ∀ r, H r → ∀ q, R q → ∀ v, R v → B q p = true → B v r = true →
    B p r = false ∧ B q v = false ∧ B p v = false ∧ B r q = false

theorem zones (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B) (opp : Opposite B c i j s t) :
    ∃ R G H, Zone B c i j s t R G H := by
  let F := [i,j,s,t,c]
  let A := StarGateway B F
  let G := fun p => A p ∧ Left B c i j s t p
  let H := fun p => A p ∧ Left B c s t i j p
  refine ⟨StarRemote B F,G,H,opp.star,sym,loop,free,conn,fun _ => Iff.rfl,?_,
    fun _ h => h.2,fun _ h => h.2,opp.first,opp.second,?_⟩
  · exact fun x => ⟨fun a => (opp.colors x a).imp (And.intro a) (And.intro a),
      fun h => h.elim And.left And.left⟩
  intro p hp r hr q hq v hv qp vr
  refine (opp.localPairs.cross sym loop free opp.star hp.1 hr.1 hq hv qp vr ?_).2
  intro e
  have g (x : V) : (gatewayMask B c i j s t x).testBit 1 = B i x :=
    encodeMask_bit (fun n => B (lab c [c,i,j,s,t] n) x) 1 (by decide)
  have h := g p
  rw [e,g,hp.2.1,hr.2.2.2.1] at h
  contradiction

def Plain (R G H : V → Prop) (x : V) := ¬ R x ∧ ¬ G x ∧ ¬ H x
def Belongs (B : V → V → Bool) (R G : V → Prop) (x : V) :=
  R x ∧ ∃ p, G p ∧ B x p = true
def Hub (B : V → V → Bool) (R G H : V → Prop) (x : V) :=
  Plain R G H x ∧ (∀ p, G p → B x p = true) ∧ ∀ r, H r → B x r = true
def Bright (B : V → V → Bool) (c s t : V) (R G H : V → Prop) (x : V) :=
  Plain R G H x ∧ (∀ p, G p → B x p = true) ∧ (∀ r, H r → B x r = false) ∧
    B c x = true ∧ B s x = false ∧ B t x = false ∧ x ≠ s ∧ x ≠ t
def Dark (B : V → V → Bool) (c i j s t : V) (R G H : V → Prop) (x : V) :=
  Plain R G H x ∧ B c x = false ∧ B i x = true ∧ B j x = true ∧ B s x = false ∧ B t x = false
def Side (B : V → V → Bool) (c i j s t : V) (R G H : V → Prop) (x : V) :=
  (Bright B c s t R G H x ∨ Dark B c i j s t R G H x) ∨ G x ∨ Belongs B R G x

namespace Zone
variable (d : Zone B c i j s t R G H)
include d

theorem rev : Zone B c s t i j R H G := by
  have pm : ([i,j,s,t] : List V).Perm [s,t,i,j] :=
    List.perm_append_comm (l₁:=[i,j]) (l₂:=[s,t])
  have fr := pm.append_right [c]
  refine ⟨⟨rfl,pm.nodup_iff.mp d.star.2.1,
    fun x hx y hy => d.star.2.2.1 x (pm.mem_iff.mpr hx) y (pm.mem_iff.mpr hy),
    fun x hx => d.star.2.2.2 x (pm.mem_iff.mpr hx)⟩,d.sym,d.loop,d.free,d.conn,
    fun x => (d.rem x).trans (remote_perm fr x),
    fun x => (gateway_perm fr x).symm.trans ((d.gates x).trans or_comm),
    d.right,d.left,d.second,d.first,?_⟩
  intro r hr p hp v hv q hq vr qp
  obtain ⟨a,b,z,w⟩ := d.diff p hp r hr q hq v hv qp vr
  exact ⟨(d.sym r p).trans a,(d.sym v q).trans b,w,z⟩

theorem plainFrame {x : V} (hx : x ∈ [i,j,s,t,c]) : Plain R G H x := by
  have no : ¬ (G x ∨ H x) := fun g => gate_outside ((d.gates _).mpr g) hx
  exact ⟨fun h => ((d.rem _).mp h).1 hx,not_or.mp no⟩

theorem center : Hub B R G H c :=
  ⟨d.plainFrame (by simp),fun x h => (d.left x h).2.2.2.2,fun x h => (d.right x h).2.2.2.2⟩

theorem leaves : Bright B c s t R G H i ∧ Bright B c s t R G H j := by
  have nd := d.star.2.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,or_false,not_or] at nd
  have miss (u : V) (hu : u ∈ [i,j,s,t]) (v : V) (hv : v ∈ [i,j,s,t]) :
      B u v = false := Bool.eq_false_iff.mpr (d.star.2.2.1 u hu v hv)
  exact ⟨⟨d.plainFrame (by simp),fun p hp => (d.left p hp).1,fun p hp => (d.right p hp).2.2.1,
      d.star.2.2.2 i (by simp),miss s (by simp) i (by simp),miss t (by simp) i (by simp),
      nd.1.2.1,nd.1.2.2⟩,
    ⟨d.plainFrame (by simp),fun p hp => (d.left p hp).2.1,fun p hp => (d.right p hp).2.2.2.1,
      d.star.2.2.2 j (by simp),miss s (by simp) j (by simp),miss t (by simp) j (by simp),
      nd.2.1.1,nd.2.1.2⟩⟩

theorem nonGate {x u : V} (hx : Plain R G H x) (hu : R u) : B u x = false :=
  Bool.eq_false_iff.mpr fun e => (not_or.mpr hx.2)
    ((d.gates _).mp ⟨fun h => hx.1 ((d.rem _).mpr h),u,(d.rem u).mp hu,e⟩)

theorem gateWitness {p : V} (hp : G p) : ∃ q, R q ∧ B q p = true := by
  obtain ⟨q,hq,qp⟩ := ((d.gates _).mpr (.inl hp)).2
  exact ⟨q,(d.rem q).mpr hq,qp⟩

theorem completeBright {y x : V} (hy : Bright B c s t R G H y) (hx : Hub B R G H x) :
    EdgeOf B y x := by
  cases h : B y x
  case true => exact h
  obtain ⟨p,hp⟩ := d.first
  obtain ⟨r,hr⟩ := d.second
  obtain ⟨q,hq,qp⟩ := d.gateWitness hp
  obtain ⟨v,hv,vr⟩ := d.rev.gateWitness hr
  obtain ⟨pr,qv,pv,rq⟩ := d.diff p hp r hr q hq v hv qp vr
  exfalso
  exact broom d.sym d.loop d.free (a:=p) (b:=x) (c:=r) (d:=v) (e:=q) (f:=y)
    (fun e => hy.1.1 (e ▸ hq))
    ((d.sym p x).trans (hx.2.1 p hp)) pr pv ((d.sym p q).trans qp)
    ((d.sym p y).trans (hy.2.1 p hp)) (hx.2.2 r hr)
    ((d.sym _ _).trans (d.nonGate hx.1 hv)) ((d.sym _ _).trans (d.nonGate hx.1 hq))
    ((d.sym _ _).trans h) ((d.sym r v).trans vr) rq ((d.sym _ _).trans (hy.2.2.1 r hr))
    ((d.sym _ _).trans qv) (d.nonGate hy.1 hv) (d.nonGate hy.1 hq)

theorem darkClique (x : V) (hx : Dark B c i j s t R G H x) (y : V)
    (hy : Dark B c i j s t R G H y) (ne : x ≠ y) : EdgeOf B x y := by
  cases h : B x y
  case true => exact h
  have st : s ≠ t := by have n := d.star.2.1; simp at n; exact n.2.2
  have no (u : V) (hu : u ∈ [i,j,s,t]) (v : V) (hv : v ∈ [i,j,s,t]) :
      B u v = false := Bool.eq_false_iff.mpr (d.star.2.2.1 u hu v hv)
  exfalso
  exact double d.sym d.loop d.free (a:=c) (b:=i) st ne (d.star.2.2.2 _ (by simp))
    (d.star.2.2.2 _ (by simp)) (d.star.2.2.2 _ (by simp)) hx.2.1 hy.2.1
    (no i (by simp) s (by simp)) (no i (by simp) t (by simp)) hx.2.2.1 hy.2.2.1
    (no s (by simp) t (by simp)) hx.2.2.2.2.1 hy.2.2.2.2.1 hx.2.2.2.2.2 hy.2.2.2.2.2 h

end Zone
end Wow199.Multi

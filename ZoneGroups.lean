import ClassifyZone
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000
open Wow199.OneRemote
variable {R G H : V → Prop}

namespace Zone
variable (d : Zone B c i j s t R G H)
include d

theorem spreads {g u v : V} (hg : G g) (hu : R u) (hv : R v)
    (gu : B g u = true) (uv : B u v = true) : B g v = true := by
  have sig := gateway_signature_from_star d.sym d.loop d.free d.star
    ((d.gates _).mpr (.inl hg)) ((d.rem _).mp hu) ((d.sym u g).trans gu)
  exact (sig.2.1 v ((d.rem v).mp hv)).mpr
    (.step (.refl u ((d.rem _).mp hu)) ((d.rem v).mp hv) uv)

theorem sameClique {g u v : V} (hg : G g) (hu : R u) (hv : R v)
    (gu : B g u = true) (gv : B g v = true) (ne : u ≠ v) : B u v = true := by
  have sig := gateway_signature_from_star d.sym d.loop d.free d.star
    ((d.gates _).mpr (.inl hg)) ((d.rem _).mp hu) ((d.sym u g).trans gu)
  exact sig.2.2 u v (.refl _ ((d.rem _).mp hu)) ((sig.2.1 _ ((d.rem _).mp hv)).mp gv) ne

theorem completeG {g h u : V} (hg : G g) (hu : R u) (gu : B g u = true)
    (hh : G h) (hnu : B h u = false) : B g h = true := by
  cases gh : B g h
  case true => rfl
  obtain ⟨v,hv,vh⟩ := d.gateWitness hh
  have hv' := (d.sym h v).trans vh
  have uv : B u v = false := Bool.eq_false_iff.mpr (fun e => by
    have t := d.spreads hh hv hu hv' ((d.sym v u).trans e)
    rw [hnu] at t; contradiction)
  have gv : B g v = false := Bool.eq_false_iff.mpr (fun e => by
    have ne : u ≠ v := fun eq => by subst v; rw [hnu] at hv'; contradiction
    have t := d.sameClique hg hu hv gu e ne
    rw [uv] at t; contradiction)
  have cg := (d.left g hg).2.2.2.2
  have ch := (d.left h hh).2.2.2.2
  have gc := (d.sym g c).trans cg
  have hc := (d.sym h c).trans ch
  have cs := d.star.2.2.2 s (by simp)
  have cu := (d.sym c u).trans (d.nonGate d.center.1 hu)
  have cv := (d.sym c v).trans (d.nonGate d.center.1 hv)
  have su := (d.sym s u).trans (d.nonGate (d.plainFrame (by simp)) hu)
  have sv := (d.sym s v).trans (d.nonGate (d.plainFrame (by simp)) hv)
  have sg := (d.left g hg).2.2.1
  have sh := (d.left h hh).2.2.1
  have ne {a b : V} (e : B a b = true) : a ≠ b := fun eq => by subst b; rw [d.loop] at e; contradiction
  have ug := (d.sym u g).trans gu
  have uh := (d.sym u h).trans hnu
  have nd : [u,g,c,h,v,s].Nodup := by
    have uv' : u ≠ v := fun eq => by subst v; rw [hnu] at hv'; contradiction
    have gh' : g ≠ h := fun eq => by subst h; rw [hnu] at gu; contradiction
    have sep {a b : V} {P : V → Prop} (ha : ¬ P a) (hb : P b) : a ≠ b := fun e => ha (e.symm ▸ hb)
    have sp := d.plainFrame (x:=s) (by simp)
    have cp := d.center.1
    simp [ne ug,(sep cp.1 hu).symm,(sep (d.far hh) hu).symm,uv',(sep sp.1 hu).symm,
      ne gc,gh',sep (d.far hg) hv,(sep sp.2.1 hg).symm,ne ch,sep cp.1 hv,ne cs,
      ne hv',(sep sp.2.1 hh).symm,(sep sp.1 hv).symm]
  let f := fun a : Nat => [u,g,c,h,v,s][a]?.getD s
  let w := [0,1,2,3,4,5]
  let edge := fun a b : Nat => ([2,5,42,20,8,4][a]?.getD 0 : Nat).testBit b
  have ok : Wow199.K14.treeOn edge w = true := by decide
  have no := d.free f w rfl nd
  have e : ∀ a ∈ w, ∀ b ∈ w, B (f a) (f b) = edge a b := by
    intro a ha b hb
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at ha hb
    have ug' := (d.sym u c).trans cu
    have us := (d.sym u s).trans su
    have gs := (d.sym g s).trans sg
    have hg' := (d.sym h g).trans gh
    have hs := (d.sym h s).trans sh
    have vu := (d.sym v u).trans uv
    have vg := (d.sym v g).trans gv
    have vc := (d.sym v c).trans cv
    have vs := (d.sym v s).trans sv
    have sc := (d.sym s c).trans cs
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [f,d.loop,ug,ug',uh,uv,us,gu,gc,gh,gv,gs,cu,cg,ch,cv,cs,hnu,hg',hc,hv',hs,
        vu,vg,vc,vh,vs,su,sg,sc,sh,sv] <;> rfl
  rw [treeOn_congr _ edge w (by simp [w]) e,ok] at no
  contradiction

theorem two (P : V → Prop) (ns : ¬ P s) (nt : ¬ P t)
    (hx : ∀ x, P x → B c x = true ∧ B s x = false ∧ B t x = false) :
    Alpha (EdgeOf B) P 2 := by
  intro w nd ind sub
  have ne : s ≠ t := by have n := d.star.2.1; simp at n; exact n.2.2
  refine two_bound_from_leaves (gate:=w) (neighborhood_of_no_six d.free d.sym d.loop c)
    (d.star.2.2.2 s (by simp)) (d.star.2.2.2 t (by simp)) ne
    (d.star.2.2.1 _ (by simp) _ (by simp)) (fun h => ns (sub _ h)) (fun h => nt (sub _ h))
    ?_ w nd ind (fun _ h => h)
  intro x h
  obtain ⟨a,b,f⟩ := hx x (sub _ h)
  exact ⟨a,Bool.eq_false_iff.mp b,Bool.eq_false_iff.mp f⟩

theorem groupPath [DecidableEq V] (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U) :
    ∃ g, Cover (EdgeOf B) (fun x => G x ∨ Belongs B R G x) [g] ∧ Tips G g := by
  classical
  let L := U.filter fun x => decide (G x)
  let Q := U.filter fun x => decide (Belongs B R G x)
  have lm (x : V) : x ∈ L ↔ G x := by simp [L,all]
  have qm (x : V) : x ∈ Q ↔ Belongs B R G x := by simp [Q,all]
  have sy : GateSystem B L Q := by
    refine ⟨d.sym,nd.filter _,nd.filter _,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x hx y hy eq
      subst y; exact d.far ((lm _).mp hx) ((qm _).mp hy).1
    · intro x hx
      have gx := (lm _).mp hx
      obtain ⟨q,rq,qx⟩ := d.gateWitness gx
      exact ⟨q,(qm q).mpr ⟨rq,x,gx,qx⟩,(d.sym x q).trans qx⟩
    · intro v hv
      have b := (qm v).mp hv
      obtain ⟨a,y,z,ga,gy,gz,va,vy,vz,ay,az,yz⟩ :=
        ports d.sym d.loop d.free d.conn d.star ((d.rem _).mp b.1)
      have inc (p : V) (gp : StarGateway B [i,j,s,t,c] p) (vp : B v p = true) :
          p ∈ L.filter fun g => B g v := by
        have gg := ((d.gates p).mp gp).resolve_right (fun h => d.separate b ⟨b.1,p,h,vp⟩)
        exact List.mem_filter.mpr ⟨(lm p).mpr gg,(d.sym p v).trans vp⟩
      have n : [a,y,z].Nodup := by simp [ay,az,yz]
      apply n.length_le_of_subset
      intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl
      · exact inc _ ga va
      · exact inc _ gy vy
      · exact inc _ gz vz
    · exact fun _ a _ b _ f => d.sameClique ((lm _).mp a) ((qm _).mp b).1 ((qm _).mp f).1
    · exact fun _ a _ b _ f => d.spreads ((lm _).mp a) ((qm _).mp b).1 ((qm _).mp f).1
    · exact fun _ a _ b e _ h => d.completeG ((lm _).mp a) ((qm _).mp b).1 e ((lm _).mp h)
    · have alp := d.two G (d.plainFrame (x:=s) (by simp)).2.1 (d.plainFrame (x:=t) (by simp)).2.1
        (fun x h => ⟨(d.left _ h).2.2.2.2,(d.left _ h).2.2.1,(d.left _ h).2.2.2.1⟩)
      exact fun w nw iw sub => alp w nw iw (fun x h => (lm x).mp (sub h))
  obtain ⟨p,hp⟩ := d.first
  obtain ⟨g,_,⟨⟨x,hx,a_head⟩,a⟩,co⟩ := sy.tours p ((lm p).mpr hp) |>.1
  refine ⟨g,⟨co.nonempty,co.paths,co.disj,fun v => (co.spans v).trans (or_congr (lm v) (qm v))⟩,?_⟩
  intro v h
  obtain ⟨y,hy,b⟩ := a
  rcases h with h|h
  · exact (lm v).mp (Option.some.inj (a_head.symm.trans h) ▸ hx)
  · exact (lm v).mp (Option.some.inj (b.symm.trans h) ▸ hy)

end Zone
#print axioms Zone.groupPath
end Wow199.Multi

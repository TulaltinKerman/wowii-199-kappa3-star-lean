import WithBAssembly
import K14RemoteBoundary
import DominatingStarHostCounts

namespace Wow199.Splice
set_option maxHeartbeats 2000000
open Wow199.K14

variable {V : Type} {B : V → V → Bool}
variable {xs gate remote k : List V} {c i j s t p : V}

abbrev EdgeOf (B : V → V → Bool) (x y : V) := B x y = true

/-- Use the existing kernel-checked double-pendant argument. -/
theorem neighborhood_of_no_six (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (c : V) :
    NeighborhoodBound (EdgeOf B) c := by
  intro w nd ind sub
  have independent : Wow199.ZeroBridge.Independent (EdgeOf B) w := by
    clear nd sub
    induction ind with
    | nil => simp [Wow199.ZeroBridge.Independent]
    | @cons a l hu _ ih =>
      intro x hx y hy
      rcases List.mem_cons.mp hx with ex|mx
      · subst x
        rcases List.mem_cons.mp hy with ey|my
        · subst y
          simp [EdgeOf,loop]
        · exact hu y my
      · rcases List.mem_cons.mp hy with ey|my
        · subst y
          exact fun e => hu x mx ((sym a x).trans e)
        · exact ih x mx y my
  by_cases h : w.length ≤ 4
  · exact h
  have len : (w.take 5).length = 5 := by rw [List.length_take]; omega
  have incl := (List.take_sublist 5 w).subset
  exact False.elim (Wow199.ZeroMask.noFive_of_sixTreeFree free sym loop c (w.take 5)
    ⟨len,nd.sublist (List.take_sublist 5 w),
      fun x hx y hy => independent x (incl hx) y (incl hy),
      fun x hx => sub x (incl hx)⟩)

/-- Raw incidence hypotheses in the common-pair case. In particular this does
not postulate a gateway count, any independence bounds, completeness to the
remote set, a remote clique, any path cover, or a marked global endpoint. -/
structure PairHost (B : V → V → Bool) (xs gate remote : List V) (c i j s t : V) : Prop where
  free : SixTreeFree B
  sym : ∀ x y, B x y = B y x
  loop : ∀ x, B x x = false
  conn : AvoidTwoConnected B
  xn : xs.Nodup
  gn : gate.Nodup
  rn : remote.Nodup
  re : remote ≠ []
  boundary : ∀ v, v ∈ gate ↔ Wow199.K14.Boundary B (fun x => x ∈ remote) v
  out : c ∉ xs ∧ i ∉ xs ∧ j ∉ xs
  ij : i ≠ j
  ci : B c i = true
  cj : B c j = true
  cs : B c s = true
  ct : B c t = true
  st : s ≠ t
  leaves : B s t = false
  os : s ∉ gate ∧ s ∉ remote
  ot : t ∉ gate ∧ t ∉ remote
  disj : ∀ x, Outside xs c i j x → ¬ (x ∈ gate ∨ x ∈ remote)
  cross : ∀ x, Outside xs c i j x → ∀ v ∈ gate, B x v = true
  miss : ∀ v ∈ gate, B s v = false ∧ B t v = false
  indep : ∀ u ∈ [i,j,s,t], ∀ v ∈ [i,j,s,t], B u v = false
  touches : ∀ x ∈ xs, B i x = true ∨ B j x = true ∨ B s x = true ∨ B t x = true

namespace PairHost
variable (d : PairHost B xs gate remote c i j s t)
include d

theorem antiremote {v w : V} (out : v ∉ gate ∧ v ∉ remote) (hw : w ∈ remote) :
    B v w = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact out.1 ((d.boundary _).mpr ⟨out.2,w,hw,(d.sym _ _).trans e⟩)

theorem center_out : c ∉ gate ∧ c ∉ remote := by
  have hc := d.disj c (Or.inr (Or.inl rfl))
  exact ⟨fun h => hc (Or.inl h),fun h => hc (Or.inr h)⟩

theorem three : 3 ≤ gate.length := by
  obtain ⟨a,b,z,ha,hb,hz,ab,az,bz⟩ := boundary_has_three B d.conn
    (fun x => x ∈ remote) (remote.head d.re) c (List.head_mem d.re) d.center_out.2
    (fun h => d.center_out.1 ((d.boundary _).mpr h))
  have n : [a,b,z].Nodup := by simp [ab,az,bz]
  apply n.length_le_of_subset
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  apply (d.boundary _).mpr
  rcases hx with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hz

private def frame (p c s t : V) : Nat → V
  | 0 => p
  | 1 => c
  | 2 => s
  | _ => t

private theorem base (hp : p ∈ gate) : RootBase B (frame p c s t) true := by
  have cp := d.cross _ (Or.inr (Or.inl rfl)) p hp
  have pc := (d.sym p c).trans cp
  have sc := (d.sym s c).trans d.cs
  have tc := (d.sym t c).trans d.ct
  have ts := (d.sym t s).trans d.leaves
  have sp := (d.miss p hp).1
  have tp := (d.miss p hp).2
  have ps := (d.sym p s).trans sp
  have pt := (d.sym p t).trans tp
  have npc : p ≠ c := fun e => d.center_out.1 (e ▸ hp)
  have nps : p ≠ s := fun e => d.os.1 (e ▸ hp)
  have npt : p ≠ t := fun e => d.ot.1 (e ▸ hp)
  have ncs : c ≠ s := by intro e; have h := d.cs; rw [e,d.loop] at h; contradiction
  have nct : c ≠ t := by intro e; have h := d.ct; rw [e,d.loop] at h; contradiction
  have small (u : Nat) (h : u < 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  refine ⟨d.sym,d.loop,?_,?_⟩
  · intro u v hu hv
    rcases small _ hu with rfl|rfl|rfl|rfl <;> rcases small _ hv with rfl|rfl|rfl|rfl <;>
      simp [frame,npc,nps,npt,ncs,nct,d.st,Ne.symm npc,Ne.symm nps,Ne.symm npt,
        Ne.symm ncs,Ne.symm nct,Ne.symm d.st]
  · intro u v hu hv
    rcases small _ hu with rfl|rfl|rfl|rfl <;> rcases small _ hv with rfl|rfl|rfl|rfl <;>
      simp only [frame,d.loop,cp,pc,sc,tc,ts,sp,tp,ps,pt,d.cs,d.ct,d.leaves] <;> rfl

private theorem outside_frame (hp : p ∈ gate) (v : V) (hv : v ∈ remote) :
    OutsideBase B (frame p c s t) v := by
  have np := ((d.boundary _).mp hp).1
  constructor
  · intro u hu
    have small : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl
    · change p ≠ v
      exact fun e => np (e.symm ▸ hv)
    · change c ≠ v
      exact fun e => d.center_out.2 (e.symm ▸ hv)
    · change s ≠ v
      exact fun e => d.os.2 (e.symm ▸ hv)
    · change t ≠ v
      exact fun e => d.ot.2 (e.symm ▸ hv)
  · intro u hu hn
    have small : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases small with rfl|rfl|rfl
    · exact d.antiremote d.center_out hv
    · exact d.antiremote d.os hv
    · exact d.antiremote d.ot hv


theorem hitsComponent (hp : p ∈ gate) {u v : V} (hu : u ∈ remote)
    (hv : v ∈ remote) (e : B p u = true) (uv : B u v = true) : B p v = true :=
  complete_to_component B d.free _ _ (d.base hp) (fun x => x ∈ remote)
    (d.outside_frame hp) u v (.step (.refl _ hu) hv uv) e

theorem threeAt (u : V) (hu : u ∈ remote) :
    3 ≤ (gate.filter fun p => B p u).length := by
  let R := fun x => x ∈ remote
  obtain ⟨a,b,z,ha,hb,hz,na,nb,nz,ab,az,bz⟩ :=
    remote_component_has_three_gateways B d.conn R u c hu d.center_out.2
      (fun x hx => (d.sym x c).trans (d.antiremote d.center_out hx))
  have inL (x : V) (h : Wow199.K14.Boundary B (RestrictedReach B R u) x) (out : ¬R x) :
      x ∈ gate.filter (fun g => B g u) := by
    obtain ⟨y,r,e⟩ := h.2
    have gx := (d.boundary x).mpr ⟨out,y,r.right_mem,e⟩
    exact List.mem_filter.mpr ⟨gx,complete_to_component B d.free _ _ (d.base gx) R
      (d.outside_frame gx) y u (restricted_rev d.sym r) ((d.sym x y).trans e)⟩
  have nd : [a,b,z].Nodup := by simp [ab,az,bz]
  apply nd.length_le_of_subset
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact inL _ ha na
  · exact inL _ hb nb
  · exact inL _ hz nz

/-- A nonedge would induce u–g–c–h–v with a leaf s at c. -/
theorem completeAcross (g : V) (hg : g ∈ gate) (u : V) (hu : u ∈ remote) (gu : B g u = true)
    (h : V) (hh : h ∈ gate) (hnu : B h u = false) : B g h = true := by
  cases gh : B g h
  case true => rfl
  obtain ⟨v,hv,vh⟩ := ((d.boundary h).mp hh).2
  have hv' := (d.sym h v).trans vh
  have uv : B u v = false := Bool.eq_false_iff.mpr (fun e => by
    have t := d.hitsComponent hh hv hu hv' ((d.sym v u).trans e)
    rw [hnu] at t; contradiction)
  have gv : B g v = false := Bool.eq_false_iff.mpr (fun e => by
    have ne : u ≠ v := fun eq => by subst v; rw [hnu] at hv'; contradiction
    have t := gateway_neighbors_clique B d.free _ _ (d.base hg) _ _
      (d.outside_frame hg _ hu) (d.outside_frame hg _ hv) ne gu e
    rw [uv] at t; contradiction)
  have cg := d.cross _ (Or.inr (Or.inl rfl)) g hg
  have ch := d.cross _ (Or.inr (Or.inl rfl)) h hh
  have gc := (d.sym g c).trans cg
  have hc := (d.sym h c).trans ch
  have cs := d.cs
  have cu := d.antiremote d.center_out hu
  have cv := d.antiremote d.center_out hv
  have su := d.antiremote d.os hu
  have sv := d.antiremote d.os hv
  have sg := (d.miss g hg).1
  have sh := (d.miss h hh).1
  have ne {a b : V} (e : B a b = true) : a ≠ b := fun eq => by subst b; rw [d.loop] at e; contradiction
  have uG := ((d.boundary _).mp hg).1
  have vG := ((d.boundary _).mp hh).1
  have sep {a b : V} {l : List V} (na : a ∉ l) (mb : b ∈ l) : a ≠ b := fun e => na (e.symm ▸ mb)
  have ug := (d.sym u g).trans gu
  have uh := (d.sym u h).trans hnu
  have nd : [u,g,c,h,v,s].Nodup := by
    have uv' : u ≠ v := fun eq => by subst v; rw [hnu] at hv'; contradiction
    have gh' : g ≠ h := fun eq => by subst h; rw [hnu] at gu; contradiction
    simp [ne ug,(sep d.center_out.2 hu).symm,(sep vG hu).symm,uv',(sep d.os.2 hu).symm,
      ne gc, gh',sep uG hv,(sep d.os.1 hg).symm,ne ch,sep d.center_out.2 hv,ne cs,
      ne hv',(sep d.os.1 hh).symm,(sep d.os.2 hv).symm]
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

theorem has_gate : ∃ p, p ∈ gate := by
  have h := d.three
  cases gate with
  | nil => simp at h
  | cons x _ => exact ⟨x,by simp⟩

private theorem exterior_far {x : V} (hx : Outside xs c i j x) :
    x ∉ gate ∧ x ∉ remote :=
  ⟨fun h => d.disj _ hx (Or.inl h),fun h => d.disj _ hx (Or.inr h)⟩

/-- If x misses i,j, any further leaf v it sees makes a forbidden
double star with centers a gateway and x and leaves i,j,q,v. -/
theorem see (x : V) (hx : x ∈ xs) : B i x = true ∨ B j x = true := by
  apply Classical.byContradiction
  intro no
  have ix : B i x = false := Bool.eq_false_iff.mpr (fun e => no (Or.inl e))
  have jx : B j x = false := Bool.eq_false_iff.mpr (fun e => no (Or.inr e))
  obtain ⟨w,hw⟩ := d.has_gate
  obtain ⟨q,hq,qw⟩ := ((d.boundary w).mp hw).2
  have hi : Outside xs c i j i := Or.inr (Or.inr (Or.inl rfl))
  have hj : Outside xs c i j j := Or.inr (Or.inr (Or.inr rfl))
  have hxx : Outside xs c i j x := Or.inl hx
  have vcase : ∃ v, v ∈ [i,j,s,t] ∧ B v x = true ∧ v ∉ gate ∧
      v ∉ remote ∧ B v w = false := by
    rcases d.touches _ hx with h|h|h|h
    · exact False.elim (no (Or.inl h))
    · exact False.elim (no (Or.inr h))
    · exact ⟨s,by simp,h,d.os.1,d.os.2,(d.miss _ hw).1⟩
    · exact ⟨t,by simp,h,d.ot.1,d.ot.2,(d.miss _ hw).2⟩
  obtain ⟨v,hv,vx,vg,vr,vw⟩ := vcase
  have fx := d.exterior_far hxx
  have fi := d.exterior_far hi
  have fj := d.exterior_far hj
  have ip := d.cross _ hi w hw
  have jp := d.cross _ hj w hw
  have wp := ((d.boundary _).mp hw).1
  have iv : i ≠ v := fun e => by rw [e,vw] at ip; contradiction
  have jv : j ≠ v := fun e => by rw [e,vw] at jp; contradiction
  have xv : x ≠ v := fun e => by rw [e,d.loop] at vx; contradiction
  have ds : (w :: x :: ([i,j,q] ++ [v])).Nodup := by
    have a : w ≠ x := fun e => fx.1 (e ▸ hw)
    have b : w ≠ i := fun e => fi.1 (e ▸ hw)
    have f : w ≠ j := fun e => fj.1 (e ▸ hw)
    have g : w ≠ q := fun e => wp (e.symm ▸ hq)
    have h : w ≠ v := fun e => vg (e ▸ hw)
    have xi : x ≠ i := fun e => d.out.2.1 (e ▸ hx)
    have xj : x ≠ j := fun e => d.out.2.2 (e ▸ hx)
    have xq : x ≠ q := fun e => fx.2 (e.symm ▸ hq)
    have iq : i ≠ q := fun e => fi.2 (e.symm ▸ hq)
    have jq : j ≠ q := fun e => fj.2 (e.symm ▸ hq)
    have qv : q ≠ v := fun e => vr (e ▸ hq)
    simp [a,b,f,g,h,xi,xj,xq,xv,iv,jv,iq,jq,qv,d.ij]
  have bad := Wow199.ZeroMask.double_pendant_bound d.free d.sym d.loop w x
    ((d.sym _ _).trans (d.cross _ hxx w hw)) [i,j,q] [v] ds
    (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨(d.sym _ _).trans ip,(d.sym _ _).trans ix⟩
      · exact ⟨(d.sym _ _).trans jp,(d.sym _ _).trans jx⟩
      · exact ⟨(d.sym w _).trans qw,d.antiremote fx hq⟩)
    (by
      intro a ha
      have eq := List.mem_singleton.mp ha
      subst a
      exact ⟨(d.sym _ _).trans vw,(d.sym _ _).trans vx⟩)
    (by
      have part (a : V) (ha : a ∈ [i,j,q] ++ [v]) :
          a = q ∨ (a ∈ [i,j,s,t] ∧ a ∉ gate ∧ a ∉ remote) := by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with (rfl|rfl|rfl)|rfl
        · exact Or.inr ⟨by simp,fi⟩
        · exact Or.inr ⟨by simp,fj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hv,vg,vr⟩
      intro a ha b hb
      rcases part _ ha with ea|⟨la,fa⟩ <;> rcases part _ hb with eb|⟨lb,fb⟩
      · rw [ea,eb,d.loop]
      · rw [ea,d.sym q b]
        exact d.antiremote fb hq
      · rw [eb]
        exact d.antiremote fa hq
      · exact d.indep _ la _ lb)
  simp at bad

theorem tips : TipData (EdgeOf B) xs c i j := by
  have nz {a b : V} (e : B a b = true) : a ≠ b := by
    intro eq
    subst b
    rw [d.loop] at e
    contradiction
  refine ⟨d.xn,?_,nz d.ci,nz d.cj,d.ij,d.ci,d.cj,d.out,d.see⟩
  obtain ⟨w,hw⟩ := d.has_gate
  obtain ⟨z,hz,zw⟩ := ((d.boundary w).mp hw).2
  have sub (x : V) (h : x ∈ xs ∨ x = c) : Outside xs c i j x :=
    h.imp id Or.inl
  apply three_bound_from_remote (neighborhood_of_no_six d.free d.sym d.loop w)
    ((d.sym w z).trans zw)
  · exact fun h => d.disj z (sub z h) (Or.inr hz)
  · exact fun x h => (d.sym w x).trans (d.cross x (sub x h) w hw)
  · intro x hx e
    have h := d.disj x (sub x hx)
    exact h (Or.inl ((d.boundary x).mpr ⟨fun hm => h (Or.inr hm),z,hz,e⟩))

theorem gateways : GatewayData (EdgeOf B) (Outside xs c i j) gate remote := by
  classical
  refine ⟨fun {x y} e => (d.sym y x).trans e,d.three,?_,d.disj,d.cross⟩
  suffices g : GateSystem B gate remote from fun root hr => g.tours root hr
  refine ⟨d.sym,d.gn,d.rn,?_,?_,d.threeAt,?_,?_,d.completeAcross,?_⟩
  · intro x hx z hz eq
    subst z
    exact ((d.boundary _).mp hx).1 hz
  · intro x hx
    obtain ⟨z,hz,zx⟩ := ((d.boundary x).mp hx).2
    exact ⟨z,hz,(d.sym x z).trans zx⟩
  · intro g hg u hu v hv a b ne
    exact gateway_neighbors_clique B d.free _ _ (d.base hg) u v
      (d.outside_frame hg u hu) (d.outside_frame hg v hv) ne a b
  · exact fun _ hg _ hu _ hv => d.hitsComponent hg hu hv
  · intro w wn wi sub
    refine two_bound_from_leaves (neighborhood_of_no_six d.free d.sym d.loop c)
      d.cs d.ct d.st (by simp [EdgeOf,d.leaves]) d.os.1 d.ot.1 ?_ w wn wi (fun _ hw => sub hw)
    intro x hx
    exact ⟨d.cross _ (Or.inr (Or.inl rfl)) x hx,
      Bool.eq_false_iff.mp (d.miss x hx).1,Bool.eq_false_iff.mp (d.miss x hx).2⟩

/-- End-to-end flexible middle in the symmetric Boolean host. -/
theorem flexible [DecidableEq V] :
    ∃ r l, (r = i ∨ r = j) ∧
      SpanningEnds (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) c r l :=
  flexible_middle d.tips d.gateways

theorem prescribed [DecidableEq V] {e : V} (he : e ∈ xs) :
    ∃ l, SpanningEnds (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) c e l :=
  prescribed_middle d.tips d.gateways he

theorem prescribed_with_clique [DecidableEq V] {e : V} (he : e ∈ xs) {extra : List V}
    (h : ExtraClique (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) extra i j) :
    ∃ l, SpanningEnds (EdgeOf B) (MiddleExtra xs c i j gate remote extra) c e l :=
  prescribed_middle_with_clique d.tips d.gateways he h

/-- Disconnected K cannot be separated from all of F by deleting c.
It suffices to check where K can send an edge outside K. -/
theorem contacts (ck : c ∉ k)
    (boundary : ∀ x ∈ k, ∀ v, B x v = true → v ∉ k → v ≠ c → v ∈ xs) :
    ContactsF (EdgeOf B) xs k := by
  intro w ne sub h
  obtain ⟨u,hu,ouw⟩ := h
  have hw := List.head_mem ne
  have hne (x : V) (hx : x ∈ k) : x ∉ [c] := by
    intro e
    exact ck ((List.mem_singleton.mp e) ▸ hx)
  have reach := d.conn [c] (by simp) _ _ (hne _ (sub _ hw)) (hne _ hu)
  obtain ⟨v,hv,nv,z,hz,edge⟩ :=
    restricted_reach_crosses B (fun x => x ∉ [c]) (fun x => x ∈ w) _ _ reach hw ouw
  refine ⟨z,hz,v,?_,edge⟩
  by_cases vk : v ∈ k
  · exact Or.inr ⟨vk,nv⟩
  · exact Or.inl (boundary _ (sub z hz) _ edge vk (fun e => hv (List.mem_singleton.mpr e)))

end PairHost
#print axioms neighborhood_of_no_six
#print axioms PairHost.three
#print axioms PairHost.completeAcross
#print axioms PairHost.threeAt
#print axioms PairHost.see
#print axioms PairHost.tips
#print axioms PairHost.gateways
#print axioms PairHost.contacts
#print axioms PairHost.flexible
#print axioms PairHost.prescribed
#print axioms PairHost.prescribed_with_clique
end Wow199.Splice

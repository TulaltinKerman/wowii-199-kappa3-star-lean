import PairHost
namespace Wow199.Splice
open Wow199.K14
variable {V : Type} {B : V → V → Bool} {xs gate remote vs : List V} {c i j s t : V}

/-- Incidences needed for the side V_s (mask ijs+, missing some gateway).
The reference leaf t is the opposite leaf. -/
structure VInc (B : V → V → Bool) (xs gate remote vs : List V) (c i j t : V) : Prop where
  sep : ∀ x, PlusGate (Outside xs c i j) gate remote x → x ∉ vs
  tips : ∀ x ∈ vs, B i x = true ∧ B j x = true
  center : ∀ x ∈ vs, B c x = true
  anti : ∀ x ∈ vs, B t x = false
  ot : t ∉ vs
  miss : ∀ x ∈ vs, ∃ u ∈ gate, ¬ EdgeOf B x u

theorem independent_values (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {w : List V} (h : w.Pairwise (fun a b => ¬ EdgeOf B a b)) :
    ∀ x ∈ w, ∀ z ∈ w, B x z = false := by
  induction h with
  | nil => simp
  | @cons a l hu _ ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with ex|mx
    · subst x
      rcases List.mem_cons.mp hy with ey|my
      · subst y; exact loop _
      · exact Bool.eq_false_iff.mpr (hu _ my)
    · rcases List.mem_cons.mp hy with ey|my
      · subst y; exact (sym _ _).trans (Bool.eq_false_iff.mpr (hu _ mx))
      · exact ih x mx y my

namespace PairHost
variable (d : PairHost B xs gate remote c i j s t)
variable (v : VInc B xs gate remote vs c i j t)
include d v

theorem sideBound :
    ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ EdgeOf B x y) →
      (∀ x ∈ w, x ∈ vs) → w.length ≤ 3 := by
  intro w wn wi sub
  have h := neighborhood_of_no_six d.free d.sym d.loop c (t::w)
    (List.nodup_cons.mpr ⟨fun ht => v.ot (sub _ ht),wn⟩)
    (List.pairwise_cons.mpr ⟨fun x hx => Bool.eq_false_iff.mp (v.anti x (sub x hx)),wi⟩)
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact d.ct
      · exact v.center _ (sub _ h))
  exact Nat.le_of_succ_le_succ h

/-- For y in F missing c and t, even a single missed V_s vertex a is
impossible. At centers c,p take leaves t,a on the left and q,y on the right,
where p is missed by a and q is a remote neighbor of p. -/
theorem far_hits_all {y : V} (hy : y ∈ xs) (cy : B c y = false)
    (ty : B t y = false) {a : V} (ha : a ∈ vs) : B y a = true := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp,ap⟩ := v.miss _ ha
  obtain ⟨q,hq,qp⟩ := ((d.boundary p).mp hp).2
  have cc : Outside xs c i j c := Or.inr (Or.inl rfl)
  have yy : Outside xs c i j y := Or.inl hy
  have py := (d.sym p y).trans (d.cross _ yy _ hp)
  have cp := d.cross _ cc _ hp
  have ca := v.center _ ha
  have ta := v.anti _ ha
  have tp := (d.miss p hp).2
  have pa := (d.sym p a).trans (Bool.eq_false_iff.mpr ap)
  have ya := Bool.eq_false_iff.mpr no
  have fy : y ∉ gate ∧ y ∉ remote :=
    ⟨fun m => d.disj _ yy (Or.inl m),fun m => d.disj _ yy (Or.inr m)⟩
  have fa : a ∉ gate ∧ a ∉ remote :=
    ⟨fun m => v.sep _ (Or.inr (Or.inl m)) ha,fun m => v.sep _ (Or.inr (Or.inr m)) ha⟩
  have aq := d.antiremote fa hq
  have yq := d.antiremote fy hq
  have tq := d.antiremote d.ot hq
  have pq := (d.sym p q).trans qp
  have dist : (c::p::([t,a] ++ [q,y])).Nodup := by
    have nz {x z : V} (e : B x z = true) : x ≠ z := by
      intro eq; subst z; rw [d.loop] at e; contradiction
    have cq : c ≠ q := fun e => d.center_out.2 (e.symm ▸ hq)
    have cy' : c ≠ y := fun e => d.out.1 (e.symm ▸ hy)
    have pt : p ≠ t := fun e => d.ot.1 (e ▸ hp)
    have pa' : p ≠ a := fun e => fa.1 (e ▸ hp)
    have ta' : t ≠ a := fun e => v.ot (e.symm ▸ ha)
    have tq' : t ≠ q := fun e => d.ot.2 (e.symm ▸ hq)
    have ty' : t ≠ y := by intro e; rw [←e] at py; rw [d.sym p t,tp] at py; contradiction
    have aq' : a ≠ q := fun e => fa.2 (e.symm ▸ hq)
    have ay' : a ≠ y := fun e => v.sep _ (Or.inl yy) (e ▸ ha)
    have qy' : q ≠ y := fun e => fy.2 (e ▸ hq)
    simp [nz cp,nz d.ct,nz ca,cq,cy',pt,pa',nz pq,nz py,ta',tq',ty',aq',ay',qy']
  have ind : [t,a,q,y].Pairwise (fun x z => ¬ EdgeOf B x z) := by
    have ay := (d.sym a y).trans ya
    have qy := (d.sym q y).trans yq
    simp [List.pairwise_cons,EdgeOf,ta,tq,ty,aq,ay,qy]
  have bad := Wow199.ZeroMask.double_pendant_bound d.free d.sym d.loop c p cp
    [t,a] [q,y] dist (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact ⟨d.ct,(d.sym _ _).trans tp⟩
      · exact ⟨ca,pa⟩) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact ⟨d.antiremote d.center_out hq,pq⟩
      · exact ⟨cy,py⟩) (independent_values d.sym d.loop ind)
  simp at bad

/-- For y seeing t, use centers a,y with a one of the two marked leaves.
Three private neighbors at a and the private leaf t at y are impossible. -/
private theorem near_hits {a y : V} (ha : a = i ∨ a = j) (hy : y ∈ xs)
    (ay : B a y = true) (ty : B t y = true) (w : List V) (wn : w.Nodup)
    (wi : w.Pairwise (fun x z => ¬ EdgeOf B x z))
    (sub : ∀ x ∈ w, x ∈ vs) (len : w.length = 3)
    (avoid : ∀ x ∈ w, B y x = false) : False := by
  have out : Outside xs c i j a := Or.inr (Or.inr ha)
  have at' : B a t = false := d.indep a (by rcases ha with rfl|rfl <;> simp)
    t (by simp)
  have ax (x : V) (hx : x ∈ w) : B a x = true := by
    rcases ha with rfl|rfl
    · exact (v.tips _ (sub _ hx)).1
    · exact (v.tips _ (sub _ hx)).2
  have dist : (a::y::(w ++ [t])).Nodup := by
    have yw : y ∉ w := fun m => v.sep y (Or.inl (Or.inl hy)) (sub _ m)
    have aw : a ∉ w := fun m => v.sep a (Or.inl out) (sub _ m)
    have tw : t ∉ w := fun m => v.ot (sub _ m)
    have neq : a ≠ t := by
      obtain ⟨z,hz⟩ := d.has_gate
      have e := d.cross a out z hz
      intro eq; rw [eq,(d.miss _ hz).2] at e; contradiction
    have yt : y ≠ t := by intro eq; rw [eq,d.loop] at ty; contradiction
    have ayny : a ≠ y := by intro eq; rw [eq,d.loop] at ay; contradiction
    simp [List.nodup_append,wn,aw,yw,neq,yt,ayny]
    exact fun _ hx eq => tw (eq ▸ hx)
  have ind : (w ++ [t]).Pairwise (fun x z => ¬ EdgeOf B x z) := by
    apply List.pairwise_append.mpr
    refine ⟨wi,by simp,?_⟩
    intro x hx z hz
    have e := List.mem_singleton.mp hz
    subst z
    exact Bool.eq_false_iff.mp ((d.sym _ _).trans (v.anti _ (sub x hx)))
  have bad := Wow199.ZeroMask.double_pendant_bound d.free d.sym d.loop a y ay w [t] dist
    (fun x hx => ⟨ax x hx,avoid _ hx⟩)
    (by intro x hx; have e := List.mem_singleton.mp hx; subst x; exact ⟨at',(d.sym _ _).trans ty⟩)
    (independent_values d.sym d.loop ind)
  simp [len] at bad

/-- Every outside vertex sees a member of each independent triple in V_s. -/
theorem triple_contact (y : V) (hy : Outside xs c i j y)
    (w : List V) (wn : w.Nodup) (wi : w.Pairwise (fun x z => ¬ EdgeOf B x z))
    (sub : ∀ x ∈ w, x ∈ vs) (len : w.length = 3) :
    ∃ x ∈ w, EdgeOf B y x := by
  have ne : w ≠ [] := by intro h; rw [h] at len; contradiction
  have hm := List.head_mem ne
  have hv := sub _ hm
  rcases hy with hy | rfl | rfl | rfl
  · apply Classical.byContradiction
    intro no
    have avoid (x : V) (hx : x ∈ w) : B y x = false :=
      Bool.eq_false_iff.mpr (fun e => no ⟨x,hx,e⟩)
    cases ty : B t y with
    | true =>
      rcases d.see y hy with h|h
      · exact d.near_hits v (Or.inl rfl) hy h ty w wn wi sub len avoid
      · exact d.near_hits v (Or.inr rfl) hy h ty w wn wi sub len avoid
    | false =>
      cases cy : B c y with
      | false => exact no ⟨_,hm,d.far_hits_all v hy cy ty hv⟩
      | true =>
        have yt : y ≠ t := by
          obtain ⟨p,hp⟩ := d.has_gate
          have h := d.cross y (Or.inl hy) p hp
          intro eq; rw [eq,(d.miss _ hp).2] at h; contradiction
        have nw : y ∉ w := fun h => v.sep _ (Or.inl (Or.inl hy)) (sub _ h)
        have tw : t ∉ w := fun h => v.ot (sub _ h)
        have ind : (t::y::w).Pairwise (fun x z => ¬ EdgeOf B x z) := by
          refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr
            ⟨fun x hx => Bool.eq_false_iff.mp (avoid x hx),wi⟩⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact Bool.eq_false_iff.mp ty
          · exact Bool.eq_false_iff.mp (v.anti x (sub _ hx))
        have bad := neighborhood_of_no_six d.free d.sym d.loop c (t::y::w)
          (by simp [Ne.symm yt,tw,nw,wn]) ind (by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx
            · exact d.ct
            · exact cy
            · exact v.center _ (sub _ hx))
        simp [len] at bad
  · exact ⟨_,hm,v.center _ hv⟩
  · exact ⟨_,hm,(v.tips _ hv).1⟩
  · exact ⟨_,hm,(v.tips _ hv).2⟩

theorem hit [DecidableEq V] (y : V) (hy : Outside xs c i j y) :
    ThreeBound (EdgeOf B) (fun x => x ∈ vs) y :=
  three_bound_of_hit d.gateways.sym (d.sideBound v) (d.triple_contact v y hy)

end PairHost
#print axioms PairHost.sideBound
#print axioms PairHost.far_hits_all
#print axioms PairHost.triple_contact
#print axioms PairHost.hit
end Wow199.Splice

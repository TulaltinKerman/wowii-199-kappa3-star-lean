import Zones
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000
open Wow199.OneRemote
variable {R G H : V → Prop}

private def sign (a b d e f : Bool) : Bool := legalSingle.contains (mask5 a b d e f + 64)

private theorem table : ∀ a b d e f u v : Bool,
    mask5 a b d e f + (if u then 64 else 0) ∈ legalSingle →
    mask5 d e a b f + (if v then 64 else 0) ∈ legalSingle →
    u = sign a b d e f ∧ v = sign d e a b f ∧
    ((u=true ∧ v=true) ∨
     (u=true ∧ v=false ∧ f=true ∧ d=false ∧ e=false) ∨
     (v=true ∧ u=false ∧ f=true ∧ a=false ∧ b=false) ∨
     (f=false ∧ a=true ∧ b=true ∧ d=false ∧ e=false) ∨
     (f=false ∧ d=true ∧ e=true ∧ a=false ∧ b=false)) := by
  intro a b d e f u v
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases u <;> cases v <;> decide

namespace Zone
variable (d : Zone B c i j s t R G H)
include d

theorem anti {p : V} (gp : G p) : ¬ H p := by
  intro hp
  have h := (d.left p gp).1
  rw [(d.right p hp).2.2.1] at h; contradiction

theorem far {p : V} (gp : G p) : ¬ R p :=
  fun r => ((d.gates _).mpr (.inl gp)).1 ((d.rem _).mp r)

theorem separate {x : V} (a : Belongs B R G x) : ¬ Belongs B R H x := by
  obtain ⟨rx,p,gp,xp⟩ := a
  rintro ⟨_,r,hr,xr⟩
  have no := (d.diff p gp r hr x rx x rx xp xr).2.2.1
  rw [d.sym,xp] at no; contradiction

theorem single {x p : V} (h : Plain R G H x) (out : x ∉ [i,j,s,t,c]) (gp : G p) :
    mask5 (B i x) (B j x) (B s x) (B t x) (B c x) + (if B x p then 64 else 0) ∈ legalSingle := by
  obtain ⟨q,rq,qp⟩ := d.gateWitness gp
  have rem := (d.rem _).mp rq
  have fresh : p ∉ [i,j,s,t,c,q] := by
    intro hp
    change p ∈ [i,j,s,t,c]++[q] at hp
    rcases List.mem_append.mp hp with a|a
    · exact gate_outside ((d.gates _).mpr (.inl gp)) a
    · exact d.far gp ((List.mem_singleton.mp a).symm ▸ rq)
  have fresh' : x ∉ pairFrame i j s t c q p := by
    intro hx
    change x ∈ [i,j,s,t,c]++[q,p] at hx
    rcases List.mem_append.mp hx with a|a
    · exact out a
    simp at a
    rcases a with a|a
    · exact h.1 (a.symm ▸ rq)
    · exact h.2.1 (a.symm ▸ gp)
  have near : ∃ v ∈ [i,j,s,t,c], B x v = true := by
    by_contra no
    exact h.1 ((d.rem x).mpr ⟨out,fun v hv => Bool.eq_false_iff.mpr (fun e => no ⟨v,hv,e⟩)⟩)
  obtain ⟨a,b,y,z,l⟩ := d.left p gp
  have k := pair_gateway_mask_rule_in_host d.sym d.loop d.free d.star rem.1 fresh rem.2
    ((d.sym p i).trans a) ((d.sym p j).trans b) ((d.sym p s).trans y) ((d.sym p t).trans z)
    ((d.sym p c).trans l) ((d.sym p q).trans qp) fresh' near
    ((d.sym x q).trans (d.nonGate h rq))
  unfold hostMask at k
  rwa [d.sym x i,d.sym x j,d.sym x s,d.sym x t,d.sym x c] at k

theorem total (x : V) :
    Side B c i j s t R G H x ∨ Side B c s t i j R H G x ∨ Hub B R G H x := by
  by_cases rx : R x
  · obtain ⟨p,_,_,gp,_,_,xp,_⟩ := ports d.sym d.loop d.free d.conn d.star ((d.rem _).mp rx)
    rcases (d.gates _).mp gp with g|h
    · exact .inl (.inr (.inr ⟨rx,p,g,xp⟩))
    · exact .inr (.inl (.inr (.inr ⟨rx,p,h,xp⟩)))
  by_cases gx : G x
  · exact .inl (.inr (.inl gx))
  by_cases hx : H x
  · exact .inr (.inl (.inr (.inl hx)))
  by_cases out : x ∈ [i,j,s,t,c]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl d.leaves.1))
    · exact .inl (.inl (.inl d.leaves.2))
    · exact .inr (.inl (.inl (.inl d.rev.leaves.1)))
    · exact .inr (.inl (.inl (.inl d.rev.leaves.2)))
    · exact .inr (.inr d.center)
  have h : Plain R G H x := ⟨rx,gx,hx⟩
  have jx : Plain R H G x := ⟨rx,hx,gx⟩
  have out' : x ∉ [s,t,i,j,c] := by simp at out ⊢; grind
  obtain ⟨p,hp⟩ := d.first
  obtain ⟨r,hr⟩ := d.second
  have facts (a : V) (ga : G a) (b : V) (hb : H b) :=
    table _ _ _ _ _ _ _ (d.single h out ga) (d.rev.single jx out' hb)
  have aa (a : V) (ga : G a) : B x a = B x p :=
    (facts a ga r hr).1.trans (facts p hp r hr).1.symm
  have bb (b : V) (hb : H b) : B x b = B x r :=
    (facts p hp b hb).2.1.trans (facts p hp r hr).2.1.symm
  have sep : x ≠ i ∧ x ≠ j ∧ x ≠ s ∧ x ≠ t ∧ x ≠ c := by simpa using out
  rcases (facts p hp r hr).2.2 with ⟨a,b⟩|⟨a,b,f,u,v⟩|⟨b,a,f,u,v⟩|k|k
  · exact .inr (.inr ⟨h,fun k g => (aa k g).trans a,fun k g => (bb k g).trans b⟩)
  · exact .inl (.inl (.inl ⟨h,fun k g => (aa k g).trans a,fun k g => (bb k g).trans b,
      f,u,v,sep.2.2.1,sep.2.2.2.1⟩))
  · exact .inr (.inl (.inl (.inl ⟨jx,fun k g => (bb k g).trans b,fun k g => (aa k g).trans a,
      f,u,v,sep.1,sep.2.1⟩)))
  · exact .inl (.inl (.inr ⟨h,k⟩))
  · exact .inr (.inl (.inl (.inr ⟨jx,k⟩)))

end Zone
#print axioms Zone.total
end Wow199.Multi

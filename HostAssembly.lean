import HostTriple

namespace Wow199.Splice
open Wow199.K14
variable {V : Type} {B : V → V → Bool}
variable {xs gate remote vs ws cl other k bridge extra : List V} {c i j s t : V}
namespace PairHost
variable (d : PairHost B xs gate remote c i j s t)
include d

/-- All vertices of K see c and miss i,j. -/
theorem outside_two (oi : i ∉ k) (oj : j ∉ k)
    (edges : ∀ x ∈ k, B c x = true ∧ B i x = false ∧ B j x = false) :
    TwoBound (EdgeOf B) (fun x => x ∈ k) := by
  apply two_bound_from_leaves (neighborhood_of_no_six d.free d.sym d.loop c)
    d.ci d.cj d.ij (Bool.eq_false_iff.mp (d.indep i (by simp) j (by simp))) oi oj
  intro x hx
  obtain ⟨a,b,f⟩ := edges x hx
  exact ⟨a,Bool.eq_false_iff.mp b,Bool.eq_false_iff.mp f⟩

/-- Conditional host theorem when both V classes and the B-clique are empty.
The two remaining anticompleteness inputs are between K and the gateways
and between K and A. The cut condition is derived by deleting c. -/
theorem no_B [DecidableEq V]
    (h : ExtraClique (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) extra i j)
    (dis : ∀ x, MiddleExtra xs c i j gate remote extra x → x ∉ k)
    (all : ∀ x, MiddleExtra xs c i j gate remote extra x ∨ x ∈ k)
    (kn : k.Nodup) (ke : k ≠ [])
    (edges : ∀ x ∈ k, B c x = true ∧ B i x = false ∧ B j x = false)
    (anti : ∀ x ∈ k, ∀ v, v ∈ gate ∨ v ∈ extra → B x v = false) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  have ck := dis c (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have ik := dis i (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have jk := dis j (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  apply traceable_no_B d.tips d.gateways h dis all kn ke
    (d.outside_two ik jk edges) (fun x hx => (edges _ hx).1)
  apply d.contacts ck
  intro x hx v ev vk vc
  have z := (all v).resolve_right vk
  rcases z with ((f|ec|ei|ej)|(vg|vr))|va
  · exact f
  · exact False.elim (vc ec)
  · subst v
    rw [d.sym x i,(edges _ hx).2.1] at ev
    contradiction
  · subst v
    rw [d.sym x j,(edges _ hx).2.2] at ev
    contradiction
  · rw [anti x hx v (Or.inl vg)] at ev
    contradiction
  · have fx : x ∉ gate ∧ x ∉ remote :=
      ⟨fun m => dis x (Or.inl (Or.inr (Or.inl m))) hx,
       fun m => dis x (Or.inl (Or.inr (Or.inr m))) hx⟩
    rw [d.antiremote fx vr] at ev
    contradiction
  · rw [anti x hx v (Or.inr va)] at ev
    contradiction

/-- Both V classes empty and the B-clique present. Here k = K minus s,t. -/
theorem with_B [DecidableEq V]
    (h : ExtraClique (EdgeOf B) (PlusGate (Outside xs c i j) gate remote) extra i j)
    (dis : ∀ x, MiddleExtra xs c i j gate remote extra x → ¬ (Band s t bridge x ∨ x ∈ k))
    (all : ∀ x, MiddleExtra xs c i j gate remote extra x ∨ Band s t bridge x ∨ x ∈ k)
    (bn : bridge.Nodup) (be : bridge ≠ []) (bc : bridge.Pairwise (EdgeOf B))
    (os : s ∉ bridge) (ot : t ∉ bridge) (cross : ∀ x ∈ bridge, B s x = true ∧ B t x = true)
    (kn : k.Nodup) (edges : ∀ x ∈ k, B c x = true ∧ B i x = false ∧ B j x = false)
    (sep : ∀ x ∈ k, ¬ Band s t bridge x)
    (touch : ∀ x ∈ k, B s x = true ∨ B t x = true)
    (onlyS : ∀ x ∈ k, ∀ y ∈ k, x ≠ y → B t x = false → B t y = false → B x y = true)
    (onlyT : ∀ x ∈ k, ∀ y ∈ k, x ≠ y → B s x = false → B s y = false → B x y = true) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  have ik : i ∉ k := fun m =>
    dis i (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) (Or.inr m)
  have jk : j ∉ k := fun m =>
    dis j (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) (Or.inr m)
  exact traceable_with_B d.tips d.gateways h
    ⟨d.st,d.cs,d.ct,be,bn,bc,os,ot,cross,kn,d.outside_two ik jk edges,
      fun x hx => (edges x hx).1,sep,touch,
      fun x hx y hy ne ax ay => onlyS x hx y hy ne (Bool.eq_false_iff.mpr ax)
        (Bool.eq_false_iff.mpr ay),
      fun x hx y hy ne ax ay => onlyT x hx y hy ne (Bool.eq_false_iff.mpr ax)
        (Bool.eq_false_iff.mpr ay)⟩ dis all

/-- At least one V class nonempty. The independent triple contact rule
follows from the host assumptions. The pairwise rules and partition are inputs. -/
theorem nonempty_side [DecidableEq V] (v : VInc B xs gate remote vs c i j t)
    (vn : vs.Nodup) (ve : vs ≠ [])
    (cn : cl.Nodup) (cc : cl.Pairwise (EdgeOf B)) (ce : cl ≠ [])
    (sep : ∀ x ∈ vs, x ∉ cl)
    (dis : ∀ x, PlusGate (Outside xs c i j) gate remote x → x ∉ cl)
    (cross : ∀ x ∈ vs, ∀ y ∈ cl, B x y = true)
    (shared : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ∀ p ∈ gate,
      B x p = false → B y p = false → B x y = true)
    (o : OppositeData (EdgeOf B) c (SegmentSet xs c i j gate remote vs cl) gate vs ws other)
    (all : ∀ x, SegmentSet xs c i j gate remote vs cl x ∨ x ∈ ws ∨ x ∈ other) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l :=
  traceable_nonempty_side d.tips d.gateways
    ⟨vn,ve,cn,cc,ce,sep,fun _ hx h => h.elim (v.sep _ hx) (dis _ hx),cross,v.tips,
     d.hit v,v.miss,fun x hx y hy ne p hp ax ay =>
       shared x hx y hy ne p hp (Bool.eq_false_iff.mpr ax) (Bool.eq_false_iff.mpr ay)⟩ o all

end PairHost

#print axioms PairHost.outside_two
#print axioms PairHost.no_B
#print axioms PairHost.with_B
#print axioms PairHost.nonempty_side
end Wow199.Splice

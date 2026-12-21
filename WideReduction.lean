import WideContacts
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool}

def TwoLeaves (B : V → V → Bool) (L D : List V) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ AtHead (EdgeOf B) x D ∧ AtTail (EdgeOf B) y D

theorem get_contact {L : List V} {a : V}
    (h : 1 ≤ (L.filter fun w => B w a).length) : ∃ x ∈ L, B x a = true := by
  let W := L.filter (fun w => B w a)
  have ne : W ≠ [] := by
    intro he
    change 1 ≤ W.length at h
    simp [he] at h
  exact ⟨W.head ne,List.mem_filter.mp (List.head_mem ne)⟩

private theorem few [DecidableEq V] {L : List V} {a x : V} (perm : L.Perm (x :: L.erase x))
    (miss : ∀ w ∈ L.erase x, ¬ B w a = true) :
    (L.filter fun w => B w a).length ≤ 1 := by
  rw [(perm.filter _).length_eq]
  have no : ((L.erase x).filter (fun w => B w a)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    exact miss w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2
  rw [List.filter_cons,no]
  split <;> simp

private theorem ends_or_miss [DecidableEq V] {L D : List V} {a b : V}
    (nd : L.Nodup) (ha : D.head? = some a) (hb : D.getLast? = some b)
    (ela : 1 ≤ (L.filter fun w => B w a).length)
    (elb : 1 ≤ (L.filter fun w => B w b).length)
    (no : ¬ TwoLeaves B L D) :
    ∃ x ∈ L, (∀ w ∈ L.erase x, ¬ B w a = true) ∧ (∀ w ∈ L.erase x, ¬ B w b = true) := by
  obtain ⟨x,hx,xa⟩ := get_contact ela
  obtain ⟨y,hy,yb⟩ := get_contact elb
  have same (i j : V) (hi : i ∈ L) (hj : j ∈ L) (ia : B i a = true) (jb : B j b = true) :
      i = j := by
    apply Classical.byContradiction
    intro ne
    refine no ⟨i,hi,j,hj,ne,?_,?_⟩
    · intro v hv
      have e := Option.some.inj (hv.symm.trans ha)
      exact e.symm ▸ ia
    · intro v hv
      have e := Option.some.inj (hv.symm.trans hb)
      exact e.symm ▸ jb
  have xy := same x y hx hy xa yb
  subst y
  have other (w : V) (hw : w ∈ L.erase x) : w ≠ x := by
    intro e
    subst w
    exact nd.not_mem_erase hw
  exact ⟨x,hx,fun w hw e => other w hw (same w x (List.mem_of_mem_erase hw) hx e yb),
    fun w hw e => other w hw (same x w hx (List.mem_of_mem_erase hw) xa e).symm⟩

theorem residue_first [DecidableEq V] (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B) {c i j s t p r g : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hg : StarGateway B [i,j,s,t,c] g)
    (rg : Residue B [i,j,s,t,c] p r g) {ps : List (List V)}
    (mini : MinimumCover (EdgeOf B) (Residue B [i,j,s,t,c] p r) ps) :
    ∃ D ds, MinimumCover (EdgeOf B) (Residue B [i,j,s,t,c] p r) (D::ds) ∧
      TwoLeaves B [i,j,s,t] D ∧ (D::ds).length = ps.length := by
  let L := [i,j,s,t]
  have es : ∀ {u v : V}, EdgeOf B u v → EdgeOf B v u := fun {u v} h => (sym v u).trans h
  have rc {x : V} := residue_contacts (p := p) (r := r) (x := x) sym loop free star
  have gr := gate_many sym loop free star hg
  obtain ⟨D,hd,hgD⟩ := List.mem_flatten.mp ((mini.1.spans g).mpr rg)
  have dn := mini.1.nonempty D hd
  have perm := List.perm_cons_erase hd
  by_cases ok : TwoLeaves B L D
  · exact ⟨D,ps.erase D,⟨cover_perm mini.1 perm,
      fun qs hq => perm.length_eq ▸ mini.2 qs hq⟩,ok,perm.length_eq.symm⟩
  let a := D.head dn
  let b := D.getLast dn
  have ha : D.head? = some a := List.head?_eq_some_head dn
  have hb : D.getLast? = some b := List.getLast?_eq_some_getLast dn
  have ra := (mini.1.spans a).mp (List.mem_flatten.mpr ⟨D,hd,List.mem_of_head? ha⟩)
  have rb := (mini.1.spans b).mp (List.mem_flatten.mpr ⟨D,hd,List.mem_of_getLast? hb⟩)
  obtain ⟨x,hx,ma,mb⟩ := ends_or_miss star.2.1 ha hb (rc ra).1 (rc rb).1 ok
  have px := List.perm_cons_erase hx
  have fa := few px ma
  have fb := few px mb
  have ca : B c a = true := by
    cases h : B c a
    · exact False.elim (Nat.not_le_of_lt (show 1 < 2 by decide) (Nat.le_trans ((rc ra).2 h) fa))
    · rfl
  have cb : B c b = true := by
    cases h : B c b
    · exact False.elim (Nat.not_le_of_lt (show 1 < 2 by decide) (Nat.le_trans ((rc rb).2 h) fb))
    · rfl
  have ag : a ≠ g := by
    intro e
    rw [e] at fa
    omega
  have sub (w : V) (h : w ∈ L.erase x) : w ∈ L := List.mem_of_mem_erase h
  have n : (L.erase x).length = 3 := by
    have h := px.length_eq
    change 4 = (L.erase x).length + 1 at h
    omega
  obtain ⟨D',hd',_,mn⟩ := expose_gateway_by_three_misses es mini hd hgD ag ha hb
    (neighborhood_of_no_six free sym loop c) n (star.2.1.erase x)
    ((star.2.1.erase x).imp_of_mem (fun hu hv _ => star.2.2.1 _ (sub _ hu) _ (sub _ hv)))
    (fun h => ra.1 (List.mem_append_left [c] (sub _ h)))
    (fun h => rb.1 (List.mem_append_left [c] (sub _ h)))
    ca cb (fun w hw => star.2.2.2 w (sub _ hw))
    (fun w hw e => ma w hw (es e)) (fun w hw e => mb w hw (es e))
  refine ⟨D',ps.erase D,mn,?_,perm.length_eq.symm⟩
  have he := List.getLast?_eq_some_getLast (mn.1.nonempty D' (by simp))
  have rv := (mn.1.spans _).mp (List.mem_flatten.mpr ⟨D',by simp,List.mem_of_getLast? he⟩)
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,hy,m,_⟩ := ends_or_miss star.2.1 hd' he (rc rg).1 (rc rv).1 fail
  have fg := few (List.perm_cons_erase hy) m
  omega

#print axioms residue_first
end Wow199.Splice

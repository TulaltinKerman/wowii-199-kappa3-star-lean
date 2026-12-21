import LocalHost
import LocalBound
import WowSingle
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

open Wow199.Packets Wow199.Zero Wow199.OneRemote Wow199.LocalBits
private theorem exposed_bits (sym : ∀ x y, B x y = B y x)
    {c i j s t p q r : V} {D : List V} (dn : D ≠ []) (h : TwoLeaves B [i,j,s,t] D) :
    let z := labels B c [i,j,s,t,c,q,p,r] D
    ∃ x < 4, ∃ y < 4, x ≠ y ∧ z.1.testBit x = true ∧ z.2.testBit y = true := by
  let A := [i,j,s,t,c,q,p,r]
  have pos (x : V) (hx : x ∈ [i,j,s,t]) : ∃ k < 4, lab c A k = x := by
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  obtain ⟨x,hx,y,hy,ne,hf,hl⟩ := h
  obtain ⟨a,ha,ax⟩ := pos x hx
  obtain ⟨b,hb,by'⟩ := pos y hy
  have hd : D.head? = some (D.headD c) := by cases D <;> simp_all only [ne_eq,List.head?_cons,List.headD,not_true_eq_false]
  have tl : D.getLast? = some (D.getLast?.getD c) := by
    rw [List.getLast?_eq_some_getLast dn]; rfl
  have an : a < A.length := by change a < 8; omega
  have bn : b < A.length := by change b < 8; omega
  refine ⟨a,ha,b,hb,fun eq => ne (ax.symm.trans ((congrArg (lab c A) eq).trans by')),?_,?_⟩
  · exact (hostRow_testBit B A (D.headD c) c an).trans
      ((sym _ _).trans (ax.symm ▸ hf _ hd))
  · exact (hostRow_testBit B A (D.getLast?.getD c) c bn).trans
      ((sym _ _).trans (by'.symm ▸ hl _ tl))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem fromGroup [DecidableEq V] (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ w, w ∈ l) := by
  classical
  rcases largeOrDone univ nd all sym loop free conn star hq qp qr hp hr ne wide with path|hard
  · exact path
  obtain ⟨D,ds,mini,ex,lo⟩ := hard
  have hi := localBound sym loop free star hq qp qr hp hr ne wide mini
  let F := [i,j,s,t,c]
  let R := RestrictedReach B (StarRemote B F) q
  let A := [i,j,s,t,c,q,p,r]
  let ps := D::ds
  let ws := ps.map (labels B c A)
  let a := gatewayMask B c i j s t p
  let b := gatewayMask B c i j s t r
  let rows := seed a b (B r p)
  have hlen : (roll rows).length = 8 := by rw [length_roll]; rfl
  have ext (w : V) (hw : w ∈ F) : ¬ R w := fun h => h.right_mem.1 hw
  have ndF : F.Nodup := (realizes_star_frame sym loop c [i,j,s,t] star).2.1
  have nda : A.Nodup := by
    have qnp : q ≠ p := fun eq => hp.1 (eq ▸ hq)
    have qnr : q ≠ r := fun eq => hr.1 (eq ▸ hq)
    change (F++[q,p,r]).Nodup
    refine List.nodup_append.mpr ⟨ndF,by simp [qnp,qnr,ne],?_⟩
    intro x hx y hy eq
    subst y
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact hq.1 hx
    · exact gate_outside hp hx
    · exact gate_outside hr hx
  have out (w : V) (hw : Rest B F q p r w) : w ∉ A := by
    change w ∉ F++[q,p,r]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hw.1 h
    · simp at h
      rcases h with rfl|h|h
      · exact hw.2.1 (.refl _ hq)
      · exact hw.2.2.1 h
      · exact hw.2.2.2 h
  have sig := gateway_signature_from_star sym loop free star hr hq qr
  have rq := (sym r q).trans qr
  obtain ⟨em,bd⟩ := seed_realized sym loop star hq ((sym p q).trans qp) rq nda
  have candidate : Candidate a b (B r p) ws := by
    refine ⟨(gateway_signature_from_star sym loop free star hp hq qp).1,sig.1,wide,?_,?_,?_,?_,
      legal_of_realizes free em,fun ss hs => bestLegal (A := A) (d := c) (rows := rows) sym loop free rfl hlen.symm em bd nda out mini hs⟩
    · simp only [ws,ps,List.length_map,List.length_cons] at hi ⊢
      omega
    · intro z hz
      obtain ⟨P,_,rfl⟩ := List.mem_map.mp hz
      have lt (x : V) : hostRow B A x < 256 := by
        have t' := rowOf_bound (A.map (B x))
        rw [List.length_map,show A.length = 8 from rfl] at t'
        exact t'
      exact ⟨lt (P.headD c),lt (P.getLast?.getD c)⟩
    · intro z hz
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hz
      have dn := mini.1.nonempty P hP
      have touch (x : V) (hx : P.head? = some x ∨ P.getLast? = some x) : ∃ k < 4, (hostRow B A x).testBit k = true := by
        have sub := mini.2.1 P hP x hx
        obtain ⟨v,hv,e⟩ := get_contact (residue_contacts sym loop free star sub).1
        have row (k : Nat) (hk : k < 4) (eq : lab c A k = v) :
            (hostRow B A x).testBit k = true := by
          rw [hostRow_testBit B A x c (show k < A.length by change k < 8; omega),eq,sym x v]
          exact e
        simp at hv
        rcases hv with rfl|rfl|rfl|rfl
        · exact ⟨0,by decide,row 0 (by decide) rfl⟩
        · exact ⟨1,by decide,row 1 (by decide) rfl⟩
        · exact ⟨2,by decide,row 2 (by decide) rfl⟩
        · exact ⟨3,by decide,row 3 (by decide) rfl⟩
      refine ⟨touch (P.headD c) ?_,touch (P.getLast?.getD c) ?_⟩
      · cases P with
        | nil => contradiction
        | cons x xs => exact Or.inl rfl
      · rw [List.getLast?_eq_some_getLast dn]
        exact Or.inr rfl
    · exact ⟨_,_,rfl,exposed_bits (q := q) (p := p) (r := r) sym (mini.1.nonempty D (by simp)) ex⟩
  have ok : HasOrder (pool rows ws) := candidateHasOrder candidate
  · obtain ⟨Q,co,_,_⟩ := reserveBlock univ nd all sym loop free star hq qp qr hp hr ne
    have sub (x : V) (hx : x ∈ Q) : R x := by
      have hs := (co.spans x).mp (List.mem_flatten.mpr ⟨Q,by simp,hx⟩)
      by_cases h : R x
      · exact h
      exfalso
      apply hs
      have d : ([[i],[j],[s],[t],[c],[p],[r]]++[Q]).Pairwise PieceDisjoint := co.disj
      have miss (v : V) (hv : [v] ∈ [[i],[j],[s],[t],[c],[p],[r]]) : x ≠ v :=
        fun e => (List.pairwise_append.mp d).2.2 _ hv Q (by simp) v (by simp) x hx e.symm
      refine ⟨?_,h,miss p (by simp),miss r (by simp)⟩
      intro xF
      exact miss x (by simp at xF; rcases xF with rfl|rfl|rfl|rfl|rfl <;> simp) rfl
    have spread : Spreads B c A R := by
      intro v hv edge w hw
      have he : B q v = true := (sym q v).trans edge
      have g : StarGateway B F v := ⟨fun rv => hv (.step (.refl _ hq) rv he),q,hq,he⟩
      exact ((gateway_signature_from_star sym loop free star g hq he).2.1 w hw.right_mem).mpr hw
    have cv := cover_union co mini.1 (fun _ h1 h2 => h1 h2)
    have full : Cover (EdgeOf B) (fun _ => True) ([i]::[j]::[s]::[t]::[c]::[p]::[r]::Q::ps) := by
      refine ⟨cv.nonempty,cv.paths,cv.disj,?_⟩
      intro w
      exact (cv.spans w).trans (iff_true_intro (or_comm.mp (Classical.em _)))
    have models := pool_models (ps := ps) spread hlen em ext (fun h => hp.1 h.right_mem) (fun h => hr.1 h.right_mem) sub
      (fun P hm x hx => ((mini.1.spans _).mp (List.mem_flatten.mpr ⟨P,hm,hx⟩)).2.1)
    exact ordered_path sym full models ok



#print axioms fromGroup
end Wow199.Multi

import PacketModel
namespace Wow199.Packets
open Wow199.Splice Wow199.Zero Wow199.OneRemote Wow199.ZeroMask Wow199.ZeroBridge Wow199.K14 Wow199.LocalBits
variable {V : Type} {B : V → V → Bool}

/-- This is a predicate entirely on bounded integers and lists.
Each endpoint records all eight contacts. No relation between the
two ends of a single path is required. -/
structure Candidate (m n : Nat) (e : Bool) (w : List (Nat × Nat)) : Prop where
  left : m ∈ masks
  right : n ∈ masks
  wide : 3 ≤ leafCount (m ||| n)
  size : 3 ≤ w.length ∧ w.length ≤ 5
  bounded : ∀ z ∈ w, z.1 < 256 ∧ z.2 < 256
  touch : ∀ z ∈ w, (∃ i < 4, z.1.testBit i = true) ∧ (∃ i < 4, z.2.testBit i = true)
  exposed : ∃ a b, w.head? = some (a,b) ∧
    ∃ x < 4, ∃ y < 4, x ≠ y ∧ a.testBit x = true ∧ b.testBit y = true
  initial : Legal (seed m n e)
  choices : ∀ ss, Picks w ss → Legal (seed m n e ++ ss)

def FiniteGap : Prop :=
  ∃ m n e w, Candidate m n e w ∧ ¬ HasOrder (pool (seed m n e) w)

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
theorem finite_reduction [DecidableEq V] (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ w, w ∈ l) ∨ FiniteGap := by
  classical
  rcases wide_from_star univ nd all sym loop free conn star one hp hr ne wide with path|hard
  · exact Or.inl path
  obtain ⟨D,ds,mini,ex,lo⟩ := hard
  have hi := wide_size sym loop free star one hp hr ne wide mini
  obtain ⟨q,hq,qp⟩ := hp.2
  obtain ⟨u,hu,ur⟩ := hr.2
  let F := [i,j,s,t,c]
  let R := StarRemote B F
  let A := [i,j,s,t,c,q,p,r]
  let ps := D::ds
  let ws := ps.map (labels B c A)
  let a := gatewayMask B c i j s t p
  let b := gatewayMask B c i j s t r
  let rows := seed a b (B r p)
  have hlen : (roll rows).length = 8 := by rw [length_roll]; rfl
  have ext (w : V) (hw : w ∈ F) : ¬ R w := fun h => h.1 hw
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
  have out (w : V) (hw : Residue B F p r w) : w ∉ A := by
    change w ∉ F++[q,p,r]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hw.1 h
    · simp at h
      rcases h with rfl|h|h
      · exact hw.2.1 hq
      · exact hw.2.2.1 h
      · exact hw.2.2.2 h
  have sig := gateway_signature_from_star sym loop free star hr hu ur
  have rq := (sig.2.1 q hq).mpr (one u hu q hq)
  obtain ⟨em,bd⟩ := seed_realized sym loop star hq ((sym p q).trans qp) rq nda
  have candidate : Candidate a b (B r p) ws := by
    refine ⟨(gateway_signature_from_star sym loop free star hp hq qp).1,sig.1,wide,?_,?_,?_,?_,
      legal_of_realizes free em,fun ss hs => picks_legal (A := A) (d := c) (rows := rows) sym loop free rfl hlen.symm em bd nda out mini hs⟩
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
      have touch (x : V) (hx : x ∈ P) : ∃ k < 4, (hostRow B A x).testBit k = true := by
        have sub := (mini.1.spans x).mp (List.mem_flatten.mpr ⟨P,hP,hx⟩)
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
        | cons x xs => simp [List.headD]
      · rw [List.getLast?_eq_some_getLast dn]
        exact List.getLast_mem dn
    · exact ⟨_,_,rfl,exposed_bits (q := q) (p := p) (r := r) sym (mini.1.nonempty D (by simp)) ex⟩
  by_cases ok : HasOrder (pool rows ws)
  · left
    obtain ⟨Q,co,_,_⟩ := remote_block univ nd all sym loop free star one hp hr ne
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
      have g : StarGateway B F v := ⟨hv,q,hq,he⟩
      exact ((gateway_signature_from_star sym loop free star g hq he).2.1 w hw).mpr (one q hq w hw)
    have cv := cover_union co mini.1 (fun _ h1 h2 => h1 h2)
    have full : Cover (EdgeOf B) (fun _ => True) ([i]::[j]::[s]::[t]::[c]::[p]::[r]::Q::ps) := by
      refine ⟨cv.nonempty,cv.paths,cv.disj,?_⟩
      intro w
      exact (cv.spans w).trans (iff_true_intro (or_comm.mp (Classical.em _)))
    have models := pool_models (ps := ps) spread hlen em ext hp.1 hr.1 sub
      (fun P hm x hx => ((mini.1.spans _).mp (List.mem_flatten.mpr ⟨P,hm,hx⟩)).2.1)
    exact ordered_path sym full models ok
  · exact Or.inr ⟨a,b,B r p,ws,candidate,ok⟩

#print axioms finite_reduction
end Wow199.Packets

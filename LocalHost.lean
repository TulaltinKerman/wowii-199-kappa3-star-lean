import VisiblePicks
import PortedCover
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

def Rest (B : V → V → Bool) (F : List V) (q p r x : V) :=
  x ∉ F ∧ ¬ RestrictedReach B (StarRemote B F) q x ∧ x ≠ p ∧ x ≠ r

theorem reserveBlock (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r) :
    ∃ Q, Cover (EdgeOf B) (fun w => ¬ Rest B [i,j,s,t,c] q p r w)
      [[i],[j],[s],[t],[c],[p],[r],Q] ∧
      (∀ w ∈ Q, B p w = true) ∧ (∀ w ∈ Q, B r w = true) := by
  classical
  let F := [i,j,s,t,c]
  let R := RestrictedReach B (StarRemote B F) q
  let Q := univ.filter (fun v => decide (R v))
  have mem (v : V) : v ∈ Q ↔ R v := by simp [Q,all]
  have ndq : Q.Nodup := nd.filter _
  have block := gateway_signature_from_star sym loop free star hp hq qp
  have block' := gateway_signature_from_star sym loop free star hr hq qr
  have clique : Q.Pairwise (EdgeOf B) := by
    apply ndq.imp_of_mem
    intro v w hv hw ne'
    exact block.2.2 v w ((mem v).mp hv) ((mem w).mp hw) ne'
  have qn : Q ≠ [] := by
    have h := (mem q).mpr (.refl q hq)
    intro he; simp [he] at h
  have pc := only_path qn (show VertexPath (EdgeOf B) Q from ⟨ndq,clique_chain clique⟩)
  have ndF : F.Nodup := (realizes_star_frame sym loop c [i,j,s,t] star).2.1
  have nd' : (F ++ [p,r]).Nodup := by
    refine List.nodup_append.mpr ⟨ndF,by simp [ne],?_⟩
    intro x hx y hy eq
    subst y
    simp at hy
    rcases hy with rfl|rfl
    · exact gate_outside hp hx
    · exact gate_outside hr hx
  have cv := cover_union (a_cover_exists (EdgeOf B) _ nd') pc (by
    intro w hw hq
    have rw' := ((mem w).mp hq).right_mem
    rcases List.mem_append.mp hw with h|h
    · exact rw'.1 h
    · simp at h
      rcases h with rfl|rfl
      · exact hp.1 rw'
      · exact hr.1 rw')
  refine ⟨Q,⟨cv.nonempty,cv.paths,cv.disj,?_⟩,?_,?_⟩
  · intro w
    refine (cv.spans w).trans ?_
    simp only [List.mem_append,mem,List.mem_cons,List.not_mem_nil,or_false]
    change (w ∈ F ∨ (w = p ∨ w = r)) ∨ R w ↔ ¬ (w ∉ F ∧ ¬ R w ∧ w ≠ p ∧ w ≠ r)
    simp only [ne_eq]
    grind
  · exact fun w hw => (block.2.1 w ((mem w).mp hw).right_mem).mpr ((mem w).mp hw)
  · exact fun w hw => (block'.2.1 w ((mem w).mp hw).right_mem).mpr ((mem w).mp hw)

theorem largeOrDone [DecidableEq V] (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ w, w ∈ l) ∨ (∃ D ds, Best (EdgeOf B) (Rest B [i,j,s,t,c] q p r) (Residue B [i,j,s,t,c] p r) (D::ds) ∧
      TwoLeaves B [i,j,s,t] D ∧ 2 ≤ ds.length) := by
  classical
  let L := [i,j,s,t]
  let F := [i,j,s,t,c]
  let R := StarRemote B F
  let Y := Rest B F q p r
  have es : ∀ {u v : V}, EdgeOf B u v → EdgeOf B v u := fun {u v} e => (sym v u).trans e

  let C := RestrictedReach B R q
  have rq : C q := .refl q hq
  have pin (v : V) (h : StarGateway B F v) (vq : B q v = true) (x : V)
      (hx : Y x) (xv : B x v = true) : Residue B F p r x := by
    refine ⟨hx.1,fun hrx => hx.2.1 ?_,hx.2.2⟩
    have sig := gateway_signature_from_star sym loop free star h hq vq
    exact (sig.2.1 _ hrx).mp ((sym v x).trans xv)
  have closed (x : V) (hx : Y x) (rx : R x) (y : V) (xy : B x y = true) : Y y := by
    refine ⟨fun yf => ?_,fun cy => hx.2.1 (.step cy rx ((sym y x).trans xy)),?_,?_⟩
    · rw [rx.2 y yf] at xy; contradiction
    · intro eq; subst y; exact (pin _ hp qp x hx xy).2.1 rx
    · intro eq; subst y; exact (pin _ hr qr x hx xy).2.1 rx
  have ends (x : V) (hx : Y x) (nx : ¬ R x) : Residue B F p r x := ⟨hx.1,nx,hx.2.2⟩
  obtain ⟨z,co,tips⟩ := portedCover univ nd all sym loop free conn star closed ends
  obtain ⟨ps,mini⟩ := getBest co tips
  have out (w : V) (hw : w ∈ [p,r]) : StarGateway B F w := by
    simp at hw
    rcases hw with rfl|rfl
    · exact hp
    · exact hr
  have reach := conn [p,r] (by simp) q c
    (fun h => (out _ h).1 hq) (fun h => gate_outside (out _ h) (by simp [F]))
  obtain ⟨g,gn,ng,u,cu,ug⟩ := restricted_reach_crosses B _ C q c reach rq
    (fun h => h.right_mem.1 (by simp [F]))
  have gg : StarGateway B F g := ⟨fun h => ng (.step cu h ug),u,cu.right_mem,ug⟩
  have qg : B q g = true := (sym q g).trans
    (((gateway_signature_from_star sym loop free star gg cu.right_mem ug).2.1 _ hq).mpr
      (restricted_rev sym cu))
  have rg : Y g := ⟨gate_outside gg,ng,fun h => gn (by simp [h]),fun h => gn (by simp [h])⟩
  obtain ⟨D,ds,m,leaves,_⟩ :=
    selectedFirst sym loop free star gg rg (pin _ gg qg) (ends _ rg gg.1) mini
  by_cases big : 2 ≤ ds.length
  · exact Or.inr ⟨D,ds,m,leaves,big⟩
  left
  obtain ⟨Q,hb,pq,rq⟩ := reserveBlock univ nd all sym loop free star hq qp qr hp hr ne
  have d := only_path (m.1.nonempty D (by simp)) (m.1.paths D (by simp))
  have subD (w : V) (hw : w ∈ D) : Y w :=
    (m.1.spans w).mp (List.mem_flatten.mpr ⟨D,by simp,hw⟩)
  have comb := cover_union d hb (fun w hw h => h (subD w hw))
  have go (z : V) (hz : z ∈ L) := wide_start sym star comb (gate_many sym loop free star hp)
    (gate_many sym loop free star hr) wide pq rq leaves hz
  cases ds with
  | nil =>
    obtain ⟨l,hl,span,_⟩ := go i (by simp [L])
    refine ⟨l,hl,fun w => (span w).mpr ?_⟩
    by_cases h : Y w
    · exact Or.inl (by simpa using (m.1.spans w).mpr h)
    · exact Or.inr h
  | cons T tail =>
    have e : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at big
      omega
    subst tail
    have tn := m.1.nonempty T (by simp)
    have tp := m.1.paths T (by simp)
    have subT (w : V) (hw : w ∈ T) : Y w :=
      (m.1.spans w).mp (List.mem_flatten.mpr ⟨T,by simp,hw⟩)
    have head := List.head?_eq_some_head tn
    obtain ⟨z,hz,zt⟩ := get_contact
      (residue_contacts sym loop free star (m.2.1 _ (by simp : T ∈ [D,T]) _ (.inl head))).1
    obtain ⟨l,hl,span,beg⟩ := go z hz
    refine ⟨l.reverse ++ T,join (vertexPath_rev es hl) tp ?_ ?_,?_⟩
    · intro x hx y hy he
      subst y
      rcases (span x).mp (List.mem_reverse.mp hx) with h|h
      · exact (List.pairwise_cons.mp m.1.disj).1 T (by simp) x h x hy rfl
      · exact h (subT x hy)
    · intro u v hu hv
      rw [List.getLast?_reverse,beg] at hu
      rw [head] at hv
      have eu := Option.some.inj hu
      have ev := Option.some.inj hv
      exact eu ▸ ev ▸ zt
    · intro w
      rw [List.mem_append,List.mem_reverse,span]
      by_cases h : Y w
      · have hw := (m.1.spans w).mpr h
        simp at hw
        exact hw.elim (fun d => Or.inl (Or.inl d)) Or.inr
      · exact Or.inl (Or.inr h)


#print axioms largeOrDone
end Wow199.Multi

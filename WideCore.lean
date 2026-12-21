import WideReduction
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}

private theorem two_first [DecidableEq V] {L : List V} (n : L.length = 4)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    ∃ u v, L.Perm [x,y,u,v] := by
  have h := (List.perm_cons_erase hx).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hy)).cons x)
  have len := h.length_eq
  generalize (L.erase x).erase y = l at h len
  cases l with
  | nil => simp [n] at len
  | cons u l =>
    cases l with
    | nil => simp [n] at len
    | cons v l =>
      have e : l = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [n] at len
        change 4 = l.length + 4 at len
        omega
      exact ⟨u,v,by simpa only [e] using h⟩

theorem wide_start [DecidableEq V] {X : V → Prop} {c i j s t p r z : V} {D Q : List V}
    (sym : ∀ a b, B a b = B b a)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (cov : Cover (EdgeOf B) X [D,[i],[j],[s],[t],[c],[p],[r],Q])
    (hp : 2 ≤ ([i,j,s,t].filter fun w => B w p).length)
    (hr : 2 ≤ ([i,j,s,t].filter fun w => B w r).length)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    (pq : ∀ w ∈ Q, B p w = true) (rq : ∀ w ∈ Q, B r w = true)
    (two : TwoLeaves B [i,j,s,t] D) (hz : z ∈ [i,j,s,t]) :
    ∃ l, VertexPath (EdgeOf B) l ∧ (∀ w, w ∈ l ↔ X w) ∧ l.head? = some z := by
  have es : ∀ {u v : V}, EdgeOf B u v → EdgeOf B v u := fun {u v} h => (sym v u).trans h
  have go {x y : V} {A : List V} (hx : x ∈ [i,j,s,t]) (hy : y ∈ [i,j,s,t]) (ne : x ≠ y)
      (a : Cover (EdgeOf B) X [A,[i],[j],[s],[t],[c],[p],[r],Q])
      (dx : AtHead (EdgeOf B) x A) (dy : AtTail (EdgeOf B) y A) (zy : z ≠ y) :
      ∃ l, VertexPath (EdgeOf B) l ∧ (∀ w, w ∈ l ↔ X w) ∧ l.head? = some z := by
    obtain ⟨u,v,perm⟩ := two_first star.1 hx hy ne
    have perm' : ([A,[i],[j],[s],[t],[c],[p],[r],Q]).Perm
        [A,[x],[y],[u],[v],[c],[p],[r],Q] :=
      (((perm.map (fun w => [w])).append_right [[c],[p],[r],Q]).cons A)
    have start := perm.mem_iff.mp hz
    simp [zy] at start
    rw [← gate_counts] at wide
    have edge := star.2.2.2
    exact wide_order es (cover_perm a perm') (edge x hx) (edge y hy)
      (edge u (perm.mem_iff.mpr (by simp))) (edge v (perm.mem_iff.mpr (by simp)))
      pq rq dx dy (wide_link perm hp hr wide) start
  obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := two
  by_cases h : z = y
  · subst z
    exact go hy hx ne.symm (reverse_front_piece es cov)
      (fun w hw => dy w (by simpa using hw))
      (fun w hw => dx w (by simpa using hw)) ne.symm
  · exact go hx hy ne cov dx dy h

theorem only_path {E : V → V → Prop} {D : List V} (dn : D ≠ [])
    (path : VertexPath E D) : Cover E (fun w => w ∈ D) [D] := by
  constructor
  · simpa using dn
  · simpa using path
  · simp
  · simp

theorem remote_block (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r) :
    ∃ Q, Cover (EdgeOf B) (fun w => ¬ Residue B [i,j,s,t,c] p r w)
      [[i],[j],[s],[t],[c],[p],[r],Q] ∧
      (∀ w ∈ Q, B p w = true) ∧ (∀ w ∈ Q, B r w = true) := by
  classical
  let F := [i,j,s,t,c]
  let R := StarRemote B F
  let Q := univ.filter (fun v => decide (R v))
  have mem (v : V) : v ∈ Q ↔ R v := by simp [Q,all]
  have ndq : Q.Nodup := nd.filter _
  obtain ⟨a,ha,ap⟩ := hp.2
  obtain ⟨b,hb,br⟩ := hr.2
  have block := gateway_signature_from_star sym loop free star hp ha ap
  have block' := gateway_signature_from_star sym loop free star hr hb br
  have clique : Q.Pairwise (EdgeOf B) := by
    apply ndq.imp_of_mem
    intro v w hv hw ne'
    exact block.2.2 v w (one a ha v ((mem v).mp hv)) (one a ha w ((mem w).mp hw)) ne'
  have qn : Q ≠ [] := by
    have h := (mem a).mpr ha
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
    have rw' := (mem w).mp hq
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
  · exact fun w hw => (block.2.1 w ((mem w).mp hw)).mpr (one a ha w ((mem w).mp hw))
  · exact fun w hw => (block'.2.1 w ((mem w).mp hw)).mpr (one b hb w ((mem w).mp hw))

#print axioms wide_start
#print axioms remote_block
end Wow199.Splice

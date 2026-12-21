import WideCore
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool}

/-- Unlike a raw mask test this gives an actual cover in the graph, a
rotated and exposed first piece, and all minimum-cover independence facts. -/
def WideObstruction (B : V → V → Bool) (c i j s t p r : V) : Prop :=
  ∃ D ds, MinimumCover (EdgeOf B) (Residue B [i,j,s,t,c] p r) (D::ds) ∧
    TwoLeaves B [i,j,s,t] D ∧ 2 ≤ ds.length

theorem wide_from_star [DecidableEq V] (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r)) :
    (∃ l, VertexPath (EdgeOf B) l ∧ ∀ w, w ∈ l) ∨ WideObstruction B c i j s t p r := by
  classical
  let L := [i,j,s,t]
  let F := [i,j,s,t,c]
  let R := StarRemote B F
  let Y := Residue B F p r
  have es : ∀ {u v : V}, EdgeOf B u v → EdgeOf B v u := fun {u v} e => (sym v u).trans e
  obtain ⟨q,hq,qp⟩ := hp.2
  have out (w : V) (hw : w ∈ [p,r]) : StarGateway B F w := by
    simp at hw
    rcases hw with rfl | rfl
    · exact hp
    · exact hr
  have reach := conn [p,r] (by simp) q c
    (fun h => (out _ h).1 hq) (fun h => gate_outside (out _ h) (by simp [F]))
  obtain ⟨g,gn,gg⟩ := restricted_reach_crosses B _ R q c reach hq (fun h => h.1 (by simp [F]))
  have rg : Y g := ⟨gate_outside gg,gg.1,fun h => gn (by simp [h]),fun h => gn (by simp [h])⟩
  let xs := univ.filter fun w => decide (Y w)
  have eq : (fun x => x ∈ xs) = Y := funext fun x => propext (by simp [xs,all])
  obtain ⟨ps,mini⟩ := exists_minimum_cover (EdgeOf B) xs (nd.filter _)
  rw [eq] at mini
  obtain ⟨D,ds,m,leaves,_⟩ := residue_first sym loop free star gg rg mini
  by_cases big : 2 ≤ ds.length
  · exact Or.inr ⟨D,ds,m,leaves,big⟩
  left
  obtain ⟨Q,hb,pq,rq⟩ := remote_block univ nd all sym loop free star one hp hr ne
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
      (residue_contacts sym loop free star (subT _ (List.mem_of_head? head))).1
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

theorem small_cover_wins {c i j s t p r : V} {ps : List (List V)}
    (h : Cover (EdgeOf B) (Residue B [i,j,s,t,c] p r) ps) (n : ps.length ≤ 2) :
    ¬ WideObstruction B c i j s t p r := by
  rintro ⟨D,ds,m,_,k⟩
  have lt := m.2 ps h
  rw [List.length_cons] at lt
  omega

#print axioms wide_from_star
#print axioms small_cover_wins
end Wow199.Splice

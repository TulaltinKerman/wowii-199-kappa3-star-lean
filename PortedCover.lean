import VisibleCover
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

/-- A component can be preassembled between its two ports.  The third
port is kept unused. -/
theorem ports (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t x : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hx : StarRemote B [i,j,s,t,c] x) :
    ∃ a b d, StarGateway B [i,j,s,t,c] a ∧ StarGateway B [i,j,s,t,c] b ∧
      StarGateway B [i,j,s,t,c] d ∧ B x a = true ∧ B x b = true ∧ B x d = true ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  let R := StarRemote B [i,j,s,t,c]
  obtain ⟨a,b,d,ha,hb,hd,na,nb,nd,ab,ad,bd⟩ :=
    remote_component_has_three_gateways B conn R x c hx
      (fun h => h.1 (by simp)) (fun w hw => hw.2 c (by simp))
  have pick (v : V) (hv : Wow199.K14.Boundary B (RestrictedReach B R x) v) (nv : ¬R v) :
      StarGateway B [i,j,s,t,c] v ∧ B x v = true := by
    obtain ⟨y,xy,yv⟩ := hv.2
    have gv : StarGateway B [i,j,s,t,c] v := ⟨nv,y,xy.right_mem,yv⟩
    have sig := gateway_signature_from_star sym loop free star gv xy.right_mem yv
    exact ⟨gv,(sym x v).trans ((sig.2.1 x hx).mpr (restricted_rev sym xy))⟩
  exact ⟨a,b,d,(pick a ha na).1,(pick b hb nb).1,(pick d hd nd).1,(pick a ha na).2,
    (pick b hb nb).2,(pick d hd nd).2,ab,ad,bd⟩

theorem portedCover (univ : List V) (nd : univ.Nodup) (all : ∀ x, x ∈ univ)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (conn : AvoidTwoConnected B)
    {c i j s t : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (closed : ∀ x, X x → StarRemote B [i,j,s,t,c] x → ∀ y, B x y = true → X y)
    (ends : ∀ x, X x → ¬StarRemote B [i,j,s,t,c] x → D x) :
    ∃ ps, Cover (EdgeOf B) X ps ∧ Shown D ps := by
  classical
  let R := StarRemote B [i,j,s,t,c]
  let count := fun A : V → Prop => (univ.filter fun x => decide (A x)).length
  suffices ∀ k : Nat, ∀ A : V → Prop, count A ≤ k →
      (∀ x, A x → R x → ∀ y, B x y = true → A y) →
      (∀ x, A x → ¬R x → D x) →
      ∃ ps, Cover (EdgeOf B) A ps ∧ Shown D ps from this (count X) X (Nat.le_refl _) closed ends
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A bound cl en
    let pool := univ.filter fun x => decide (A x)
    have mem (u : V) : u ∈ pool ↔ A u := by simp [pool,all]
    by_cases empty : ∃ x, A x ∧ R x
    case neg =>
      have co := a_cover_exists (EdgeOf B) pool (nd.filter _)
      have ae : (fun x => x ∈ pool) = A := funext fun x => propext (mem x)
      rw [ae] at co
      refine ⟨_,co,?_⟩
      intro P hP u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hP
      have t : u=v := by simpa [eq_comm] using hu
      subst u
      exact en v ((mem v).mp hv) (fun h => empty ⟨v,(mem v).mp hv,h⟩)
    obtain ⟨x,ax,rx⟩ := empty
    obtain ⟨a,b,d,ga,gb,_,xa,xb,_,ab,_,_⟩ := ports sym loop free conn star rx
    have sa := gateway_signature_from_star sym loop free star ga rx xa
    have sb := gateway_signature_from_star sym loop free star gb rx xb
    let C := RestrictedReach B R x
    let Q := univ.filter fun v => decide (C v)
    have mc (v : V) : v ∈ Q ↔ C v := by simp [Q,all]
    have sub (v : V) (hv : C v) : A v := by
      unfold C at hv
      induction hv with
      | refl _ => exact ax
      | step h _ e it => exact cl _ it h.right_mem _ e
    have clean (v : V) (hv : v ∈ Q) : ¬ v=a ∧ ¬ v=b := by
      have rv := ((mc v).mp hv).right_mem
      exact ⟨fun h => ga.1 (h ▸ rv),fun h => gb.1 (h ▸ rv)⟩
    have path : VertexPath (EdgeOf B) Q := by
      have ndq : Q.Nodup := nd.filter _
      refine ⟨ndq,clique_chain (ndq.imp_of_mem ?_)⟩
      intro u v hu hv ne
      exact sa.2.2 u v ((mc _).mp hu) ((mc _).mp hv) ne
    have qn : Q ≠ [] := by
      have h := (mc x).mpr (.refl x rx)
      intro eq; simp [eq] at h
    let P := [a] ++ Q ++ [b]
    have pathP : VertexPath (EdgeOf B) P := by
      have p := join (show VertexPath (EdgeOf B) [a] from ⟨by simp,.one a⟩) path
        (by intro u hu v hv eq; subst u; exact (clean v hv).1 (List.mem_singleton.mp hu))
        (by
          intro u v hu hv
          have eq : a=u := Option.some.inj hu
          subst u
          have cv := (mc v).mp (List.mem_of_head? hv)
          exact (sa.2.1 _ cv.right_mem).mpr cv)
      refine join p (show VertexPath (EdgeOf B) [b] from ⟨by simp,.one b⟩) ?_ ?_
      · intro u hu v hv eq
        have vb := List.mem_singleton.mp hv
        subst v
        subst u
        rcases List.mem_append.mp hu with h|h
        · exact ab (List.mem_singleton.mp h).symm
        · exact (clean b h).2 rfl
      · intro u v hu hv
        have eq : b=v := Option.some.inj hv
        subst v
        rw [List.getLast?_append,List.getLast?_eq_some_getLast qn] at hu
        have cu := (mc u).mp (List.mem_of_getLast? (by rw [List.getLast?_eq_some_getLast qn]; exact hu))
        exact (sym u b).trans ((sb.2.1 _ cu.right_mem).mpr cu)
    have memP (v : V) : v ∈ P ↔ v=a ∨ C v ∨ v=b := by simp [P,mc]
    have aa := cl x ax rx a xa
    have ba := cl x ax rx b xb
    have pa (v : V) (hv : v ∈ P) : A v := by
      rcases (memP v).mp hv with rfl|h|rfl
      · exact aa
      · exact sub _ h
      · exact ba
    let Z := fun v => A v ∧ v ∉ P
    have smaller : count Z < k := by
      let rest := univ.filter fun v => decide (Z v)
      have mr (v : V) : v ∈ rest ↔ Z v := by simp [rest,all]
      have nd' : (a::rest).Nodup :=
        List.nodup_cons.mpr ⟨fun h => ((mr a).mp h).2 ((memP a).mpr (.inl rfl)),nd.filter _⟩
      have ss : a::rest ⊆ pool := by
        intro v hv
        apply (mem v).mpr
        rcases List.mem_cons.mp hv with rfl|h
        · exact aa
        · exact ((mr v).mp h).1
      have le := nd'.length_le_of_subset ss
      have rlen : count Z = rest.length := by
        unfold count rest
        congr 2
        funext v
        congr
      rw [rlen]
      exact Nat.lt_of_lt_of_le (show rest.length < count A from le) bound
    have clz (v : V) (hv : Z v) (rv : R v) (w : V) (vw : B v w = true) : Z w := by
      refine ⟨cl v hv.1 rv w vw,fun h => hv.2 ((memP v).mpr (.inr (.inl ?_)))⟩
      rcases (memP w).mp h with rfl|hw|rfl
      · exact (sa.2.1 _ rv).mp ((sym _ v).trans vw)
      · exact .step hw rv ((sym _ v).trans vw)
      · exact (sb.2.1 _ rv).mp ((sym _ v).trans vw)
    obtain ⟨ps,cp,tp⟩ := ih (count Z) smaller Z (Nat.le_refl _) clz (fun v h => en v h.1)
    have pc := only_path (show P ≠ [] by simp [P]) pathP
    have comb := cover_union pc cp (fun _ hv hz => hz.2 hv)
    refine ⟨P::ps,⟨comb.nonempty,comb.paths,comb.disj,?_⟩,?_⟩
    · intro v
      refine (comb.spans v).trans ⟨fun h => h.elim (pa v) And.left,fun av => ?_⟩
      by_cases h : v ∈ P
      · exact .inl h
      · exact .inr ⟨av,h⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · intro u hu
        have e : a=u ∨ b=u := by
          unfold P at hu
          rw [List.getLast?_append] at hu
          simpa using hu
        rcases e with rfl|rfl
        · exact en a aa ga.1
        · exact en b ba gb.1
      exact tp _ ht

#print axioms portedCover
end Wow199.Multi

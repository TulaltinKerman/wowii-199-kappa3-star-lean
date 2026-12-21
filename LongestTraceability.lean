import LongestIndependent
import DominatingStarFrame
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool}

/-- Elementary existence of a greatest element of a nonempty bounded set of natural numbers. -/
private theorem maximum_predicate (P : Nat → Prop) (n : Nat)
    (h : ∃ k ≤ n, P k) : ∃ k, P k ∧ ∀ j ≤ n, P j → j ≤ k := by
  classical
  induction n with
  | zero =>
    obtain ⟨k,hk,hP⟩ := h
    have e : k=0 := by omega
    subst k
    exact ⟨0,hP,fun j hj _ => hj⟩
  | succ n ih =>
    by_cases hn : P (n+1)
    · exact ⟨n+1,hn,fun j hj _ => hj⟩
    · obtain ⟨k,hk,hP⟩ := h
      have hkn : k ≤ n := by
        by_cases hh : k ≤ n
        · exact hh
        · have e : k=n+1 := by omega
          exact False.elim (hn (e ▸ hP))
      obtain ⟨m,hm,hmon⟩ := ih ⟨k,hkn,hP⟩
      refine ⟨m,hm,fun j hj hJ => hmon j ?_ hJ⟩
      by_cases hh : j ≤ n
      · exact hh
      · have e : j=n+1 := by omega
        exact False.elim (hn (e ▸ hJ))

theorem exists_longest (E : V → V → Prop) (enum : List V)
    (all : ∀ x, x ∈ enum) : ∃ p, Longest E p := by
  let P := fun n => ∃ p : List V, VertexPath E p ∧ p.length = n
  have hx : ∃ k ≤ enum.length, P k := ⟨0,Nat.zero_le _,[],⟨by simp,.nil⟩,rfl⟩
  obtain ⟨k,⟨p,hp,hlen⟩,hmax⟩ := maximum_predicate P enum.length hx
  refine ⟨p,hp,?_⟩
  intro q hq
  have hh : q.length ≤ enum.length := hq.1.length_le_of_subset (fun x _ => all x)
  rw [hlen]
  exact hmax q.length hh ⟨q,hq,rfl⟩

theorem longest_spans_of_independence_le_four (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (conn : AvoidTwoConnected B)
    (indepBound : ∀ W : List V, W.Nodup → Independent (Bedge B) W → W.length ≤ 4)
    {p : List V} (max : Longest (Bedge B) p) : ∀ z, z ∈ p := by
  classical
  intro z
  by_cases hz : z ∈ p
  · exact hz
  exfalso
  have hp : 0 < p.length := by
    have h := max.2 [z] ⟨by simp,.one z⟩
    have hh : 1 ≤ p.length := by simpa using h
    omega
  let s := p[0]'hp
  have hs : ¬ Off p s := by intro e; exact e (List.getElem_mem hp)
  have sy {a b} : Bedge B a b → Bedge B b a := fun e => (sym b a).trans e
  have anti (w : V) (hw : Off p w) : B w s = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact no_start_adjacency sy max hp hw (sy e)
  obtain ⟨a,b,c,ha,hb,hc,haP,hbP,hcP,nab,nac,nbc⟩ :=
    remote_component_has_three_gateways B conn (Off p) z s hz hs anti
  have take (v : V) (bd : Wow199.K14.Boundary B (RestrictedReach B (Off p) z) v)
      (vOff : ¬ Off p v) : ∃ (i : Nat) (hi : i < p.length), p[i] = v ∧ Contact B p z i := by
    have vm : v ∈ p := by simpa [Off] using vOff
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp vm
    obtain ⟨w,hw,ew⟩ := bd.2
    exact ⟨i,hi,he,w,hi,hw,by rw [he]; exact (sym v w).trans ew⟩
  obtain ⟨i,hi,hAi,ci⟩ := take a ha haP
  obtain ⟨j,hj,hBj,cj⟩ := take b hb hbP
  obtain ⟨k,hk,hCk,ck⟩ := take c hc hcP
  have eij : i ≠ j := fun e => by subst j; exact nab (hAi.symm.trans hBj)
  have eik : i ≠ k := fun e => by subst k; exact nac (hAi.symm.trans hCk)
  have ejk : j ≠ k := fun e => by subst k; exact nbc (hBj.symm.trans hCk)
  obtain ⟨W,hl,nd,indep⟩ := three_attachments_independent_five sym loop max hz eij eik ejk ci cj ck
  have bad := indepBound W nd indep
  omega

theorem traceable_of_independence_le_four (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (conn : AvoidTwoConnected B)
    (indepBound : ∀ W : List V, W.Nodup → Independent (Bedge B) W → W.length ≤ 4)
    (enum : List V) (all : ∀ x, x ∈ enum) :
    ∃ p, VertexPath (Bedge B) p ∧ ∀ x, x ∈ p := by
  obtain ⟨p,hp⟩ := exists_longest (Bedge B) enum all
  exact ⟨p,hp.1,longest_spans_of_independence_le_four sym loop conn indepBound hp⟩

theorem dominating_star_traceable [DecidableEq V] (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (conn : AvoidTwoConnected B)
    (dom : ∀ c l, IsStar (Bedge B) c l 4 → Dominates (Bedge B) c l)
    (existsStar : ∃ c l, IsStar (Bedge B) c l 4)
    (enum : List V) (all : ∀ x, x ∈ enum) :
    ∃ p, VertexPath (Bedge B) p ∧ ∀ x, x ∈ p :=
  traceable_of_independence_le_four sym loop conn
    (Wow199.ZeroMask.independence_bound_of_dominating_stars free sym loop dom existsStar) enum all

#print axioms traceable_of_independence_le_four
#print axioms dominating_star_traceable
end Wow199.Splice

import LongestDetour
import LongestPair
import DominatingStarBridge
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool}

def Bedge (B : V → V → Bool) : V → V → Prop := fun u v => B u v = true

theorem no_last_adjacency {p : List V} {w : V} {i : Nat}
    (max : Longest (Bedge B) p) (he : i+1 = p.length)
    (outside : w ∉ p) : ¬ Bedge B (p[i]'(by omega)) w := by
  intro e
  have hlast : p.getLast? = some (p[i]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    have ei : p.length-1=i := by omega
    rw [ei,List.getElem?_eq_getElem (by omega)]
  have hb : Boundary (Bedge B) p [w] := by
    intro a b ha hb
    rw [hlast] at ha
    have ha' := Option.some.inj ha
    have hb' : w=b := Option.some.inj hb
    subst a; subst b
    exact e
  have hw : VertexPath (Bedge B) [w] := ⟨by simp,.one w⟩
  have dis : PieceDisjoint p [w] := by
    intro a ha b hb eq
    have ew : b=w := by simpa using hb
    exact outside ((eq.trans ew) ▸ ha)
  have hv := join max.1 hw dis hb
  have hh := max.2 (p++[w]) hv
  simp at hh
  omega

def Off (p : List V) (x : V) : Prop := x ∉ p

def Contact (B : V → V → Bool) (p : List V) (z : V) (i : Nat) : Prop :=
  ∃ (v : V) (hi : i < p.length), RestrictedReach B (Off p) z v ∧ Bedge B p[i] v

theorem contact_has_successor {p : List V} {z : V} {i : Nat}
    (max : Longest (Bedge B) p) (hit : Contact B p z i) : i+1 < p.length := by
  obtain ⟨v,hi,rr,e⟩ := hit
  by_cases h : i+1 < p.length
  · exact h
  · exact False.elim (no_last_adjacency max (by omega) rr.right_mem e)

theorem successor_no_component_edge (sym : ∀ x y, B x y = B y x)
    {p : List V} {z w : V} {i : Nat} (max : Longest (Bedge B) p)
    (hi : i+1 < p.length) (hit : Contact B p z i)
    (hw : RestrictedReach B (Off p) z w) :
    ¬ Bedge B p[i+1] w := by
  intro e
  obtain ⟨v,_,hr,hv⟩ := hit
  obtain ⟨q,qp,qne,qd,qh,qt⟩ := component_detour sym hr hw
  exact no_consecutive_attachment max hi qp qne qd qh qt hv ((sym w p[i+1]).trans e)

theorem successors_no_edge (sym : ∀ x y, B x y = B y x)
    {p : List V} {z : V} {i j : Nat} (max : Longest (Bedge B) p)
    (hi : i+1 < p.length) (hj : j+1 < p.length)
    (e : i ≠ j) (hitI : Contact B p z i) (hitJ : Contact B p z j) :
    ¬ Bedge B p[i+1] p[j+1] := by
  intro h
  obtain ⟨u,_,ru,eu⟩ := hitI
  obtain ⟨v,_,rv,ev⟩ := hitJ
  have sy {a b} : Bedge B a b → Bedge B b a := fun h => (sym b a).trans h
  by_cases o : i < j
  · obtain ⟨q,qp,qne,qd,qh,qt⟩ := component_detour sym ru rv
    exact no_pair_successor sy max o hj qp qne qd qh qt eu (sy ev) h
  · obtain ⟨q,qp,qne,qd,qh,qt⟩ := component_detour sym rv ru
    exact no_pair_successor sy max (show j < i by omega) hi qp qne qd qh qt ev
      (sy eu) (sy h)

theorem independent_of_pairwise (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {W : List V} (h : W.Pairwise (fun u v => ¬ Bedge B u v)) :
    Independent (Bedge B) W := by
  induction h with
  | nil => simp [Independent]
  | @cons a l hw ht ih =>
    intro x hx y hy ey
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      rcases List.mem_cons.mp hy with hy|hy
      · subst y
        change B a a = true at ey
        rw [loop] at ey
        contradiction
      · exact hw y hy ey
    · rcases List.mem_cons.mp hy with hy|hy
      · subst y
        exact hw x hx ((sym a x).trans ey)
      · exact ih x hx y hy ey

theorem three_attachments_independent_five (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false)
    {p : List V} {z : V} {i j k : Nat} (max : Longest (Bedge B) p) (hz : z ∉ p)
    (eij : i ≠ j) (eik : i ≠ k) (ejk : j ≠ k)
    (ci : Contact B p z i) (cj : Contact B p z j) (ck : Contact B p z k) :
    ∃ W, W.length = 5 ∧ W.Nodup ∧ Independent (Bedge B) W := by
  have hi := contact_has_successor max ci
  have hj := contact_has_successor max cj
  have hk := contact_has_successor max ck
  have h0 : 0 < p.length := by omega
  let a := p[0]
  let b := p[i+1]
  let c := p[j+1]
  let d := p[k+1]
  have sy {a b} : Bedge B a b → Bedge B b a := fun h => (sym b a).trans h
  have n_ab : a ≠ b := fun e => by have := max.1.1.eq_of_getElem_eq h0 hi e; omega
  have n_ac : a ≠ c := fun e => by have := max.1.1.eq_of_getElem_eq h0 hj e; omega
  have n_ad : a ≠ d := fun e => by have := max.1.1.eq_of_getElem_eq h0 hk e; omega
  have n_bc : b ≠ c := fun e => by have := max.1.1.eq_of_getElem_eq hi hj e; omega
  have n_bd : b ≠ d := fun e => by have := max.1.1.eq_of_getElem_eq hi hk e; omega
  have n_cd : c ≠ d := fun e => by have := max.1.1.eq_of_getElem_eq hj hk e; omega
  have n_z {x : V} (hx : x ∈ p) : x ≠ z := fun e => hz (e ▸ hx)
  have n_az : a ≠ z := n_z (List.getElem_mem h0)
  have n_bz : b ≠ z := n_z (List.getElem_mem hi)
  have n_cz : c ≠ z := n_z (List.getElem_mem hj)
  have n_dz : d ≠ z := n_z (List.getElem_mem hk)
  have m_az : ¬ Bedge B a z := no_start_adjacency sy max h0 hz
  have m_bz : ¬ Bedge B b z := successor_no_component_edge sym max hi ci (.refl _ hz)
  have m_cz : ¬ Bedge B c z := successor_no_component_edge sym max hj cj (.refl _ hz)
  have m_dz : ¬ Bedge B d z := successor_no_component_edge sym max hk ck (.refl _ hz)
  have m_bc : ¬ Bedge B b c := successors_no_edge sym max hi hj eij ci cj
  have m_bd : ¬ Bedge B b d := successors_no_edge sym max hi hk eik ci ck
  have m_cd : ¬ Bedge B c d := successors_no_edge sym max hj hk ejk cj ck
  have mh (j : Nat) (hj : j+1 < p.length) (h : Contact B p z j) :
      ¬ Bedge B a p[j+1] := by
    obtain ⟨w,_,rr,e⟩ := h
    exact no_head_successor sy max hj rr.right_mem e
  have m_ab : ¬ Bedge B a b := mh i hi ci
  have m_ac : ¬ Bedge B a c := mh j hj cj
  have m_ad : ¬ Bedge B a d := mh k hk ck
  refine ⟨[a,b,c,d,z],rfl,?_,independent_of_pairwise sym loop ?_⟩
  · simp [List.nodup_cons,n_ab,n_ac,n_ad,n_bc,n_bd,n_cd,n_az,n_bz,n_cz,n_dz]
  · simp [List.pairwise_cons,m_ab,m_ac,m_ad,m_bc,m_bd,m_cd,m_az,m_bz,m_cz,m_dz]

#print axioms three_attachments_independent_five
end Wow199.Splice

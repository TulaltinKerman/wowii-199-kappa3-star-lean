import PairHostFromStar
import OneRemoteHostPairTypes
import OneRemoteOppositeTriples

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge Wow199.Zero Wow199.ZeroMask Wow199.LocalBits
variable {V : Type} {B : V → V → Bool} {c i j s t x y p : V}

private theorem bitRow₇ (a b d e f h : Bool) :
    rowOf [a,b,d,e,f,false,h] = mask5 a b d e f + (if h then 64 else 0) := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases h <;> rfl
private theorem bitRow₈ (a b d e f h k : Bool) :
    rowOf [a,b,d,e,f,false,h,k] = mask5 a b d e f + (if h then 64 else 0) + (if k then 128 else 0) := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases h <;> cases k <;> rfl

private theorem pair_inputs (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4) (pair : CommonPair B c i j s t)
    (hp : StarGateway B [i,j,s,t,c] p) :
    ∃ q, StarRemote B [i,j,s,t,c] q ∧
      Realizes (EdgeOf B) (roll [0,51]) (lab c (pairFrame i j s t c q p)) := by
  obtain ⟨q,hq,hqp⟩ := hp.2
  obtain ⟨pi,pj,ps,pt,pc⟩ := pair p hp
  have pf : p ∉ [i,j,s,t,c,q] := by
    intro h
    have h' : p ∈ [i,j,s,t,c] ++ [q] := h
    rcases List.mem_append.mp h' with a | b
    · rw [hq.2 p a] at hqp
      contradiction
    · have eq := List.mem_singleton.mp b
      exact hp.1 (eq.symm ▸ hq)
  exact ⟨q,hq,realizes_pair_frame sym loop star hq.1 pf hq.2 pi pj ps pt pc ((sym p q).trans hqp)⟩

private theorem ext_input (sym : ∀ u v, B u v = B v u)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q)
    (hp : StarGateway B [i,j,s,t,c] p) (hx : PairExterior B [i,j,s,t,c] x) :
    x ∉ pairFrame i j s t c q p ∧ B x q = false := by
  constructor
  · intro h
    have h' : x ∈ [i,j,s,t,c] ++ [q,p] := h
    rcases List.mem_append.mp h' with a | b
    · exact hx.1 a
    · simp at b
      rcases b with b | b
      · exact hx.2.1 (b.symm ▸ hq)
      · exact hx.2.2 (b.symm ▸ hp)
  · apply Bool.eq_false_iff.mpr
    intro e
    exact hx.2.2 ⟨hx.2.1,q,hq,(sym q x).trans e⟩

theorem exterior_same_mask_edge (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (ne : x ≠ y) (xp : B x p = false) (yp : B y p = false)
    {m : Nat} (hm : m ∈ ([3,12,20,23,24,27] : List Nat))
    (xm : hostMask B x i j s t c = m) (ym : hostMask B y i j s t c = m) :
    B x y = true := by
  obtain ⟨q,hq,base⟩ := pair_inputs sym loop star pair hp
  obtain ⟨xf,xq⟩ := ext_input sym hq hp hx
  obtain ⟨yf,yq⟩ := ext_input sym hq hp hy
  exact same_type_common_miss_forces_edge sym loop free base xf yf ne.symm xq yq xp yp hm xm ym

theorem exterior_opposite_mask_edge (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (xm : hostMask B x i j s t c = 23) (ym : hostMask B y i j s t c = 27) :
    B x y = (B x p == B y p) := by
  obtain ⟨q,hq,base⟩ := pair_inputs sym loop star pair hp
  obtain ⟨xf,xq⟩ := ext_input sym hq hp hx
  obtain ⟨yf,yq⟩ := ext_input sym hq hp hy
  have ne : y ≠ x := by
    intro e; subst y; omega
  exact opposite_types_in_host sym loop free base xf yf ne xq yq xm ym

/-- Generic two-vertex transfer from a verified local forbidden-tree row. -/
theorem exterior_pair_forbidden (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (ne : x ≠ y) {a b : Nat} {certificate : List Nat}
    (ax : hostMask B x i j s t c + (if B x p then 64 else 0) = a)
    (ay : hostMask B y i j s t c + (if B y p then 64 else 0) +
      (if B y x then 128 else 0) = b)
    (cert : Certificate [0,51,a,b] certificate) : False := by
  obtain ⟨q,hq,base⟩ := pair_inputs sym loop star pair hp
  obtain ⟨xf,xq⟩ := ext_input sym hq hp hx
  obtain ⟨yf,yq⟩ := ext_input sym hq hp hy
  let S := pairFrame i j s t c q p
  have rowx : hostRow B S x = a := by
    change rowOf [B x i,B x j,B x s,B x t,B x c,B x q,B x p] = a
    rw [xq,bitRow₇]
    exact ax
  have rowy : hostRow B (S++[x]) y = b := by
    change rowOf [B y i,B y j,B y s,B y t,B y c,B y q,B y p,B y x] = b
    rw [yq,bitRow₈]
    exact ay
  have yf' : y ∉ S++[x] := by simp [S,yf,ne.symm]
  obtain ⟨re,bo,len⟩ := hostRow_realizes_snoc sym loop (by rfl : S.length = (roll [0,51]).length)
    base_bounded base xf
  have model := (hostRow_realizes_snoc sym loop len bo re yf').1
  rw [rowx,rowy] at model
  exact no_realization_of_certificate free cert model

theorem ordinary_three_cliques (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (ne : x ≠ y) {m : Nat} (hm : m ∈ ([3,12,20,24] : List Nat))
    (xm : hostMask B x i j s t c = m) (ym : hostMask B y i j s t c = m) :
    B x y = true := by
  have widen : m ∈ ([3,12,20,24,28] : List Nat) := by simp at hm ⊢; omega
  have hm' : m ∈ ([3,12,20,23,24,27] : List Nat) := by simp at hm ⊢; omega
  have xp := fixed_types_never_touch widen (by simpa [xm] using exterior_row sym loop free star pair hx hp)
  have yp := fixed_types_never_touch widen (by simpa [ym] using exterior_row sym loop free star pair hy hp)
  exact exterior_same_mask_edge sym loop free star pair hp hx hy ne xp yp hm' xm ym

theorem ordinary_A_anticomplete (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (xm : hostMask B x i j s t c = 3)
    (ym : hostMask B y i j s t c ∈ ([20,24,28] : List Nat)) :
    B x y = false := by
  have ne : x ≠ y := by intro e; subst y; simp [xm] at ym
  have hx' : hostMask B x i j s t c ∈ ([3,12,20,24,28] : List Nat) := by simp [xm]
  have hy' : hostMask B y i j s t c ∈ ([3,12,20,24,28] : List Nat) := by simp at ym ⊢; omega
  have xp := fixed_types_never_touch hx' (exterior_row sym loop free star pair hx hp)
  have yp := fixed_types_never_touch hy' (exterior_row sym loop free star pair hy hp)
  cases h : B x y
  · rfl
  · exfalso
    have hyx : B y x = true := (sym y x).trans h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ym
    rcases ym with m | m | m
    · exact exterior_pair_forbidden sym loop free star pair hp hx hy ne (by simp [xm,xp])
        (by simp [m,yp,hyx]) witness_56
    · exact exterior_pair_forbidden sym loop free star pair hp hx hy ne (by simp [xm,xp])
        (by simp [m,yp,hyx]) witness_57
    · exact exterior_pair_forbidden sym loop free star pair hp hx hy ne (by simp [xm,xp])
        (by simp [m,yp,hyx]) witness_58

#print axioms exterior_same_mask_edge
#print axioms exterior_opposite_mask_edge
#print axioms exterior_pair_forbidden
#print axioms ordinary_three_cliques
#print axioms ordinary_A_anticomplete
end Wow199.Splice

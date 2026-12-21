import GatewayGapAssembly

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

private theorem merge_first {X : V → Prop} {a b : List V} {rest : List (List V)}
    (cov : Cover E X (a::b::rest)) (e : Boundary E a b) :
    Cover E X ((a++b)::rest) := by
  have h := List.pairwise_cons.mp cov.disj
  have g := List.pairwise_cons.mp h.2
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.append_ne_nil_of_left_ne_nil (cov.nonempty a (by simp)) b
    · exact cov.nonempty q (by simp [hq])
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact join (cov.paths a (by simp)) (cov.paths b (by simp)) (h.1 b (by simp)) e
    · exact cov.paths q (by simp [hq])
  · refine List.pairwise_cons.mpr ⟨?_,g.2⟩
    intro q hq x hx y hy
    rcases List.mem_append.mp hx with ha | hb
    · exact h.1 q (by simp [hq]) x ha y hy
    · exact g.1 q hq x hb y hy
  · intro x
    simpa only [List.flatten_cons,List.append_assoc] using cov.spans x

private theorem three_tips {c i j : V} (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j)
    (edge : E c i) : Cover E (fun x => x = c ∨ x = i ∨ x = j) [[c,i],[j]] := by
  constructor
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl <;> simp
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨by simp [ci],.cons edge (.one i)⟩
    · exact ⟨by simp,.one j⟩
  · refine .cons ?_ (by simp)
    intro q hq
    have eq : q = [j] := by simpa using hq
    subst q
    intro x hx y hy
    have yj : y = j := by simpa using hy
    subst y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact cj
    · exact ij
  · intro x
    simp

/-- If F can be covered by at most two paths, build the flexible marked
outside cover, exposing the center and one of the two leaves. -/
theorem flexible_outer_small {X : V → Prop} {ps : List (List V)} {c i j : V}
    (cov : Cover E X ps) (n : ps.length ≤ 2)
    (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j)
    (hi : E c i) (hj : E c j)
    (outside : ¬ X c ∧ ¬ X i ∧ ¬ X j)
    (see : ∀ x, X x → E i x ∨ E j x) :
    ∃ a m r, (r = i ∨ r = j) ∧ a.head? = some c ∧ m.length ≤ 1 ∧
      Cover E (fun x => X x ∨ x = c ∨ x = i ∨ x = j) (a::(m++[[r]])) := by
  have main (i j : V) (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j) (hi : E c i)
      (outside : ¬ X c ∧ ¬ X i ∧ ¬ X j) (p : List V) (rest : List (List V))
      (cov : Cover E X (p::rest)) (e : ∀ x, p.head? = some x → E i x) :
      Cover E (fun x => X x ∨ x = c ∨ x = i ∨ x = j) ((c::i::p)::(rest++[[j]])) := by
    have cc := cover_union (three_tips ci cj ij hi) cov
      (by intro v h hv; rcases h with h | h | h
          · subst v; exact outside.1 hv
          · subst v; exact outside.2.1 hv
          · subst v; exact outside.2.2 hv)
    have perm : ([[c,i],[j]]++(p::rest)).Perm ([c,i]::p::(rest++[[j]])) := by
      exact (List.perm_append_comm (l₁ := [[j]]) (l₂ := p::rest)).cons [c,i]
    have mm := merge_first (cover_perm cc perm)
      (by intro x y hx hy
          have eq : i = x := Option.some.inj hx
          subst x
          exact e y hy)
    exact { mm with spans := fun v => (mm.spans v).trans or_comm }
  cases ps with
  | nil =>
    refine ⟨[c,i],[],j,Or.inr rfl,rfl,by simp,?_⟩
    have tips := three_tips ci cj ij hi
    have h (x : V) : ¬ X x := by
      intro hx
      have hnil := (cov.spans x).mpr hx
      simp at hnil
    exact { tips with spans := fun x => by simp [h x] }
  | cons p rest =>
    have rn : rest.length ≤ 1 := Nat.le_of_succ_le_succ n
    have pn := cov.nonempty p (by simp)
    let x := p.head pn
    have hhead : p.head? = some x := List.head?_eq_some_head pn
    have hx : X x := (cov.spans x).mp (by simp [List.mem_of_head? hhead])
    rcases see x hx with h | h
    · exact ⟨c::i::p,rest,j,Or.inr rfl,rfl,rn,main i j ci cj ij hi outside p rest cov
        (fun y hy => (Option.some.inj (hhead.symm.trans hy)) ▸ h)⟩
    · have cv := main j i cj ci ij.symm hj ⟨outside.1,outside.2.2,outside.2.1⟩ p rest cov
        (fun y hy => (Option.some.inj (hhead.symm.trans hy)) ▸ h)
      refine ⟨c::j::p,rest,i,Or.inl rfl,rfl,rn,?_⟩
      exact { cv with spans := fun x => by simpa only [@or_comm (x = j) (x = i)] using cv.spans x }

/-- End-to-end assembly of the flexible middle segment for the cases of
zero, one or two F pieces. Vertices outside this middle segment are not covered. -/
theorem flexible_middle_small [DecidableEq V] {X : V → Prop} {ps : List (List V)}
    {c i j : V} {gate remote : List V}
    (cov : Cover E X ps) (n : ps.length ≤ 2)
    (ci : c ≠ i) (cj : c ≠ j) (ij : i ≠ j) (hi : E c i) (hj : E c j)
    (outside : ¬ X c ∧ ¬ X i ∧ ¬ X j)
    (see : ∀ x, X x → E i x ∨ E j x)
    (sym : ∀ {x y : V}, E x y → E y x)
    (gn : gate.Nodup) (g3 : 3 ≤ gate.length) {root : V} (gr : root ∈ gate)
    (gb : ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
      (∀ x ∈ w, x ∈ gate) → w.length ≤ 2)
    (rn : remote.Nodup) (rc : remote.Pairwise E) (re : remote ≠ [])
    (dc : PieceDisjoint gate remote) (gc : ∀ x ∈ gate, ∀ y ∈ remote, E x y)
    (disj : ∀ x, (X x ∨ x = c ∨ x = i ∨ x = j) → ¬ (x ∈ gate ∨ x ∈ remote))
    (cross : ∀ x, (X x ∨ x = c ∨ x = i ∨ x = j) → ∀ y ∈ gate, E x y) :
    ∃ l r, (r = i ∨ r = j) ∧ l.head? = some c ∧ l.getLast? = some r ∧
      VertexPath E l ∧ (∀ x, x ∈ l ↔ (X x ∨ x = c ∨ x = i ∨ x = j) ∨ (x ∈ gate ∨ x ∈ remote)) := by
  obtain ⟨a,m,r,hr,ah,ml,houter⟩ := flexible_outer_small cov n ci cj ij hi hj outside see
  obtain ⟨⟨g,_,ge,one⟩,⟨u,v,_,ue,ve,two⟩⟩ := gateway_ended_covers sym gn g3 gr gb rn rc re dc gc
  cases m with
  | nil =>
    obtain ⟨h,s,hh,hl⟩ := fill_one_gap houter one ge disj sym cross
    exact ⟨[a,g,[r]].flatten,r,hr,hh.trans ah,hl,h,s⟩
  | cons b rest =>
    have eq : rest = [] := List.eq_nil_iff_length_eq_zero.mpr (by change rest.length + 1 ≤ 1 at ml; omega)
    subst rest
    obtain ⟨h,s,hh,hl⟩ := fill_two_gaps houter two ue ve disj sym cross
    exact ⟨[a,u,b,v,[r]].flatten,r,hr,hh.trans ah,hl,h,s⟩

#print axioms flexible_middle_small
#print axioms flexible_outer_small
end Wow199.Splice

import GatewayPathBridge

namespace Wow199.Splice
variable {V : Type} {E : V → V → Prop}

def EndsIn (xs p : List V) : Prop :=
  (∃ x ∈ xs, p.head? = some x) ∧ (∃ x ∈ xs, p.getLast? = some x)

private theorem cutPaths {p q : List V} (h : VertexPath E (p++q)) :
    VertexPath E p ∧ VertexPath E q ∧ PieceDisjoint p q := by
  have hd := List.nodup_append.mp h.1
  exact ⟨by simpa using vertexPath_take h p.length,
    by simpa using vertexPath_drop h p.length, hd.2.2⟩

/-- The gateway set and its adjacent clique admit both a single spanning
path and a cover by two paths, all ends gateways and a requested head fixed. -/
theorem gateway_ended_covers [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    {xs cl : List V} (nd : xs.Nodup) (n : 3 ≤ xs.length) {root : V} (hm : root ∈ xs)
    (bound : ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) →
      (∀ x ∈ w, x ∈ xs) → w.length ≤ 2)
    (hn : cl.Nodup) (hc : cl.Pairwise E) (cn : cl ≠ [])
    (dc : PieceDisjoint xs cl) (cross : ∀ x ∈ xs, ∀ y ∈ cl, E x y) :
    (∃ p, p.head? = some root ∧ EndsIn xs p ∧ Cover E (fun x => x ∈ xs ∨ x ∈ cl) [p]) ∧
    (∃ a b, a.head? = some root ∧ EndsIn xs a ∧ EndsIn xs b ∧
      Cover E (fun x => x ∈ xs ∨ x ∈ cl) [a,b]) := by
  obtain ⟨p,q,pn,qn,pr,c,len⟩ := two_gateway_pieces sym nd n hm bound
  have px : p ⊆ xs := fun x h => (c.spans x).mp (by simp [h])
  have qx : q ⊆ xs := fun x h => (c.spans x).mp (by simp [h])
  have hfull : VertexPath E (p++cl++q) :=
    bridge_pieces_by_clique (c.paths p (by simp)) (c.paths q (by simp))
      hn hc cn ((List.pairwise_cons.mp c.disj).1 q (by simp))
      (fun x hx y hy => dc x (px hx) y hy)
      (fun x hx y hy h => dc y (qx hy) x hx h.symm)
      (fun x hx y hy => cross x (px hx) y hy)
      (fun x hx y hy => sym (cross y (qx hy) x hx))
  have qp (v : V) : (v ∈ p ∨ v ∈ q) ↔ v ∈ xs := by
    simpa using c.spans v
  have hs (v : V) : v ∈ p++cl++q ↔ v ∈ xs ∨ v ∈ cl := by
    simp only [List.mem_append, ← qp v]; simp only [or_assoc, or_comm]
  have lastQ := List.getLast?_eq_some_getLast qn
  have lastIn : q.getLast qn ∈ xs := qx (List.mem_of_getLast? lastQ)
  have fullHead : (p++cl++q).head? = some root := by simp [List.head?_append,pr]
  have fullLast : (p++cl++q).getLast? = some (q.getLast qn) := by
    simp [List.getLast?_append,lastQ]
  constructor
  · refine ⟨p++cl++q,fullHead,⟨⟨root,hm,fullHead⟩,⟨_,lastIn,fullLast⟩⟩,⟨?_,?_,by simp,?_⟩⟩
    · intro t ht; have eq : t = p++cl++q := by simpa using ht
      subst t
      intro h; rw [h] at fullHead; simp at fullHead
    · intro t ht; have eq : t = p++cl++q := by simpa using ht
      exact eq ▸ hfull
    · intro v; simpa using hs v
  have mkTwo (a b : List V) (eq : a++b = p++cl++q)
      (ah : a.head? = some root) (ea : EndsIn xs a) (eb : EndsIn xs b) :
      ∃ a b, a.head? = some root ∧ EndsIn xs a ∧ EndsIn xs b ∧
        Cover E (fun x => x ∈ xs ∨ x ∈ cl) [a,b] := by
    have h := cutPaths (eq.symm ▸ hfull : VertexPath E (a++b))
    have endNonempty {t : List V} (e : EndsIn xs t) : t ≠ [] := by
      obtain ⟨x,_,hx⟩ := e.1
      intro hh; simp [hh] at hx
    refine ⟨a,b,ah,ea,eb,⟨?_,?_,?_,?_⟩⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact endNonempty ea
      · exact endNonempty eb
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact h.1
      · exact h.2.1
    · exact .cons (by simpa using h.2.2) (by simp)
    · intro v
      simpa using (show v ∈ a++b ↔ _ from eq.symm ▸ hs v)
  cases p with
  | nil => contradiction
  | cons u us =>
    have ur : u = root := Option.some.inj pr
    cases us with
    | cons v vs =>
      apply mkTwo [u] ((v::vs)++cl++q) (by simp)
      · simpa using pr
      · exact ⟨⟨u,px (by simp),rfl⟩,⟨u,px (by simp),rfl⟩⟩
      · exact ⟨⟨v,px (by simp),by simp⟩,⟨_,lastIn,by simp only [List.getLast?_append,lastQ,Option.some_or]⟩⟩
    | nil =>
      cases q with
      | nil => contradiction
      | cons v vs =>
        cases vs with
        | nil => simp at len
        | cons w ws =>
          apply mkTwo (([u]++cl)++[v]) (w::ws) (by simp [List.append_assoc])
          · simp [ur]
          · exact ⟨⟨u,px (by simp),by simp⟩,⟨v,qx (by simp),by rw [List.getLast?_append]; rfl⟩⟩
          · refine ⟨⟨w,qx (by simp),rfl⟩,⟨(w::ws).getLast (by simp),?_,List.getLast?_eq_some_getLast _⟩⟩
            apply qx
            exact List.mem_cons_of_mem _ (List.getLast_mem _)

#print axioms gateway_ended_covers
end Wow199.Splice

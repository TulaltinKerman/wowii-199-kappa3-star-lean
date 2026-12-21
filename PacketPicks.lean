import PacketOrder
namespace Wow199.Packets
open Wow199.Splice Wow199.Zero Wow199.OneRemote Wow199.ZeroMask Wow199.K14 Wow199.LocalBits
variable {V : Type} {B : V → V → Bool} {d : V} {A : List V}

def labels (B : V → V → Bool) (d : V) (A p : List V) : Nat × Nat :=
  (hostRow B A (p.headD d),hostRow B A (p.getLast?.getD d))

def Picks (l : List (Nat × Nat)) (xs : List Nat) : Prop :=
  List.Forall₂ (fun u w => w = u.1 ∨ w = u.2) l xs

def Legal (rows : List Nat) : Prop :=
  ∀ w : List Nat, w.length = 6 → w.Nodup → (∀ i ∈ w, i < (roll rows).length) →
    Wow199.Zero.treeOn (roll rows) w = false

theorem legal_of_realizes {f : Nat → V} {rows : List Nat}
    (free : SixTreeFree B) (real : Realizes (EdgeOf B) (roll rows) f) : Legal rows := by
  intro w n nd sub
  apply Bool.eq_false_iff.mpr
  intro tree
  exact no_realization_of_certificate free ⟨n,nd,sub,tree⟩ real

private theorem reorient (sym : ∀ x y, B x y = B y x)
    {ps : List (List V)} {X : V → Prop} {ss : List Nat}
    (co : Cover (EdgeOf B) X ps) (pick : Picks (ps.map (labels B d A)) ss) :
    ∃ qs, Cover (EdgeOf B) X qs ∧ qs.length = ps.length ∧
      (qs.map (fun p => p.headD d)).map (hostRow B A) = ss := by
  unfold Picks at pick
  induction ps generalizing ss X with
  | nil =>
    cases pick
    exact ⟨_,co,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,as,hp,ht,rfl⟩ := List.forall₂_cons_left_iff.mp pick
    have sub : Cover (EdgeOf B) (fun x => x ∈ ps.flatten) ps := by
      exact ⟨fun q hq => co.nonempty _ (List.mem_cons_of_mem p hq),
        fun q hq => co.paths _ (List.mem_cons_of_mem p hq),(List.pairwise_cons.mp co.disj).2,
        fun _ => Iff.rfl⟩
    obtain ⟨qs,cq,len,hq⟩ := ih sub ht
    have re : Cover (EdgeOf B) X (p::qs) := by
      have dis (x : V) (hx : x ∈ p) (hy : x ∈ ps.flatten) : False := by
        obtain ⟨w,hw,m⟩ := List.mem_flatten.mp hy
        exact (List.pairwise_cons.mp co.disj).1 _ hw _ hx _ m rfl
      have g := cover_union (only_path (co.nonempty p (by simp)) (co.paths p (by simp))) cq dis
      refine ⟨g.nonempty,g.paths,g.disj,?_⟩
      intro x
      exact (g.spans x).trans (by simpa only [List.flatten_cons,List.mem_append] using co.spans x)
    rcases hp with rfl|rfl
    · exact ⟨_,re,by simp [len],by simp only [List.map_cons,hq]; rfl⟩
    · refine ⟨_,reverse_front_piece (fun {x y} e => (sym y x).trans e) re,by simp [len],?_⟩
      have e : p.reverse.headD d = p.getLast?.getD d := by
        rw [←List.head?_reverse]
        cases p.reverse <;> rfl
      simp only [List.map_cons,hq,e]; rfl

/-- The eight-slot analogue of append_codes_realized. -/
private theorem roll_more (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {g : List Nat} {xs : List V} (hl : A.length = 8) (hg : A.length = g.length)
    (base : Realizes (EdgeOf B) g (lab d A)) (bd : RowBounded g)
    (nd : (A++xs).Nodup) (indep : ∀ x ∈ xs, ∀ y ∈ xs, B x y = false) :
    Realizes (EdgeOf B) ((xs.map (hostRow B A)).foldl add g) (lab d (A++xs)) := by
  let m := hostRow B A
  have aux : ∀ ys : List V, ∀ T : List V, ∀ g : List Nat,
      8 ≤ T.length → T.length = g.length → RowBounded g →
      Realizes (fun u v => B u v = true) g (lab d T) →
      (T++ys).Nodup →
      (∀ x ∈ ys, ∀ y ∈ ys, B x y = false) →
      (∀ x ∈ ys, m x < 256) →
      (∀ x ∈ ys, ∀ i, i < T.length → B x (lab d T i) = (m x).testBit i) →
      Realizes (fun u v => B u v = true) ((ys.map m).foldl add g) (lab d (T++ys)) := by
    intro ys
    induction ys with
    | nil =>
      intro T g h8 hg hb real nd i b co
      simpa using real
    | cons x ys ih =>
      intro T g h8 hg hb real nd i b co
      have big (j : Nat) (hj : T.length ≤ j) : (m x).testBit j = false := by
        have h256 : 256 ≤ 2^j := Nat.pow_le_pow_right (show 0<2 by decide) (by omega : 8≤j)
        have hm := b x (by simp)
        exact Nat.testBit_lt_two_pow (by omega)
      have r' := realize_snoc sym loop hg hb real
        (fun h => ((List.nodup_append.mp nd).2.2 x h x (by simp)) rfl)
        (co x (by simp)) (big g.length (by omega))
      have hB := bounded_add g (m x) hb (fun j hj => big j (by omega))
      have hNd : ((T++[x])++ys).Nodup := by simpa [List.append_assoc] using nd
      have r := ih (T++[x]) (add g (m x)) (by simp; omega)
        (by simp [length_add,hg]) hB r' hNd (fun p hp q hq => i p (by simp [hp]) q (by simp [hq]))
        (fun q hq => b q (by simp [hq])) (by
          intro y hy j hj
          by_cases small : j < T.length
          · rw [lab_append_left small]
            exact co y (by simp [hy]) j small
          · have eq : j = T.length := by simp at hj; omega
            rw [eq,lab_last]
            have h1 := i y (by simp [hy]) x (by simp)
            have h256 : 256 ≤ 2^T.length := Nat.pow_le_pow_right (show 0<2 by decide) h8
            have hm := b y (by simp [hy])
            rw [h1, Nat.testBit_lt_two_pow (by omega : m y < 2^T.length)])
      simpa [List.append_assoc] using r
  apply aux xs A g (by omega) hg bd base nd indep
  · intro x _
    have h := rowOf_bound (A.map (B x))
    rw [List.length_map,hl] at h
    exact h
  · exact fun x _ i hi => (hostRow_testBit B A x d hi).symm

theorem picks_legal [DecidableEq V] (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {X : V → Prop} {ps : List (List V)} {rows ss : List Nat}
    (hl : A.length = 8) (hg : A.length = (roll rows).length)
    (base : Realizes (EdgeOf B) (roll rows) (lab d A)) (bd : RowBounded (roll rows))
    (nda : A.Nodup) (out : ∀ x, X x → x ∉ A)
    (m : MinimumCover (EdgeOf B) X ps) (pick : Picks (ps.map (labels B d A)) ss) :
    Legal (rows++ss) := by
  obtain ⟨qs,cq,len,eq⟩ := reorient sym m.1 pick
  have minq : MinimumCover (EdgeOf B) X qs := ⟨cq,fun as h => len ▸ m.2 as h⟩
  have es : ∀ {x y : V}, EdgeOf B x y → EdgeOf B y x := fun {x y} e => (sym y x).trans e
  obtain ⟨nd,ind⟩ := minimum_cover_heads_independent es minq d
  have indep := independent_of_pairwise sym loop ind
  have dis : PieceDisjoint A (qs.map fun p => p.headD d) := by
    intro x hx y hy eq'
    subst x
    refine out _ ?_ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    refine (cq.spans _).mp (List.mem_flatten.mpr ⟨p,hp,?_⟩)
    cases p with
    | nil => exact False.elim (cq.nonempty [] hp rfl)
    | cons v vs => simp [List.headD]
  have em := roll_more sym loop hl hg base bd (List.nodup_append.mpr ⟨nda,nd,dis⟩)
    (fun x hx y hy => Bool.eq_false_iff.mpr (indep x hx y hy))
  apply legal_of_realizes (f := lab d (A++qs.map fun p => p.headD d)) free
  rw [←eq,roll,List.foldl_append]
  exact em

#print axioms picks_legal
end Wow199.Packets

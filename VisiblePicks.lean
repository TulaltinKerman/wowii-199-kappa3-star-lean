import VisibleCover
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000
private theorem few [DecidableEq V] {L : List V} {a x : V} (perm : L.Perm (x :: L.erase x))
    (miss : ∀ w ∈ L.erase x, ¬ B w a = true) :
    (L.filter fun w => B w a).length ≤ 1 := by
  rw [(perm.filter _).length_eq]
  have no : ((L.erase x).filter (fun w => B w a)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    exact miss w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2
  rw [List.filter_cons,no]
  split <;> simp

private theorem ends_or_miss [DecidableEq V] {L D : List V} {a b : V}
    (nd : L.Nodup) (ha : D.head? = some a) (hb : D.getLast? = some b)
    (ela : 1 ≤ (L.filter fun w => B w a).length)
    (elb : 1 ≤ (L.filter fun w => B w b).length)
    (no : ¬ TwoLeaves B L D) :
    ∃ x ∈ L, (∀ w ∈ L.erase x, ¬ B w a = true) ∧ (∀ w ∈ L.erase x, ¬ B w b = true) := by
  obtain ⟨x,hx,xa⟩ := get_contact ela
  obtain ⟨y,hy,yb⟩ := get_contact elb
  have same (i j : V) (hi : i ∈ L) (hj : j ∈ L) (ia : B i a = true) (jb : B j b = true) :
      i = j := by
    apply Classical.byContradiction
    intro ne
    refine no ⟨i,hi,j,hj,ne,?_,?_⟩
    · intro v hv
      have e := Option.some.inj (hv.symm.trans ha)
      exact e.symm ▸ ia
    · intro v hv
      have e := Option.some.inj (hv.symm.trans hb)
      exact e.symm ▸ jb
  have xy := same x y hx hy xa yb
  subst y
  have other (w : V) (hw : w ∈ L.erase x) : w ≠ x := by
    intro e
    subst w
    exact nd.not_mem_erase hw
  exact ⟨x,hx,fun w hw e => other w hw (same w x (List.mem_of_mem_erase hw) hx e yb),
    fun w hw e => other w hw (same x w hx (List.mem_of_mem_erase hw) xa e).symm⟩

theorem selectedFirst [DecidableEq V] (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (free : SixTreeFree B) {c i j s t p r g : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hg : StarGateway B [i,j,s,t,c] g)
    (xg : X g) (back : ∀ v, X v → EdgeOf B v g → Residue B [i,j,s,t,c] p r v)
    (rg : Residue B [i,j,s,t,c] p r g) {ps : List (List V)}
    (mini : Best (EdgeOf B) X (Residue B [i,j,s,t,c] p r) ps) :
    ∃ D ds, Best (EdgeOf B) X (Residue B [i,j,s,t,c] p r) (D::ds) ∧
      TwoLeaves B [i,j,s,t] D ∧ (D::ds).length = ps.length := by
  let L := [i,j,s,t]
  have es : ∀ {u v : V}, EdgeOf B u v → EdgeOf B v u := fun {u v} h => (sym v u).trans h
  have rc {x : V} := residue_contacts (p := p) (r := r) (x := x) sym loop free star
  have gr := gate_many sym loop free star hg
  obtain ⟨D,hd,hgD⟩ := List.mem_flatten.mp ((mini.1.spans g).mpr xg)
  have dn := mini.1.nonempty D hd
  have perm := List.perm_cons_erase hd
  by_cases ok : TwoLeaves B L D
  · exact ⟨D,ps.erase D,⟨cover_perm mini.1 perm,
      fun v hv => mini.2.1 v (perm.mem_iff.mpr hv),fun qs hq he => perm.length_eq ▸ mini.2.2 qs hq he⟩,ok,perm.length_eq.symm⟩
  let a := D.head dn
  let b := D.getLast dn
  have ha : D.head? = some a := List.head?_eq_some_head dn
  have hb : D.getLast? = some b := List.getLast?_eq_some_getLast dn
  have ra := mini.2.1 _ hd a (.inl ha)
  have rb := mini.2.1 _ hd b (.inr hb)
  obtain ⟨x,hx,ma,mb⟩ := ends_or_miss star.2.1 ha hb (rc ra).1 (rc rb).1 ok
  have px := List.perm_cons_erase hx
  have fa := few px ma
  have fb := few px mb
  have ca : B c a = true := by
    cases h : B c a
    · exact False.elim (Nat.not_le_of_lt (show 1 < 2 by decide) (Nat.le_trans ((rc ra).2 h) fa))
    · rfl
  have cb : B c b = true := by
    cases h : B c b
    · exact False.elim (Nat.not_le_of_lt (show 1 < 2 by decide) (Nat.le_trans ((rc rb).2 h) fb))
    · rfl
  have ag : a ≠ g := by
    intro e
    rw [e] at fa
    omega
  have sub (w : V) (h : w ∈ L.erase x) : w ∈ L := List.mem_of_mem_erase h
  have n : (L.erase x).length = 3 := by
    have h := px.length_eq
    change 4 = (L.erase x).length + 1 at h
    omega
  obtain ⟨D',hd',_,mn⟩ := bestRotate es mini hd hgD ag ha hb
    (neighborhood_of_no_six free sym loop c) n (star.2.1.erase x)
    ((star.2.1.erase x).imp_of_mem (fun hu hv _ => star.2.2.1 _ (sub _ hu) _ (sub _ hv)))
    (fun h => ra.1 (List.mem_append_left [c] (sub _ h)))
    (fun h => rb.1 (List.mem_append_left [c] (sub _ h)))
    ca cb (fun w hw => star.2.2.2 w (sub _ hw))
    (fun w hw e => ma w hw (es e)) (fun w hw e => mb w hw (es e)) rg back
  refine ⟨D',ps.erase D,mn,?_,perm.length_eq.symm⟩
  have he := List.getLast?_eq_some_getLast (mn.1.nonempty D' (by simp))
  have rv := mn.2.1 D' (by simp) _ (.inr he)
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,hy,m,_⟩ := ends_or_miss star.2.1 hd' he (rc rg).1 (rc rv).1 fail
  have fg := few (List.perm_cons_erase hy) m
  omega


open Wow199.Packets Wow199.Zero Wow199.OneRemote Wow199.LocalBits
variable {d : V} {A : List V}
private theorem reorient (sym : ∀ x y, B x y = B y x)
    {ps : List (List V)} {X : V → Prop} {ss : List Nat}
    (co : Cover (EdgeOf B) X ps) (shown : Shown D ps) (pick : Picks (ps.map (labels B d A)) ss) :
    ∃ qs, Cover (EdgeOf B) X qs ∧ qs.length = ps.length ∧ Shown D qs ∧
      (qs.map (fun p => p.headD d)).map (hostRow B A) = ss := by
  unfold Picks at pick
  induction ps generalizing ss X with
  | nil =>
    cases pick
    exact ⟨_,co,rfl,shown,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,as,hp,ht,rfl⟩ := List.forall₂_cons_left_iff.mp pick
    have sub : Cover (EdgeOf B) (fun x => x ∈ ps.flatten) ps := by
      exact ⟨fun q hq => co.nonempty _ (List.mem_cons_of_mem p hq),
        fun q hq => co.paths _ (List.mem_cons_of_mem p hq),(List.pairwise_cons.mp co.disj).2,
        fun _ => Iff.rfl⟩
    have tp := shown p (by simp)
    obtain ⟨qs,cq,len,tq,hq⟩ := ih sub (fun v hv => shown v (by simp [hv])) ht
    have push {v : List V} (tv : Tips D v) : Shown D (v::qs) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact tv
      · exact tq _ hx
    have re : Cover (EdgeOf B) X (p::qs) := by
      have dis (x : V) (hx : x ∈ p) (hy : x ∈ ps.flatten) : False := by
        obtain ⟨w,hw,m⟩ := List.mem_flatten.mp hy
        exact (List.pairwise_cons.mp co.disj).1 _ hw _ hx _ m rfl
      have g := cover_union (only_path (co.nonempty p (by simp)) (co.paths p (by simp))) cq dis
      refine ⟨g.nonempty,g.paths,g.disj,?_⟩
      intro x
      exact (g.spans x).trans (by simpa only [List.flatten_cons,List.mem_append] using co.spans x)
    rcases hp with rfl|rfl
    · exact ⟨_,re,by simp [len],push tp,by simp only [List.map_cons,hq]; rfl⟩
    · refine ⟨_,reverse_front_piece (fun {x y} e => (sym y x).trans e) re,by simp [len],push (tipsRev tp),?_⟩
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

theorem bestLegal [DecidableEq V] (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {X : V → Prop} {ps : List (List V)} {rows ss : List Nat}
    (hl : A.length = 8) (hg : A.length = (roll rows).length)
    (base : Realizes (EdgeOf B) (roll rows) (lab d A)) (bd : RowBounded (roll rows))
    (nda : A.Nodup) (out : ∀ x, X x → x ∉ A)
    (m : Best (EdgeOf B) X D ps) (pick : Picks (ps.map (labels B d A)) ss) :
    Legal (rows++ss) := by
  obtain ⟨qs,cq,len,tq,eq⟩ := reorient sym m.1 m.2.1 pick
  have minq : Best (EdgeOf B) X D qs := ⟨cq,tq,fun as h g => len ▸ m.2.2 as h g⟩
  have es : ∀ {x y : V}, EdgeOf B x y → EdgeOf B y x := fun {x y} e => (sym y x).trans e
  obtain ⟨nd,ind⟩ := bestHeads es minq d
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


#print axioms selectedFirst
#print axioms bestLegal
end Wow199.Multi

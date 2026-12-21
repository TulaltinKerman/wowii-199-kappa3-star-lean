import PacketReduction
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

def Tips (D : V → Prop) (p : List V) : Prop :=
  ∀ x, p.head? = some x ∨ p.getLast? = some x → D x
def Shown (D : V → Prop) (ps : List (List V)) : Prop := ∀ p ∈ ps, Tips D p
def Best (E : V → V → Prop) (X D : V → Prop) (ps : List (List V)) : Prop :=
  Cover E X ps ∧ Shown D ps ∧ ∀ qs, Cover E X qs → Shown D qs → ps.length ≤ qs.length

theorem getBest {ps : List (List V)} (co : Cover E X ps) (tips : Shown D ps) :
    ∃ qs, Best E X D qs := by
  let P := fun n => ∃ qs, Cover E X qs ∧ Shown D qs ∧ qs.length = n
  obtain ⟨k,⟨qs,hq,tq,hk⟩,least⟩ :=
    min_predicate P ps.length ⟨_,Nat.le_refl _,_,co,tips,rfl⟩
  exact ⟨qs,hq,tq,fun rs hr tr => hk.symm ▸ least rs.length ⟨rs,hr,tr,rfl⟩⟩

theorem tipsRev {p : List V} (t : Tips D p) : Tips D p.reverse := by
  intro x hx
  apply t
  simpa [or_comm] using hx

theorem tipsOr {p : List V} (t : Tips D p) (b : Bool) : Tips D (orient b p) := by
  cases b
  · exact t
  · exact tipsRev t

theorem tipsAppend {p q : List V} (a : Tips D p) (b : Tips D q) : Tips D (p++q) := by
  intro x hx
  rw [List.head?_append,List.getLast?_append] at hx
  rcases hx with h|h
  · cases hp : p.head? with
    | none => exact b _ (.inl (by simpa [hp] using h))
    | some y => exact a _ (.inl (by simpa [hp] using h))
  · cases hq : q.getLast? with
    | none => exact a _ (.inr (by simpa [hq] using h))
    | some y => exact b _ (.inr (by simpa [hq] using h))

theorem bestNoJoin [DecidableEq V] (sym : ∀ {x y : V}, E x y → E y x)
    {X : V → Prop} {ps : List (List V)} (mini : Best E X D ps)
    {p q : List V} (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q)
    (a b : Bool) : ¬ Wow199.Splice.Boundary E (orient a p) (orient b q) := by
  intro link
  have qmem := (List.mem_erase_of_ne hne.symm).mpr hq
  let rest := (ps.erase p).erase q
  have perm : ps.Perm (p::q::rest) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase qmem).cons p)
  have cov := cover_perm mini.1 perm
  let p' := orient a p
  let q' := orient b q
  have hpd := List.pairwise_cons.mp cov.disj
  have hqd := List.pairwise_cons.mp hpd.2
  have dis : PieceDisjoint p' q' := fun x hx y hy => hpd.1 q (by simp)
    x ((orient_mem a).mp hx) y ((orient_mem b).mp hy)
  have path := join (orient_path sym a (cov.paths p (by simp)))
    (orient_path sym b (cov.paths q (by simp))) dis link
  have joined : Cover E X ((p'++q')::rest) := by
    constructor
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ List.append_ne_nil_of_left_ne_nil
          (orient_ne_nil a (cov.nonempty p (by simp))) q'
      · exact cov.nonempty l (by simp [h])
    · intro l hl
      rcases List.mem_cons.mp hl with h|h
      · exact h.symm ▸ path
      · exact cov.paths l (by simp [h])
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hqd.2⟩
      intro r hr x hx y hy
      rcases List.mem_append.mp hx with hx|hx
      · exact hpd.1 r (by simp [hr]) x ((orient_mem a).mp hx) y hy
      · exact hqd.1 r hr x ((orient_mem b).mp hx) y hy
    · intro v
      have hh := cov.spans v
      simp only [List.flatten_cons,List.mem_append] at hh ⊢
      rw [←hh]
      simp only [p',q',orient_mem,or_assoc]
  have lb := mini.2.2 ((p'++q')::rest) joined (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact tipsAppend (tipsOr (mini.2.1 _ hp) _) (tipsOr (mini.2.1 _ hq) _)
    · exact mini.2.1 _ (perm.mem_iff.mpr (by simp [hv])))
  have lens := perm.length_eq
  simp at lb lens
  omega

theorem bestHeads [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    {X : V → Prop} {ps : List (List V)} (mini : Best E X D ps)
    (fallback : V) :
    (ps.map (fun p => p.headD fallback)).Nodup ∧
      (ps.map (fun p => p.headD fallback)).Pairwise (fun x y => ¬ E x y) := by
  have hp (p : List V) (hm : p ∈ ps) : p.headD fallback ∈ p := by
    cases p with
    | nil => exact False.elim (mini.1.nonempty [] hm rfl)
    | cons x xs => simp [List.headD]
  constructor
  · rw [List.Nodup, List.pairwise_map]
    exact mini.1.disj.imp_of_mem (fun h1 h2 hd => hd _ (hp _ h1) _ (hp _ h2))
  · rw [List.pairwise_map]
    apply mini.1.disj.imp_of_mem
    intro p q hm1 hm2 hd chord
    have ne : p ≠ q := by
      intro e; subst q
      exact hd _ (hp _ hm1) _ (hp _ hm1) rfl
    have h1 : (orient true p).getLast? = some (p.headD fallback) := by
      unfold orient
      simp only [ite_eq_left,List.getLast?_reverse]
      cases p with
      | nil => exact False.elim (mini.1.nonempty [] hm1 rfl)
      | cons x xs => rfl
    have h2 : (orient false q).head? = some (q.headD fallback) := by
      cases q with
      | nil => exact False.elim (mini.1.nonempty [] hm2 rfl)
      | cons x xs => rfl
    apply bestNoJoin sym mini hm1 hm2 ne true false
    intro x y hx hy
    rw [h1] at hx
    rw [h2] at hy
    have e1 := Option.some.inj hx
    have e2 := Option.some.inj hy
    subst x; subst y
    exact chord


theorem bestReplace [DecidableEq V] {X : V → Prop}
    {ps : List (List V)} (mini : Best E X D ps)
    {p q : List V} (hp : p ∈ ps) (hq : VertexPath E q) (order : q.Perm p) (tq : Tips D q) :
    Best E X D (q :: ps.erase p) := by
  let rest := ps.erase p
  have eq : ps.Perm (p :: rest) := List.perm_cons_erase hp
  have cov := cover_perm mini.1 eq
  have hd := List.pairwise_cons.mp cov.disj
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have np := cov.nonempty p (by simp)
      intro nq
      have lp := order.length_eq
      rw [nq] at lp
      exact np (List.length_eq_zero_iff.mp lp.symm)
    · exact cov.nonempty r (List.mem_cons_of_mem p hr)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hq
    · exact cov.paths r (List.mem_cons_of_mem p hr)
  · exact List.pairwise_cons.mpr
      ⟨fun r hr x hx y hy => hd.1 r hr x (order.mem_iff.mp hx) y hy, hd.2⟩
  · intro v
    have hv := cov.spans v
    simpa only [List.flatten_cons,List.mem_append, order.mem_iff] using hv
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact tq
    · exact mini.2.1 s (List.mem_of_mem_erase hs)
  · intro qs hc tc
    have hl := mini.2.2 qs hc tc
    rw [eq.length_eq] at hl
    exact hl


theorem bestExpose [DecidableEq V] {ps : List (List V)} (mini : Best E X D ps)
    {p : List V} (hp : p ∈ ps) (closing : Wow199.Splice.Boundary E p p)
    {t : V} (ht : t ∈ p) (dt : D t) (back : ∀ v, X v → E v t → D v) :
    ∃ q, q.head? = some t ∧ q.Perm p ∧ Best E X D (q :: ps.erase p) := by
  obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp ht
  let q := p.drop i ++ p.take i
  obtain ⟨path,perm,h⟩ := vertexPath_rotate_to (mini.1.paths _ hp) closing hi
  have hd : q.head? = some t := h.trans (congrArg some hit)
  refine ⟨q,hd,perm,bestReplace mini hp path perm ?_⟩
  intro x hx
  rcases hx with hx|hx
  · rwa [← Option.some.inj (hd.symm.trans hx)]
  apply back x ((mini.1.spans _).mp (List.mem_flatten.mpr ⟨p,hp,perm.mem_iff.mp (List.mem_of_getLast? hx)⟩))
  by_cases hz : i=0
  · subst i
    simp [q] at hx hd
    exact closing x t hx hd
  have htake : (p.take i).getLast? = some x := by
    have ne : p.take i ≠ [] := by intro e; have h := congrArg List.length e; simp only [List.length_take,List.length_nil,Nat.min_eq_left (Nat.le_of_lt hi)] at h; exact hz h
    unfold q at hx
    rw [List.getLast?_append,List.getLast?_eq_some_getLast ne] at hx
    rw [List.getLast?_eq_some_getLast ne]
    exact hx
  have hdrop : (p.drop i).head? = some t := by simpa [List.head?_drop,List.getElem?_eq_getElem hi,hit]
  have chain : Chain E (p.take i ++ p.drop i) := by rw [List.take_append_drop]; exact (mini.1.paths p hp).2
  have link : ∀ a b : List V, Chain E (a++b) → a.getLast? = some x → b.head? = some t → E x t := by
    intro a
    induction a with
    | nil => simp
    | cons u us ih =>
      intro b ch last first
      cases us with
      | nil =>
        have eq : u=x := Option.some.inj last
        subst u
        cases b with
        | nil => contradiction
        | cons v vs =>
          have eq' : v=t := Option.some.inj first
          subst v
          exact chain_head ch
      | cons v vs => exact ih b (chain_tail ch) last first
  exact link _ _ chain htake hdrop

theorem bestRotate [DecidableEq V]
    (sym : ∀ {x y : V}, E x y → E y x)
    {P : V → Prop} {ps : List (List V)} (min : Best E P D ps)
    {p : List V} (hp : p ∈ ps) {t a b c : V} (ht : t ∈ p) (at' : a ≠ t)
    (ha : p.head? = some a) (hb : p.getLast? = some b)
    {leaves : List V} (bd : NeighborhoodBound E c) (n : leaves.length = 3)
    (nd : leaves.Nodup) (ind : leaves.Pairwise fun x y => ¬ E x y)
    (an : a ∉ leaves) (bn : b ∉ leaves)
    (ca : E c a) (cb : E c b) (cl : ∀ x ∈ leaves, E c x)
    (ma : ∀ x ∈ leaves, ¬ E a x) (mb : ∀ x ∈ leaves, ¬ E b x)
    (dt : D t) (back : ∀ v, P v → E v t → D v) :
    ∃ q, q.head? = some t ∧ q.Perm p ∧ Best E P D (q :: ps.erase p) := by
  have ab : a ≠ b := by
    intro eq
    subst b
    cases p with
    | nil => contradiction
    | cons x xs =>
      have xa : x = a := Option.some.inj ha
      subst x
      cases xs with
      | nil => exact at' ((List.mem_singleton.mp ht).symm)
      | cons y ys =>
        have nd' := (List.nodup_cons.mp (min.1.paths _ hp).1).1
        change a ∉ y::ys at nd'
        have h : (y::ys).getLast? = some a := hb
        exact nd' (List.mem_of_getLast? h)
  have edge := common_three_misses_force_edge bd n nd ind ab an bn ca cb cl ma mb
  apply bestExpose min hp _ ht dt back
  intro x y hx hy
  have ex := Option.some.inj (hx.symm.trans hb)
  have ey := Option.some.inj (hy.symm.trans ha)
  subst x; subst y
  exact sym edge


#print axioms bestHeads
#print axioms bestRotate
end Wow199.Multi

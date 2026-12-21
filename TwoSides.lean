import OppositePairs
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000

def Split (E : V → V → Prop) (X D : V → Prop) : Prop :=
  (∃ a, Cover E X [a] ∧ Tips D a) ∧
  (∃ a b, Cover E X [a,b] ∧ Tips D a ∧ Tips D b)

def Alpha (E : V → V → Prop) (D : V → Prop) (n : Nat) : Prop :=
  ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ E x y) → (∀ x ∈ w, D x) → w.length ≤ n

theorem toBound [DecidableEq V] {n : Nat} {ps : List (List V)} (a : Alpha E D n)
    (sym : ∀ {x y}, E x y → E y x) (d : V) (m : Best E X D ps) : ps.length ≤ n := by
  obtain ⟨nd,ind⟩ := bestHeads sym m d
  have bound := a _ nd ind (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    apply m.2.1 p hp
    cases p with
    | nil => exact False.elim (m.1.nonempty [] hp rfl)
    | cons x t => exact .inl rfl)
  simpa using bound

theorem allSingles (E : V → V → Prop) (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U)
    (X : V → Prop) : ∃ ps, Cover E X ps ∧ Shown X ps := by
  classical
  let L := U.filter fun x => decide (X x)
  have mem : (fun x => x ∈ L) = X := funext fun x => propext (by simp [L,all])
  have c := a_cover_exists E L (nd.filter _)
  rw [mem] at c
  refine ⟨_,c,?_⟩
  intro p hp x hx
  apply (c.spans x).mp
  exact List.mem_flatten.mpr ⟨p,hp,hx.elim List.mem_of_head? List.mem_of_getLast?⟩

theorem outerBest (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U)
    (hi : D i) (hj : D j) (ne : i ≠ j)
    (dis : ∀ x, D x → ¬ F x) (cl : ∀ x, F x → ∀ y, F y → x ≠ y → E x y)
    (a : ∀ v, F v → E i v) (b : ∀ v, F v → E v j) :
    ∃ ps, Best E (fun x => D x ∨ F x) D ps := by
  classical
  by_cases ex : ∃ x, F x
  case neg =>
    have eq : (fun x => D x ∨ F x) = D :=
      funext fun x => propext (or_iff_left (fun h => ex ⟨x,h⟩))
    rw [eq]
    obtain ⟨_,co,sh⟩ := allSingles E U nd all D
    exact getBest co sh
  let L := U.filter fun x => decide (F x)
  have mem (x : V) : x ∈ L ↔ F x := by simp [L,all]
  have dn : L ≠ [] := by
    obtain ⟨u,hu⟩ := ex
    have h := (mem u).mpr hu
    intro e; simp [e] at h
  have nl : L.Nodup := nd.filter _
  let p := i::L++[j]
  have path : VertexPath E p := through_clique i j dn nl
    (nl.imp_of_mem (fun x y => cl _ ((mem _).mp x) _ ((mem _).mp y)))
    (fun h => dis _ hi ((mem _).mp h)) (fun h => dis _ hj ((mem _).mp h)) ne
    (fun v h => a v ((mem _).mp h)) (fun v h => b v ((mem _).mp h))
  let T := fun x => D x ∧ x ∉ p
  obtain ⟨qs,co,sh⟩ := allSingles E U nd all T
  have comb := cover_union (only_path (show p ≠ [] by simp [p]) path) co (fun _ h z => z.2 h)
  refine getBest (ps:=p::qs) ⟨comb.nonempty,comb.paths,comb.disj,?_⟩ ?_
  · intro x
    refine (comb.spans x).trans ?_
    have m : x ∈ p ↔ x = i ∨ F x ∨ x = j := by simp [p,mem]
    unfold T; rw [m]
    grind
  intro u hu
  rcases List.mem_cons.mp hu with rfl|h
  · intro x hx
    have h1 : p.head? = some i := rfl
    have h2 : p.getLast? = some j := by unfold p; rw [List.getLast?_append]; rfl
    rw [h1,h2] at hx
    rcases hx with h|h
    · exact Option.some.inj h ▸ hi
    · exact Option.some.inj h ▸ hj
  exact fun x hx => (sh _ h _ hx).1

theorem meets {a b : List V} (ta : Tips D a) (tb : Tips F b)
    (e : ∀ x, D x → ∀ y, F y → E x y) : Wow199.Splice.Boundary E a b :=
  fun x y hx hy => e x (ta x (.inr hx)) y (tb y (.inl hy))

theorem splitSide [DecidableEq V] (sym : ∀ {x y}, E x y → E y x)
    (i : V) (hi : X i) (bound : Alpha E D 2) {ps : List (List V)} (m : Best E X D ps)
    {g : List V} (cv : Cover E Y [g]) (tg : Tips F g) (dis : ∀ x, X x → ¬Y x)
    (cross : ∀ x, D x → ∀ y, F y → E x y) :
    Split E (fun x => X x ∨ Y x) (fun x => D x ∨ F x) := by
  have sz := toBound bound sym i m
  have a (p : List V) (h : p ∈ ps) : Tips (fun x => D x ∨ F x) p :=
    fun x hx => Or.inl (m.2.1 _ h _ hx)
  have b : Tips (fun x => D x ∨ F x) g := fun x hx => Or.inr (tg _ hx)
  have co := cover_union m.1 cv dis
  have sub := (m.1.spans i).mpr hi
  have tips := m.2.1
  match ps with
  | [] => simp at sub
  | [p] =>
    have u := a p (by simp)
    exact ⟨⟨p++g,cover_join_first co (meets (tips _ (by simp)) tg cross),tipsAppend u b⟩,p,g,co,u,b⟩
  | [p,q] =>
    have u := a p (by simp)
    have v := a q (by simp)
    have co' := cover_perm co ((List.Perm.swap g q []).cons p)
    have co'' := cover_join_first co' (meets (tips _ (by simp)) tg cross)
    have link : Wow199.Splice.Boundary E (p++g) q := by
      intro x y hx hy
      have ne := cv.nonempty g (by simp)
      rw [List.getLast?_append,List.getLast?_eq_some_getLast ne] at hx
      exact sym (cross y (tips q (by simp) y (.inl hy)) x
        (tg x (.inr (by rw [List.getLast?_eq_some_getLast ne]; exact hx))))
    exact ⟨⟨_,cover_join_first co'' link,tipsAppend (tipsAppend u b) v⟩,_,_,co'',tipsAppend u b,v⟩
  | _::_::_::_ => simp at sz

theorem doneOrder {ps : List (List V)} (co : Cover E (fun x => X x ∨ Y x ∨ Z x) ps)
    (chain : Chain (Wow199.Splice.Boundary E) ps) (all : ∀ x, X x ∨ Y x ∨ Z x) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l :=
  ⟨_,verified_order_flattens _ co.nonempty co.paths co.disj chain,fun x => (co.spans _).mpr (all x)⟩

theorem spliceSides [DecidableEq V] (U : List V) (nd : U.Nodup) (all : ∀ x, x ∈ U)
    (sym : ∀ {x y}, E x y → E y x)
    (left : Split E X D) (right : Split E Y F)
    (a : ∀ x, X x → ¬ Y x ∧ ¬ Z x) (b : ∀ y, Y y → ¬ Z y)
    (full : ∀ x, X x ∨ Y x ∨ Z x) (c : V) (hc : Z c) (alpha : Alpha E Z 3)
    (dz : ∀ x, D x → ∀ y, Z y → E x y) (fz : ∀ x, F x → ∀ y, Z y → E x y) :
    ∃ l, VertexPath E l ∧ ∀ x, x ∈ l := by
  obtain ⟨_,co,sh⟩ := allSingles E U nd all Z
  obtain ⟨ps,m⟩ := getBest co sh
  have sz := toBound alpha sym c m
  have combine {xs ys : List (List V)} (u : Cover E X xs) (v : Cover E Y ys) :=
    cover_union u (cover_union v m.1 b) (fun x hx => not_or.mpr (a x hx))
  have zd := fun (y : V) (hy : Z y) (x : V) (hx : D x) => sym (dz x hx y hy)
  have zf := fun (y : V) (hy : Z y) (x : V) (hx : F x) => sym (fz x hx y hy)
  obtain ⟨⟨u,cu,tu⟩,u₁,u₂,cl,t₁,t₂⟩ := left
  obtain ⟨⟨v,cv,tv⟩,v₁,v₂,cr,r₁,r₂⟩ := right
  have h := (m.1.spans _).mpr hc
  have z := m.2.1
  match ps with
  | [] => simp at h
  | [p] =>
    have cp := cover_perm (combine cu cv) ((List.Perm.swap p v []).cons u)
    have t := z p (by simp)
    exact doneOrder cp (.cons (meets tu t dz) (.cons (meets t tv zf) (.one _))) full
  | [p,q] =>
    have cp : Cover E (fun x => X x ∨ Y x ∨ Z x) [u₁,p,v,q,u₂] := by
      apply cover_perm (combine cl cv)
      exact (((List.perm_middle (a:=u₂) (l₁:=[v,p,q]) (l₂:=[])).symm.trans
        ((List.Perm.swap p v [q,u₂]))).cons u₁)
    have t := z p (by simp)
    have k := z q (by simp)
    exact doneOrder cp (.cons (meets t₁ t dz) (.cons (meets t tv zf)
      (.cons (meets tv k fz) (.cons (meets k t₂ zd) (.one _))))) full
  | [p,q,r] =>
    have cp : Cover E (fun x => X x ∨ Y x ∨ Z x) [u₁,p,v₁,q,u₂,r,v₂] := by
      apply cover_perm (combine cl cr)
      have step1 := (List.perm_middle (a:=p) (l₁:=[u₂,v₁,v₂]) (l₂:=[q,r]))
      have step2 := List.Perm.swap v₁ u₂ [v₂,q,r]
      have step3 := List.perm_middle (a:=q) (l₁:=[u₂,v₂]) (l₂:=[r])
      have step4 := (List.Perm.swap r v₂ []).cons u₂
      exact (step1.trans ((step2.trans ((step3.trans (step4.cons q)).cons v₁)).cons p)).cons u₁
    have t := z p (by simp)
    have k := z q (by simp)
    have j := z r (by simp)
    exact doneOrder cp (.cons (meets t₁ t dz) (.cons (meets t r₁ zf)
      (.cons (meets r₁ k fz) (.cons (meets k t₂ zd) (.cons (meets t₂ j dz)
      (.cons (meets j r₂ zf) (.one _))))))) full
  | _::_::_::_::_ => simp at sz; omega

#print axioms splitSide
#print axioms spliceSides
end Wow199.Multi

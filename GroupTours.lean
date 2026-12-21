import GatewayGapAssembly
import LongestDetour

namespace Wow199.Splice
open Wow199.K14
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {L R : List V}
set_option maxHeartbeats 1500000

def Tours (E : V → V → Prop) (L : List V) (X : V → Prop) (v : V) : Prop :=
  (∃ p, p.head? = some v ∧ EndsIn L p ∧ Cover E X [p]) ∧
  (∃ a b, a.head? = some v ∧ EndsIn L a ∧ EndsIn L b ∧ Cover E X [a,b])

theorem toursCast {X Y : V → Prop} {L M : List V} {v : V} (t : Tours E L X v)
    (sub : L ⊆ M) (eq : ∀ x, X x ↔ Y x) : Tours E M Y v := by
  have e : X=Y := funext fun x => propext (eq x)
  subst Y
  have lift {p : List V} (a : EndsIn L p) : EndsIn M p := by
    obtain ⟨⟨u,hu,h⟩,⟨v,hv,k⟩⟩ := a
    exact ⟨⟨u,sub hu,h⟩,⟨v,sub hv,k⟩⟩
  obtain ⟨⟨p,a,b,c⟩,⟨q,r,d,f,g,h⟩⟩ := t
  exact ⟨⟨p,a,lift b,c⟩,⟨q,r,d,lift f,lift g,h⟩⟩

private theorem oneMember {E : V → V → Prop} {D : List V} (dn : D ≠ [])
    (path : VertexPath E D) : Cover E (fun w => w ∈ D) [D] := by
  constructor
  · simpa using dn
  · simpa using path
  · simp
  · simp

theorem toursJoin {X Y : V → Prop} {u v : V} (t : Tours E L X u)
    (s : Tours E L Y v) (dis : ∀ x, X x → ¬ Y x)
    (cross : ∀ a ∈ L, X a → E a v) :
    Tours E L (fun x => X x ∨ Y x) u := by
  obtain ⟨p,hp,ep,cp⟩ := t.1
  obtain ⟨q,hq,eq,cq⟩ := s.1
  have both := cover_union cp cq dis
  refine ⟨⟨p++q,?_,?_,?_⟩,p,q,hp,ep,eq,both⟩
  · rw [List.head?_append,hp]; rfl
  · obtain ⟨x,hx,px⟩ := ep.1
    obtain ⟨y,hy,qy⟩ := eq.2
    exact ⟨⟨x,hx,by rw [List.head?_append,px]; rfl⟩,⟨y,hy,by rw [List.getLast?_append,qy]; rfl⟩⟩
  · have path : VertexPath E (p++q) := by
      refine join (cp.paths p (by simp)) (cq.paths q (by simp)) ?_ ?_
      · exact (List.pairwise_cons.mp both.disj).1 q (by simp)
      · intro x y hx hy
        obtain ⟨z,hz,pz⟩ := ep.2
        have e1 := Option.some.inj (hx.symm.trans pz)
        have e2 := Option.some.inj (hy.symm.trans hq)
        subst x y
        exact cross z hz ((cp.spans _).mp (by simpa using List.mem_of_getLast? pz))
    have cv := oneMember (List.append_ne_nil_of_left_ne_nil (cp.nonempty p (by simp)) q) path
    exact ⟨cv.nonempty,cv.paths,cv.disj,fun x => (cv.spans x).trans (by simpa using both.spans x)⟩

structure GateSystem (B : V → V → Bool) (L R : List V) : Prop where
  sym : ∀ x y, B x y = B y x
  ln : L.Nodup
  rn : R.Nodup
  sep : PieceDisjoint L R
  enter : ∀ g ∈ L, ∃ v ∈ R, B g v = true
  ports : ∀ v ∈ R, 3 ≤ (L.filter fun g => B g v).length
  clique : ∀ g ∈ L, ∀ u ∈ R, ∀ v ∈ R, B g u = true → B g v = true → u ≠ v → B u v = true
  spread : ∀ g ∈ L, ∀ u ∈ R, ∀ v ∈ R, B g u = true → B u v = true → B g v = true
  cross : ∀ g ∈ L, ∀ u ∈ R, B g u = true → ∀ h ∈ L, B h u = false → B g h = true
  bound : ∀ w : List V, w.Nodup → w.Pairwise (fun x y => ¬ B x y = true) → w ⊆ L → w.length ≤ 2

theorem GateSystem.tours [DecidableEq V] (d : GateSystem B L R) (root : V) (hr : root ∈ L) :
    Tours (fun x y => B x y = true) L (fun z => z ∈ L ∨ z ∈ R) root := by
  classical
  let E := fun u v => B u v = true
  let size := fun X : V → Prop => (L.filter fun x => decide (X x)).length
  let A := fun v => v ∈ L ∨ v ∈ R
  have close (u : V) (hu : u ∈ L) (v : V) (hv : v ∈ R) (e : E u v)
      (g : V) (hg : g ∈ L) (x : V) (hx : x ∈ R) (gx : E g x) :
      E g v ↔ E u x := by
    by_cases same : v=x
    · subst x; exact iff_of_true gx e
    exact ⟨fun a => d.spread _ hu _ hv _ hx e (d.clique _ hg _ hv _ hx a gx same),
      fun b => d.spread _ hg _ hx _ hv gx (d.clique _ hu _ hx _ hv b e (Ne.symm same))⟩
  suffices ∀ n, ∀ X : V → Prop, size X ≤ n → (∀ x, X x → A x) →
      (∀ g ∈ L, ∀ x ∈ R, E g x → (X g ↔ X x)) →
      ∀ u ∈ L, X u → Tours E L X u from
    this (size A) A (Nat.le_refl _) (fun _ h => h)
      (fun _ hg _ hx _ => iff_of_true (.inl hg) (.inr hx)) root hr (.inl hr)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X le ax cl u hu xu
    obtain ⟨v,hv,uv⟩ := d.enter _ hu
    have xv := (cl _ hu _ hv uv).mp xu
    let G := L.filter fun g => B g v
    let Q := R.filter fun x => B u x
    let Y := fun z => z ∈ G ∨ z ∈ Q
    have gmem (g : V) : g ∈ G ↔ g ∈ L ∧ E g v := List.mem_filter
    have qmem (x : V) : x ∈ Q ↔ x ∈ R ∧ E u x := List.mem_filter
    have gl : G ⊆ L := List.filter_sublist.subset
    have qr : Q ⊆ R := List.filter_sublist.subset
    have ug := (gmem u).mpr ⟨hu,uv⟩
    have vq := (qmem v).mpr ⟨hv,uv⟩
    have gr (x : V) (hx : x ∈ L) (hy : x ∈ R) := d.sep x hx x hy rfl
    have sub (z : V) (h : Y z) : X z := by
      rcases h with a|a
      · exact (cl _ (gl a) _ hv ((gmem z).mp a).2).mpr xv
      · exact (cl _ hu _ (qr a) ((qmem z).mp a).2).mp xu
    have cy (g : V) (hg : g ∈ L) (x : V) (hx : x ∈ R) (gx : E g x) : Y g ↔ Y x := by
      have n1 : g ∉ Q := fun h => gr g hg (qr h)
      have n2 : x ∉ G := fun h => gr x (gl h) hx
      unfold Y
      rw [or_iff_left n1,or_iff_right n2,gmem,qmem,and_iff_right hg,and_iff_right hx]
      exact close u hu v hv uv g hg x hx gx
    have cq : Q.Pairwise E := (d.rn.filter _).imp_of_mem (by
      intro a b ha hb ne
      exact d.clique u hu a (qr ha) b (qr hb) ((qmem a).mp ha).2 ((qmem b).mp hb).2 ne)
    have across (g : V) (hg : g ∈ G) (x : V) (hx : x ∈ Q) : E g x := by
      have gv := ((gmem g).mp hg).2
      by_cases same : v=x
      · subst x; exact gv
      exact d.spread _ (gl hg) _ hv _ (qr hx) gv (d.clique _ hu _ hv _ (qr hx) uv
        ((qmem x).mp hx).2 same)
    have localTours : Tours E L Y u := by
      have base : Tours E G Y u :=
        gateway_ended_covers (fun {x y} h => (d.sym y x).trans h)
          (d.ln.filter _) (d.ports v hv) ug
          (fun w nw iw sw => d.bound w nw iw (fun {_} h => gl (sw _ h)))
          (d.rn.filter _) cq (fun e => by simp [e] at vq)
          (fun x h y k => d.sep x (gl h) y (qr k)) across
      exact toursCast base gl (fun x => Iff.rfl)
    by_cases done : ∀ z, X z → Y z
    · exact toursCast localTours (List.Subset.refl _) (fun x => ⟨sub x,done x⟩)
    let Z := fun z => X z ∧ ¬ Y z
    have cz (g : V) (hg : g ∈ L) (x : V) (hx : x ∈ R) (e : E g x) : Z g ↔ Z x := by
      unfold Z; rw [cl g hg x hx e,cy g hg x hx e]
    have ex : ∃ z, Z z := by
      apply Classical.byContradiction
      intro no
      exact done (fun x hx => Classical.byContradiction (fun ny => no ⟨x,hx,ny⟩))
    have nz : ∃ h ∈ L, Z h := by
      obtain ⟨z,zh⟩ := ex
      rcases ax z zh.1 with a|a
      · exact ⟨z,a,zh⟩
      · have pos := d.ports z a
        obtain ⟨h,hh⟩ := List.length_pos_iff_exists_mem.mp (Nat.lt_of_lt_of_le (by decide : 0<3) pos)
        obtain ⟨hL,he⟩ := List.mem_filter.mp hh
        exact ⟨h,hL,(cz h hL z a he).mpr zh⟩
    obtain ⟨h,hh,zh⟩ := nz
    have sz : size Z < n := by
      let filt := fun A : V → Prop => L.filter fun z => decide (A z)
      have mem (A : V → Prop) (z : V) : z ∈ filt A ↔ z ∈ L ∧ A z := by simp [filt]
      have nd : (u::filt Z).Nodup := List.nodup_cons.mpr
        ⟨fun h => ((mem Z _).mp h).2.2 (.inl ug),d.ln.filter _⟩
      have ss : u::filt Z ⊆ filt X := by
        intro a ha
        apply (mem X a).mpr
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨hu,xu⟩
        · exact ⟨((mem Z _).mp ha).1,((mem Z _).mp ha).2.1⟩
      exact Nat.lt_of_lt_of_le (show size Z < size X from nd.length_le_of_subset ss) le
    have rest := ih (size Z) sz Z (Nat.le_refl _) (fun z a => ax z a.1) cz h hh zh
    have no : B h v = false := Bool.eq_false_iff.mpr (fun e => zh.2 (.inl ((gmem h).mpr ⟨hh,e⟩)))
    have cross (a : V) (ha : a ∈ L) (ya : Y a) : E a h := by
      rcases ya with y|y
      · exact d.cross _ ha _ hv ((gmem a).mp y).2 _ hh no
      · exact (gr a ha (qr y)).elim
    refine toursCast (toursJoin localTours rest (fun _ y z => z.2 y) cross)
      (List.Subset.refl _) ?_
    intro x
    exact ⟨fun a => a.elim (sub x) And.left,fun a => (Classical.em (Y x)).imp_right (fun b => ⟨a,b⟩)⟩

#print axioms GateSystem.tours
end Wow199.Splice

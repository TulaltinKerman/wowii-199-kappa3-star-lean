import WideBound
import Mathlib.Data.List.Perm.Basic

namespace Wow199.Packets
open Wow199.Splice
variable {V : Type} {B : V → V → Bool} {proxy : Nat → V → Prop}

/-- Slot 8 means an unanchored path. Slots 0 through 7 designate the
four leaves, center, a representative of the clique, and both gateways. -/
structure Piece where
  slot : Nat
  front : Nat
  back : Nat
deriving DecidableEq, Repr

def flip (a : Piece) : Piece := ⟨a.slot,a.back,a.front⟩

def Joins (a b : Piece) : Prop :=
  (a.slot < 8 ∧ b.front.testBit a.slot = true) ∨
  (b.slot < 8 ∧ a.back.testBit b.slot = true)

/-- Finite certificate format. Reverse any selection of pieces, then
permute the resulting list. Multiplicity is preserved even on equal rows. -/
def HasOrder (ps : List Piece) : Prop :=
  ∃ os us : List Piece, List.Forall₂ (fun a b => b = a ∨ b = flip a) ps os ∧
    us.Perm os ∧ Chain Joins us

def EndOK (B : V → V → Bool) (proxy : Nat → V → Prop) (s m : Nat) (x : V) : Prop :=
  (s < 8 → proxy s x) ∧
  ∀ i, i < 8 → m.testBit i = true → ∀ y, proxy i y → B x y = true

def Models (B : V → V → Bool) (proxy : Nat → V → Prop) (a : Piece) (p : List V) : Prop :=
  (∀ x, p.head? = some x → EndOK B proxy a.slot a.front x) ∧
  (∀ x, p.getLast? = some x → EndOK B proxy a.slot a.back x)

private theorem model_flip {a : Piece} {p : List V} (h : Models B proxy a p) :
    Models B proxy (flip a) p.reverse := by
  exact ⟨fun x hx => h.2 x (by simpa using hx),fun x hx => h.1 x (by simpa using hx)⟩

private theorem models_link (sym : ∀ x y, B x y = B y x)
    {a b : Piece} {p q : List V} (ha : Models B proxy a p) (hb : Models B proxy b q)
    (h : Joins a b) : Boundary (EdgeOf B) p q := by
  intro x y hx hy
  obtain ⟨px,ex⟩ := ha.2 x hx
  obtain ⟨py,ey⟩ := hb.1 y hy
  rcases h with ⟨s,e⟩|⟨s,e⟩
  · exact (sym x y).trans (ey a.slot s e x (px s))
  · exact ex b.slot s e y (py s)

private theorem order_edges (sym : ∀ x y, B x y = B y x)
    {ps : List (List V)} {us : List Piece} (h : List.Forall₂ (Models B proxy) us ps)
    (ch : Chain Joins us) : Chain (Boundary (EdgeOf B)) ps := by
  induction ch generalizing ps with
  | nil => cases h; exact .nil
  | one a =>
    cases h with
    | cons _ h => cases h; exact .one _
  | @cons a b cs ab tail ih =>
    cases h with
    | cons ha ht =>
      have e := ih ht
      cases ht with
      | cons hb _ => exact .cons (models_link sym ha hb ab) e

private theorem orient_model (sym : ∀ x y, B x y = B y x)
    {as os : List Piece} {ps : List (List V)} {X : V → Prop}
    (co : Cover (EdgeOf B) X ps) (h : List.Forall₂ (Models B proxy) as ps)
    (opt : List.Forall₂ (fun a b => b = a ∨ b = flip a) as os) :
    ∃ qs, Cover (EdgeOf B) X qs ∧ List.Forall₂ (Models B proxy) os qs := by
  induction opt generalizing ps X with
  | nil => cases h; exact ⟨_,co,.nil⟩
  | @cons a as b bs ab args ih =>
    obtain ⟨p,ps,hp,ht,rfl⟩ := List.forall₂_cons_left_iff.mp h
    have sub : Cover (EdgeOf B) (fun x => x ∈ ps.flatten) ps := by
      exact ⟨fun q hq => co.nonempty _ (List.mem_cons_of_mem p hq),
        fun q hq => co.paths _ (List.mem_cons_of_mem p hq),(List.pairwise_cons.mp co.disj).2,
        fun _ => Iff.rfl⟩
    obtain ⟨qs,cq,hq⟩ := ih sub ht
    have re : Cover (EdgeOf B) X (p::qs) := by
      have dis (x : V) (hx : x ∈ p) (hy : x ∈ ps.flatten) : False := by
        obtain ⟨w,hw,m⟩ := List.mem_flatten.mp hy
        exact (List.pairwise_cons.mp co.disj).1 _ hw _ hx _ m rfl
      have g := cover_union (only_path (co.nonempty p (by simp)) (co.paths p (by simp))) cq dis
      refine ⟨g.nonempty,g.paths,g.disj,?_⟩
      intro x
      exact (g.spans x).trans (by simpa only [List.flatten_cons,List.mem_append] using co.spans x)
    rcases ab with rfl|rfl
    · exact ⟨_,re,.cons hp hq⟩
    · exact ⟨_,reverse_front_piece (fun {x y} e => (sym y x).trans e) re,.cons (model_flip hp) hq⟩

theorem ordered_path (sym : ∀ x y, B x y = B y x)
    {ps : List (List V)} {us : List Piece} (co : Cover (EdgeOf B) (fun _ => True) ps)
    (h : List.Forall₂ (Models B proxy) us ps) (cert : HasOrder us) :
    ∃ l, VertexPath (EdgeOf B) l ∧ ∀ x, x ∈ l := by
  obtain ⟨os,vs,ori,perm,ch⟩ := cert
  obtain ⟨qs,cq,mq⟩ := orient_model sym co h ori
  obtain ⟨ls,ml,pl⟩ := List.perm_comp_forall₂ perm mq
  have cl := cover_perm cq pl.symm
  exact ⟨_,verified_order_flattens _ cl.nonempty cl.paths cl.disj (order_edges sym ml ch),
    fun x => (cl.spans x).mpr trivial⟩

#print axioms ordered_path
end Wow199.Packets

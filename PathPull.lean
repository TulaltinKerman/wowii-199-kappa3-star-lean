import MapBits
namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

variable {m n : Nat} {e : Bool} {p : Nat → Nat} {w t : List Pair}

/-- Decoding sends slot five to the dummy, whose mask is empty. In
particular the other side must supply both actual clique attachments. -/
def fixedPiece (p : Nat → Nat) (g : List Nat) (x : Nat) : Piece :=
  if x=5 then (⟨5,0,0⟩ : Piece) else anchor g (p x)
def plain (p : Nat → Nat) (g : List Nat) (w : List Pair) (x : Nat) : Piece :=
  if x < 8 then fixedPiece p g x else packet (getPair w (x-8))
def readToken (p : Nat → Nat) (g : List Nat) (w : List Pair) (x : Nat) : Piece :=
  if x < 8 then fixedPiece p g x else ⟨8,endpoint w (x-8),endpoint w (other x-8)⟩

theorem permutationPool (hp : Leaves p) (rows : List Nat) :
    (pool rows w).Perm ((List.range (8+w.length)).map (plain p (roll rows) w)) := by
  let g := roll rows
  let f := anchor g
  rw [List.range_add,List.map_append]
  apply List.Perm.append
  · change [f 0,f 1,f 2,f 3,f 4,f 6,f 7,(⟨5,0,0⟩ : Piece)].Perm
      [f (p 0),f (p 1),f (p 2),f (p 3),f (p 4),(⟨5,0,0⟩ : Piece),f (p 6),f (p 7)]
    rw [hp.fixed 4 (by decide),hp.fixed 6 (by decide),hp.fixed 7 (by decide)]
    have d : ([f 6,f 7] ++ [(⟨5,0,0⟩ : Piece)]).Perm ((⟨5,0,0⟩ : Piece)::[f 6,f 7]) :=
      List.perm_middle (l₁:=[f 6,f 7]) (l₂:=[])
    exact (hp.perm.symm.map f).append (d.cons (f 4))
  · apply List.Perm.of_eq
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.length_map] at hi
    simp [plain,getPair,List.getElem?_eq_getElem hi,show ¬8+i<8 by omega]

theorem orientToken (g : List Nat) (x : Nat) :
    readToken p g w x = plain p g w (slot x) ∨
      readToken p g w x = Wow199.Packets.flip (plain p g w (slot x)) := by
  by_cases h : x < 8
  · exact Or.inl (by simp [readToken,plain,slot,h])
  rw [readToken,ite_eq_right h,slot,ite_eq_right h,plain,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  by_cases e : (x-8)%2=0
  · left
    rw [endpoint,ite_eq_left e,endpoint,other,ite_eq_right h,ite_eq_left e,ite_eq_right (by omega),
      show (x+1-8)/2=(x-8)/2 by omega]
    rfl
  · right
    rw [endpoint,ite_eq_right e,endpoint,other,ite_eq_right h,ite_eq_right e,ite_eq_left (by omega),
      show (x-1-8)/2=(x-8)/2 by omega]
    rfl

theorem pieceSlot (hp : Leaves p) (g : List Nat) (x : Nat) :
    (fixedPiece p g x).slot = p x := by
  by_cases h : x=5
  · subst x; rw [hp.fixed 5 (by decide)]; rfl
  · simp [fixedPiece,h,anchor]

theorem crossEdge {x y : Nat} (hx : x < 8) (hy : 8 ≤ y) :
    edge (pack p m n e w) x y = (endpoint w (y-8)).testBit (p x) := by
  have le : x ≤ y := by omega
  rw [edge,Nat.min_eq_left le,Nat.max_eq_right le,upperEdge,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left hx,packEnd _ _ hx]

theorem edgeSym (v : Bits) (x y : Nat) : edge v x y = edge v y x := by
  rw [edge,edge,Nat.min_comm,Nat.max_comm]

theorem actualJoin (hp : Leaves p) (hm : m ∈ Wow199.K14.masks) (hn : n ∈ Wow199.K14.masks)
    {x y : Nat} (link : edge (pack p m n e w) (other x) y = true) :
    Joins (readToken p (roll (seed m n e)) w x) (readToken p (roll (seed m n e)) w y) := by
  by_cases hx : x < 8
  · rw [other,ite_eq_left hx] at link
    rw [readToken,ite_eq_left hx,readToken]
    by_cases hy : y < 8
    · rw [ite_eq_left hy]
      by_cases h5 : x=5
      · have ne : y ≠ 5 := by
          rintro rfl
          subst x
          contradiction
        rw [edgeSym,seedEdge hp hm hn hy hx] at link
        left
        rw [pieceSlot hp,fixedPiece,ite_eq_right ne]
        exact ⟨hp.lt (by decide) hx,link⟩
      rw [seedEdge hp hm hn hx hy] at link
      right
      rw [pieceSlot hp,fixedPiece,ite_eq_right h5]
      exact ⟨hp.lt (by decide) hy,link⟩
    rw [ite_eq_right hy]
    left
    rw [pieceSlot hp]
    rw [crossEdge hx (by omega)] at link
    exact ⟨hp.lt (by decide) hx,link⟩
  have o : 8 ≤ other x := by
    rw [other,ite_eq_right hx]; split <;> omega
  by_cases hy : y < 8
  · rw [edgeSym,crossEdge hy o] at link
    rw [readToken,ite_eq_right hx,readToken,ite_eq_left hy]
    right
    rw [pieceSlot hp]
    exact ⟨hp.lt (by decide) hy,link⟩
  have h1 : 8 ≤ min (other x) y := by omega
  have h2 : 8 ≤ max (other x) y := by omega
  rw [edge,upperEdge,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at link
  contradiction

theorem decoded (hp : Leaves p) (hm : m ∈ Wow199.K14.masks) (hn : n ∈ Wow199.K14.masks)
    (l : List Nat) (perm : (l.map slot).Perm (List.range (8+w.length)))
    (ch : Chain (fun x y => edge (pack p m n e w) (other x) y = true) l) :
    HasOrder (pool (seed m n e) w) := by
  let rows := seed m n e
  let g := roll rows
  let f := readToken p g w
  have ori : List.Forall₂ (fun a b => b = a ∨ b = Wow199.Packets.flip a)
      ((l.map slot).map (plain p g w)) (l.map f) := by
    rw [List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun x _ => orientToken g x
  obtain ⟨os,ho,po⟩ := List.perm_comp_forall₂
    ((permutationPool hp rows).trans (perm.symm.map _)) ori
  refine ⟨os,l.map f,ho,po.symm,?_⟩
  clear ori perm po
  induction ch with
  | nil => exact .nil
  | one x => exact .one _
  | cons h _ ih => exact .cons (actualJoin hp hm hn h) ih

end Wow199.Resolution

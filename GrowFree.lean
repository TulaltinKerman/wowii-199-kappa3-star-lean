import CubeTests
import PacketReduction

namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

private def total (g s r : List Nat) : Nat :=
  (s.map (fun x => (r.filter (fun y => x < y && adj g x y)).length)).sum

private theorem counted (g s : List Nat) : countEdges g s = total g s s := by
  unfold countEdges
  suffices ∀ t : List Nat, ∀ a : Nat,
      t.foldl (fun n x => n + (s.filter (fun y => x < y && adj g x y)).length) a =
      a + total g t s by simpa using this s 0
  intro t
  induction t with
  | nil => simp [total]
  | cons x t ih => intro a; rw [List.foldl_cons,ih]; simp [total,Nat.add_assoc]

private theorem column (g s r : List Nat) (x : Nat) :
    total g s (x::r) = total g s r + (s.filter fun y => y < x && adj g y x).length := by
  induction s with
  | nil => simp [total]
  | cons y t ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [List.filter_cons]
    split <;> first | omega | (simp only [List.length_cons]; omega)

private theorem row (g s : List Nat) (x : Nat)
    (sym : ∀ y ∈ s, adj g x y = adj g y x) (hx : x ∉ s) :
    total g (x::s) (x::s) = total g s s + (s.filter (adj g x)).length := by
  have len : (s.filter (fun y => x < y && adj g x y)).length +
      (s.filter (fun y => y < x && adj g y x)).length = (s.filter (adj g x)).length := by
    induction s with
    | nil => rfl
    | cons y s ih =>
      simp only [List.mem_cons,not_or] at hx
      specialize ih (fun a h => sym a (by simp [h])) hx.2
      have eq := sym y (by simp)
      rcases Nat.lt_or_gt_of_ne hx.1 with lt | gt
      · cases e : adj g y x <;> simp [lt,Nat.not_lt_of_ge (Nat.le_of_lt lt),eq,e] <;> omega
      · cases e : adj g y x <;> simp [gt,Nat.not_lt_of_ge (Nat.le_of_lt gt),eq,e] <;> omega
  change ((x::s).filter fun y => x < y && adj g x y).length + total g s (x::s) = _
  rw [column]
  simp only [List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  omega

private theorem advance (g s : List Nat) (n : Nat) (t : List Nat) :
    flood g s (n+1) t =
      s.filter (fun v => (flood g s n t).contains v || (flood g s n t).any (adj g v)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [flood, ih]; rfl

private def treeSeq (g : List Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | x::y::ys => ((y::ys).filter (adj g x)).length = 1 ∧ treeSeq g (y::ys)

private theorem seqFacts (g s T : List Nat) (sub : s ⊆ T) (nd : s.Nodup)
    (hs : ∀ a ∈ s, ∀ b ∈ s, adj g a b = adj g b a) (seq : treeSeq g s) :
    total g s s = s.length - 1 ∧ s ⊆ flood g T (s.length-1) [s.reverse.head!] := by
  induction s with
  | nil => simp [total]
  | cons x t ih =>
    cases t with
    | nil => simp [total,List.filter_cons,flood]; rfl
    | cons y ys =>
      rw [treeSeq] at seq
      rw [List.nodup_cons] at nd
      have ti : y::ys ⊆ x::y::ys := List.subset_cons_of_subset _ (List.Subset.refl _)
      obtain ⟨a,b⟩ := ih (ti.trans sub) nd.2 (fun i hi j hj => hs i (ti hi) j (ti hj)) seq.2
      constructor
      · rw [row _ _ _ (fun v hv => hs x (by simp) v (ti hv)) nd.1,seq.1,a]
        simp
      · have he : (x::y::ys).reverse.head! = (y::ys).reverse.head! := by
          rw [List.reverse_cons]
          have ne : (y::ys).reverse ≠ [] := by simp
          generalize (y::ys).reverse = t at ne ⊢
          cases t with
          | nil => contradiction
          | cons => rfl
        rw [he, show (x::y::ys).length-1 = ((y::ys).length-1)+1 by simp, advance]
        intro v hv
        refine List.mem_filter.mpr ⟨sub hv,?_⟩
        simp only [Bool.or_eq_true]
        rcases List.mem_cons.mp hv with rfl|h
        · right
          have ne : ((y::ys).filter (adj g v)).length > 0 := by rw [seq.1]; decide
          obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp ne
          obtain ⟨hu,e⟩ := List.mem_filter.mp hu
          exact List.any_eq_true.mpr ⟨u,b hu,e⟩
        · exact Or.inl (by simpa using b h)

private theorem seqOfMap {v : Bits} {g l : List Nat} {f : Nat → Nat}
    (gr : grows v l = true)
    (edges : ∀ x ∈ l, ∀ y ∈ l, edge v x y = adj g (f x) (f y)) :
    treeSeq g (l.map f) := by
  induction l with
  | nil => exact trivial
  | cons x t ih =>
    cases t with
    | nil => exact trivial
    | cons y ys =>
      simp only [grows,Bool.and_eq_true,beq_iff_eq] at gr
      rw [List.map_cons,List.map_cons,treeSeq]
      have eq : (y::ys).filter (edge v x) = (y::ys).filter (adj g (f x) ∘ f) :=
        List.filter_congr fun z hz => edges x (by simp) z (by simp [hz])
      refine ⟨?_,ih gr.2 (fun i hi j hj => edges i (by simp [hi]) j (by simp [hj]))⟩
      rw [eq] at gr
      change (((y::ys).map f).filter (adj g (f x))).length = 1
      rw [List.filter_map,List.length_map]
      exact gr.1

theorem forbidden {v : Bits} {rs l : List Nat} {f : Nat → Nat} (legal : Legal rs)
    (n : l.length = 6) (gr : grows v l = true) (nd : (l.map f).Nodup)
    (bounded : ∀ x ∈ l, f x < (roll rs).length)
    (edges : ∀ x ∈ l, ∀ y ∈ l, edge v x y = adj (roll rs) (f x) (f y)) : False := by
  let s := l.map f
  have sy : ∀ a ∈ s, ∀ b ∈ s, adj (roll rs) a b = adj (roll rs) b a := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [←edges x hx y hy,←edges y hy x hx,edge,edge,Nat.min_comm,Nat.max_comm]
  have len : s.length = 6 := by simp [s,n]
  have subs : s ⊆ s.reverse := by simp
  obtain ⟨a,b⟩ := seqFacts _ s s.reverse subs nd sy (seqOfMap gr edges)
  rw [len] at a b
  have reach : (flood (roll rs) s.reverse 5 [s.reverse.head!]).length = 6 := by
    have le := nd.length_le_of_subset b
    have le' : (flood (roll rs) s.reverse 5 [s.reverse.head!]).length ≤ s.reverse.length := by
      rw [show 5 = 4+1 by rfl,advance]
      exact List.length_filter_le _ _
    rw [List.length_reverse,len] at le'
    rw [len] at le
    change 6 ≤ (flood (roll rs) s.reverse 5 [s.reverse.head!]).length at le
    omega
  have cn : countEdges (roll rs) s.reverse = 5 := by
    rw [counted]
    simpa [total,List.filter_reverse] using a
  have no := legal s.reverse (by simp [len]) ((List.reverse_perm s).symm.nodup_iff.mp nd) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    exact bounded x hx)
  simp [treeOn,cn,reach] at no
end Wow199.Resolution

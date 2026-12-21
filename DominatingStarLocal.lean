import Lean
namespace Wow199.Zero

def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => let xs := subsets n; xs ++ xs.map (fun s => n :: s)

def lastSix (n : Nat) : List (List Nat) :=
  ((subsets n).filter (fun s => s.length == 5)).map (n :: ·)

def bit (i : Nat) : Nat := 1 <<< i
def stars : List Nat := [16,16,16,16,15]

def add (g : List Nat) (row : Nat) : List Nat :=
  g.zipIdx.map (fun (m,i) => if row.testBit i then m ||| bit g.length else m) ++ [row]

def adj (g : List Nat) (i j : Nat) : Bool := (g[i]?.getD 0).testBit j

def countEdges (g : List Nat) (s : List Nat) : Nat :=
  s.foldl (fun n u => n + (s.filter (fun v => (u < v) && adj g u v)).length) 0

def flood (g : List Nat) (s : List Nat) : Nat → List Nat → List Nat
  | 0, reached => reached
  | n+1, reached =>
     flood g s n (s.filter (fun v => reached.contains v || reached.any (adj g v)))

def treeOn (g : List Nat) (s : List Nat) : Bool :=
  countEdges g s == 5 && (flood g s 5 [s.head!]).length == 6

def pop (m : Nat) : Nat := ((List.range 10).filter m.testBit).length

def validStep (g : List Nat) (w r : Nat) : Bool :=
  let h := add g r
  let w' := w ||| bit g.length
  (h.take 5).all (fun v => pop (v &&& w') ≤ 3) &&
  !(lastSix g.length).any (treeOn h)

def choices (d lo : Nat) : List Nat :=
  ((List.range 32).drop 1).filter (fun x => (lo ≤ x) && (x &&& d == 0))

def search (d : Nat) : Nat → List Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _ => [[]]
  | k+1, g, w, lo =>
    (choices d lo).flatMap (fun r =>
      if validStep g w r then
        (search d k (add g r) (w ||| bit g.length) r).map (r :: ·)
      else [])

def roll (rows : List Nat) : List Nat := rows.foldl add stars

def zeroCandidates : List (Nat × List Nat) :=
  (List.range 17).flatMap fun d =>
    (search d (5-pop d) stars d 1).map (fun rs => (d,rs))

def hasRemoteStar (g : List Nat) : Bool :=
  let vs := List.range g.length
  vs.any fun c =>
    vs.any fun z =>
      if c == z || adj g c z then false else
      let opts := vs.filter fun v => adj g c v && !(v == z || adj g z v)
      opts.any fun a => opts.any fun b => opts.any fun x => opts.any fun y =>
        a < b && b < x && x < y &&
        !(adj g a b || adj g a x || adj g a y || adj g b x || adj g b y || adj g x y)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def canonical : List (Nat × List Nat) :=
  [(0,[3,12,19,19,28]),(0,[3,12,19,28,28]),
   (0,[5,10,21,21,26]),(0,[5,10,21,26,26]),
   (0,[6,9,22,22,25]),(0,[6,9,22,25,25])]


theorem canonical_has_remote_star (p : Nat × List Nat) (hp : p ∈ canonical) :
    hasRemoteStar (roll p.2) = true := by
  simp only [canonical, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

inductive Accepts (d : Nat) : Nat → List Nat → Nat → Nat → List Nat → Prop
  | nil (g w lo) : Accepts d 0 g w lo []
  | cons (hr : r ∈ choices d lo) (hv : validStep g w r = true)
      (h : Accepts d k (add g r) (w ||| bit g.length) r rs) :
      Accepts d (k+1) g w lo (r :: rs)

theorem accepted_in_search {d k g w lo rs} (h : Accepts d k g w lo rs) :
    rs ∈ search d k g w lo := by
  induction h with
  | nil => simp [search]
  | @cons lo r g w k rs hr hv h ih =>
    simp only [search, List.mem_flatMap]
    refine ⟨r,hr,?_⟩
    simp [hv, ih]

#print axioms canonical_has_remote_star
end Wow199.Zero


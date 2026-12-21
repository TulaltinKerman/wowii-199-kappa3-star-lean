import Lean

/- WOWII #199, local four-leaf-star gateway classification.
   Labels: 0 center, 1..4 leaves, 5..6 gateways, 7..8 private witnesses.
   A mask records edges to vertices 0..4. The last bit e records edge 5--6. -/
namespace Wow199.K14

def masks : List Nat := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29]

def edge (a b : Nat) (e : Bool) (x y : Nat) : Bool :=
  let i := min x y
  let j := max x y
  ((i == 0) && (1 ≤ j) && (j ≤ 4)) ||
  ((i ≤ 4) && (j == 5) && a.testBit i) ||
  ((i ≤ 4) && (j == 6) && b.testBit i) ||
  ((i == 5) && (j == 6) && e) ||
  ((i == 5) && (j == 7)) ||
  ((i == 6) && (j == 8))

def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => let xs := subsets n; xs ++ xs.map (fun s => n :: s)

def six : List (List Nat) := [
  [5,4,3,2,1,0],
  [6,4,3,2,1,0],
  [6,5,3,2,1,0],
  [6,5,4,2,1,0],
  [6,5,4,3,1,0],
  [6,5,4,3,2,0],
  [6,5,4,3,2,1],
  [7,4,3,2,1,0],
  [7,5,3,2,1,0],
  [7,5,4,2,1,0],
  [7,5,4,3,1,0],
  [7,5,4,3,2,0],
  [7,5,4,3,2,1],
  [7,6,3,2,1,0],
  [7,6,4,2,1,0],
  [7,6,4,3,1,0],
  [7,6,4,3,2,0],
  [7,6,4,3,2,1],
  [7,6,5,2,1,0],
  [7,6,5,3,1,0],
  [7,6,5,3,2,0],
  [7,6,5,3,2,1],
  [7,6,5,4,1,0],
  [7,6,5,4,2,0],
  [7,6,5,4,2,1],
  [7,6,5,4,3,0],
  [7,6,5,4,3,1],
  [7,6,5,4,3,2],
  [8,4,3,2,1,0],
  [8,5,3,2,1,0],
  [8,5,4,2,1,0],
  [8,5,4,3,1,0],
  [8,5,4,3,2,0],
  [8,5,4,3,2,1],
  [8,6,3,2,1,0],
  [8,6,4,2,1,0],
  [8,6,4,3,1,0],
  [8,6,4,3,2,0],
  [8,6,4,3,2,1],
  [8,6,5,2,1,0],
  [8,6,5,3,1,0],
  [8,6,5,3,2,0],
  [8,6,5,3,2,1],
  [8,6,5,4,1,0],
  [8,6,5,4,2,0],
  [8,6,5,4,2,1],
  [8,6,5,4,3,0],
  [8,6,5,4,3,1],
  [8,6,5,4,3,2],
  [8,7,3,2,1,0],
  [8,7,4,2,1,0],
  [8,7,4,3,1,0],
  [8,7,4,3,2,0],
  [8,7,4,3,2,1],
  [8,7,5,2,1,0],
  [8,7,5,3,1,0],
  [8,7,5,3,2,0],
  [8,7,5,3,2,1],
  [8,7,5,4,1,0],
  [8,7,5,4,2,0],
  [8,7,5,4,2,1],
  [8,7,5,4,3,0],
  [8,7,5,4,3,1],
  [8,7,5,4,3,2],
  [8,7,6,2,1,0],
  [8,7,6,3,1,0],
  [8,7,6,3,2,0],
  [8,7,6,3,2,1],
  [8,7,6,4,1,0],
  [8,7,6,4,2,0],
  [8,7,6,4,2,1],
  [8,7,6,4,3,0],
  [8,7,6,4,3,1],
  [8,7,6,4,3,2],
  [8,7,6,5,1,0],
  [8,7,6,5,2,0],
  [8,7,6,5,2,1],
  [8,7,6,5,3,0],
  [8,7,6,5,3,1],
  [8,7,6,5,3,2],
  [8,7,6,5,4,0],
  [8,7,6,5,4,1],
  [8,7,6,5,4,2],
  [8,7,6,5,4,3]
]

theorem six_enumerated : six = (subsets 9).filter (fun s => s.length == 6) := by decide +kernel

def countEdges (adj : Nat → Nat → Bool) (s : List Nat) : Nat :=
  s.foldl (fun n u => n + (s.filter (fun v => (u < v) && adj u v)).length) 0

def flood (adj : Nat → Nat → Bool) (s : List Nat) : Nat → List Nat → List Nat
  | 0, reached => reached
  | n+1, reached =>
    flood adj s n (s.filter (fun v => reached.contains v || reached.any (adj v)))

def treeOn (adj : Nat → Nat → Bool) (s : List Nat) : Bool :=
  countEdges adj s == 5 && (flood adj s 5 [s.head!]).length == 6

def allowed (a b : Nat) (e : Bool) : Bool :=
  !six.any (treeOn (edge a b e))

def pairMasks : List Nat := [7,11,13,19,21,25]
def tripleMasks : List Nat := [14,22,26,28]

def nonedgeRule (a b : Nat) : Bool :=
  (pairMasks.contains a && pairMasks.contains b && b == 32 - a) ||
  (tripleMasks.contains a && b == a+1) ||
  (tripleMasks.contains b && a == b+1)

def edgeRule (a b : Nat) : Bool :=
  (a == b) ||
  (pairMasks.contains a && tripleMasks.contains (b-1) && (a &&& b) == a) ||
  (pairMasks.contains b && tripleMasks.contains (a-1) && (a &&& b) == b)

def edgeRow (a : Nat) : Bool :=
  masks.all (fun b => allowed a b true == edgeRule a b)

def partner (a : Nat) : Nat :=
  if pairMasks.contains a then 32-a
  else if tripleMasks.contains a then a+1 else a-1

def partnerCheck : Bool :=
  masks.all (fun a =>
    (!nonedgeRule a a) && masks.all (fun b => nonedgeRule a b == (b == partner a)))

def row (a : Nat) : Bool :=
  masks.all (fun b => allowed a b false == nonedgeRule a b)

set_option maxRecDepth 16384
set_option maxHeartbeats 0


abbrev Cert := Nat × Nat × Bool × List Nat
def verify (p : Cert) : Bool :=
  six.contains p.2.2.2 && treeOn (edge p.1 p.2.1 p.2.2.1) p.2.2.2

def hasCert (xs : List Cert) (b : Nat) (e : Bool) : Bool :=
  xs.any (fun p => p.2.1 == b && p.2.2.1 == e)

def rule (a b : Nat) (e : Bool) : Bool :=
  if e then edgeRule a b else nonedgeRule a b

def checkCerts (a : Nat) (xs : List Cert) : Bool :=
  xs.all (fun p => p.1 == a && verify p) &&
  masks.all (fun b => (rule a b false || hasCert xs b false) &&
                      (rule a b true || hasCert xs b true))
def cert7 : List Cert := [
  (7,7,false,[7,6,5,4,3,0]),
  (7,11,false,[7,6,5,3,2,1]),
  (7,11,true,[8,7,6,5,3,2]),
  (7,13,false,[7,6,5,3,2,1]),
  (7,13,true,[8,7,6,5,3,1]),
  (7,14,false,[7,6,5,4,3,0]),
  (7,14,true,[8,7,6,5,4,0]),
  (7,15,false,[8,7,6,5,3,1]),
  (7,19,false,[7,6,5,4,2,1]),
  (7,19,true,[8,7,6,5,4,2]),
  (7,21,false,[7,6,5,4,2,1]),
  (7,21,true,[8,7,6,5,4,1]),
  (7,22,false,[7,6,5,4,3,0]),
  (7,22,true,[8,7,6,5,3,0]),
  (7,23,false,[8,7,6,5,3,0]),
  (7,25,true,[6,5,4,3,2,1]),
  (7,26,false,[6,5,4,3,2,1]),
  (7,26,true,[7,6,5,4,3,2]),
  (7,27,false,[6,5,4,3,2,1]),
  (7,27,true,[7,6,5,4,3,2]),
  (7,28,false,[6,5,4,3,2,1]),
  (7,28,true,[7,6,5,4,3,1]),
  (7,29,false,[6,5,4,3,2,1]),
  (7,29,true,[7,6,5,4,3,1])
]
private theorem checked7 : checkCerts 7 cert7 = true := by decide +kernel

def cert11 : List Cert := [
  (11,7,false,[7,6,5,3,2,1]),
  (11,7,true,[8,7,6,5,3,2]),
  (11,11,false,[7,6,5,4,2,0]),
  (11,13,false,[7,6,5,3,2,1]),
  (11,13,true,[8,7,6,5,2,1]),
  (11,14,false,[7,6,5,4,2,0]),
  (11,14,true,[8,7,6,5,4,0]),
  (11,15,false,[8,7,6,5,2,1]),
  (11,19,false,[7,6,5,4,3,1]),
  (11,19,true,[8,7,6,5,4,3]),
  (11,21,true,[6,5,4,3,2,1]),
  (11,22,false,[6,5,4,3,2,1]),
  (11,22,true,[7,6,5,4,3,2]),
  (11,23,false,[6,5,4,3,2,1]),
  (11,23,true,[7,6,5,4,3,2]),
  (11,25,false,[7,6,5,4,3,1]),
  (11,25,true,[8,7,6,5,4,1]),
  (11,26,false,[7,6,5,4,2,0]),
  (11,26,true,[8,7,6,5,2,0]),
  (11,27,false,[8,7,6,5,2,0]),
  (11,28,false,[6,5,4,3,2,1]),
  (11,28,true,[7,6,5,4,2,1]),
  (11,29,false,[6,5,4,3,2,1]),
  (11,29,true,[7,6,5,4,2,1])
]
private theorem checked11 : checkCerts 11 cert11 = true := by decide +kernel

def cert13 : List Cert := [
  (13,7,false,[7,6,5,3,2,1]),
  (13,7,true,[8,7,6,5,3,1]),
  (13,11,false,[7,6,5,3,2,1]),
  (13,11,true,[8,7,6,5,2,1]),
  (13,13,false,[7,6,5,4,1,0]),
  (13,14,false,[7,6,5,4,1,0]),
  (13,14,true,[8,7,6,5,4,0]),
  (13,15,false,[8,7,6,5,2,1]),
  (13,19,true,[6,5,4,3,2,1]),
  (13,21,false,[7,6,5,4,3,2]),
  (13,21,true,[8,7,6,5,4,3]),
  (13,22,false,[6,5,4,3,2,1]),
  (13,22,true,[7,6,5,4,3,1]),
  (13,23,false,[6,5,4,3,2,1]),
  (13,23,true,[7,6,5,4,3,1]),
  (13,25,false,[7,6,5,4,3,2]),
  (13,25,true,[8,7,6,5,4,2]),
  (13,26,false,[6,5,4,3,2,1]),
  (13,26,true,[7,6,5,4,2,1]),
  (13,27,false,[6,5,4,3,2,1]),
  (13,27,true,[7,6,5,4,2,1]),
  (13,28,false,[7,6,5,4,1,0]),
  (13,28,true,[8,7,6,5,1,0]),
  (13,29,false,[8,7,6,5,1,0])
]
private theorem checked13 : checkCerts 13 cert13 = true := by decide +kernel

def cert14 : List Cert := [
  (14,7,false,[7,6,5,4,3,0]),
  (14,7,true,[8,7,6,5,4,0]),
  (14,11,false,[7,6,5,4,2,0]),
  (14,11,true,[8,7,6,5,4,0]),
  (14,13,false,[7,6,5,4,1,0]),
  (14,13,true,[8,7,6,5,4,0]),
  (14,14,false,[7,6,5,4,1,0]),
  (14,15,true,[8,7,6,5,4,0]),
  (14,19,false,[6,5,4,3,2,1]),
  (14,19,true,[7,6,5,4,3,2]),
  (14,21,false,[6,5,4,3,2,1]),
  (14,21,true,[7,6,5,4,3,1]),
  (14,22,false,[7,6,5,4,3,0]),
  (14,22,true,[8,7,6,5,3,0]),
  (14,23,false,[7,6,5,4,3,1]),
  (14,23,true,[8,7,6,5,4,3]),
  (14,25,false,[6,5,4,3,2,1]),
  (14,25,true,[7,6,5,4,2,1]),
  (14,26,false,[7,6,5,4,2,0]),
  (14,26,true,[8,7,6,5,2,0]),
  (14,27,false,[7,6,5,4,2,1]),
  (14,27,true,[8,7,6,5,4,2]),
  (14,28,false,[7,6,5,4,1,0]),
  (14,28,true,[8,7,6,5,1,0]),
  (14,29,false,[7,6,5,4,2,1]),
  (14,29,true,[8,7,6,5,4,1])
]
private theorem checked14 : checkCerts 14 cert14 = true := by decide +kernel

def cert15 : List Cert := [
  (15,7,false,[8,7,6,5,3,1]),
  (15,11,false,[8,7,6,5,2,1]),
  (15,13,false,[8,7,6,5,2,1]),
  (15,14,true,[8,7,6,5,4,0]),
  (15,15,false,[8,7,6,5,4,0]),
  (15,19,false,[6,5,4,3,2,1]),
  (15,19,true,[7,6,5,4,3,2]),
  (15,21,false,[6,5,4,3,2,1]),
  (15,21,true,[7,6,5,4,3,1]),
  (15,22,false,[7,6,5,4,3,1]),
  (15,22,true,[8,7,6,5,4,3]),
  (15,23,false,[7,6,5,4,3,1]),
  (15,23,true,[8,7,6,5,4,3]),
  (15,25,false,[6,5,4,3,2,1]),
  (15,25,true,[7,6,5,4,2,1]),
  (15,26,false,[7,6,5,4,2,1]),
  (15,26,true,[8,7,6,5,4,2]),
  (15,27,false,[7,6,5,4,2,1]),
  (15,27,true,[8,7,6,5,4,2]),
  (15,28,false,[7,6,5,4,2,1]),
  (15,28,true,[8,7,6,5,4,1]),
  (15,29,false,[7,6,5,4,2,1]),
  (15,29,true,[8,7,6,5,4,1])
]
private theorem checked15 : checkCerts 15 cert15 = true := by decide +kernel

def cert19 : List Cert := [
  (19,7,false,[7,6,5,4,2,1]),
  (19,7,true,[8,7,6,5,4,2]),
  (19,11,false,[7,6,5,4,3,1]),
  (19,11,true,[8,7,6,5,4,3]),
  (19,13,true,[6,5,4,3,2,1]),
  (19,14,false,[6,5,4,3,2,1]),
  (19,14,true,[7,6,5,4,3,2]),
  (19,15,false,[6,5,4,3,2,1]),
  (19,15,true,[7,6,5,4,3,2]),
  (19,19,false,[7,6,5,3,2,0]),
  (19,21,false,[7,6,5,4,2,1]),
  (19,21,true,[8,7,6,5,2,1]),
  (19,22,false,[7,6,5,3,2,0]),
  (19,22,true,[8,7,6,5,3,0]),
  (19,23,false,[8,7,6,5,2,1]),
  (19,25,false,[7,6,5,4,3,1]),
  (19,25,true,[8,7,6,5,3,1]),
  (19,26,false,[7,6,5,3,2,0]),
  (19,26,true,[8,7,6,5,2,0]),
  (19,27,false,[8,7,6,5,2,0]),
  (19,28,false,[6,5,4,3,2,1]),
  (19,28,true,[7,6,5,3,2,1]),
  (19,29,false,[6,5,4,3,2,1]),
  (19,29,true,[7,6,5,3,2,1])
]
private theorem checked19 : checkCerts 19 cert19 = true := by decide +kernel

def cert21 : List Cert := [
  (21,7,false,[7,6,5,4,2,1]),
  (21,7,true,[8,7,6,5,4,1]),
  (21,11,true,[6,5,4,3,2,1]),
  (21,13,false,[7,6,5,4,3,2]),
  (21,13,true,[8,7,6,5,4,3]),
  (21,14,false,[6,5,4,3,2,1]),
  (21,14,true,[7,6,5,4,3,1]),
  (21,15,false,[6,5,4,3,2,1]),
  (21,15,true,[7,6,5,4,3,1]),
  (21,19,false,[7,6,5,4,2,1]),
  (21,19,true,[8,7,6,5,2,1]),
  (21,21,false,[7,6,5,3,1,0]),
  (21,22,false,[7,6,5,3,1,0]),
  (21,22,true,[8,7,6,5,3,0]),
  (21,23,false,[8,7,6,5,2,1]),
  (21,25,false,[7,6,5,4,3,2]),
  (21,25,true,[8,7,6,5,3,2]),
  (21,26,false,[6,5,4,3,2,1]),
  (21,26,true,[7,6,5,3,2,1]),
  (21,27,false,[6,5,4,3,2,1]),
  (21,27,true,[7,6,5,3,2,1]),
  (21,28,false,[7,6,5,3,1,0]),
  (21,28,true,[8,7,6,5,1,0]),
  (21,29,false,[8,7,6,5,1,0])
]
private theorem checked21 : checkCerts 21 cert21 = true := by decide +kernel

def cert22 : List Cert := [
  (22,7,false,[7,6,5,4,3,0]),
  (22,7,true,[8,7,6,5,3,0]),
  (22,11,false,[6,5,4,3,2,1]),
  (22,11,true,[7,6,5,4,3,2]),
  (22,13,false,[6,5,4,3,2,1]),
  (22,13,true,[7,6,5,4,3,1]),
  (22,14,false,[7,6,5,4,3,0]),
  (22,14,true,[8,7,6,5,3,0]),
  (22,15,false,[7,6,5,4,3,1]),
  (22,15,true,[8,7,6,5,4,3]),
  (22,19,false,[7,6,5,3,2,0]),
  (22,19,true,[8,7,6,5,3,0]),
  (22,21,false,[7,6,5,3,1,0]),
  (22,21,true,[8,7,6,5,3,0]),
  (22,22,false,[7,6,5,3,1,0]),
  (22,23,true,[8,7,6,5,3,0]),
  (22,25,false,[6,5,4,3,2,1]),
  (22,25,true,[7,6,5,3,2,1]),
  (22,26,false,[7,6,5,3,2,0]),
  (22,26,true,[8,7,6,5,2,0]),
  (22,27,false,[7,6,5,3,2,1]),
  (22,27,true,[8,7,6,5,3,2]),
  (22,28,false,[7,6,5,3,1,0]),
  (22,28,true,[8,7,6,5,1,0]),
  (22,29,false,[7,6,5,3,2,1]),
  (22,29,true,[8,7,6,5,3,1])
]
private theorem checked22 : checkCerts 22 cert22 = true := by decide +kernel

def cert23 : List Cert := [
  (23,7,false,[8,7,6,5,3,0]),
  (23,11,false,[6,5,4,3,2,1]),
  (23,11,true,[7,6,5,4,3,2]),
  (23,13,false,[6,5,4,3,2,1]),
  (23,13,true,[7,6,5,4,3,1]),
  (23,14,false,[7,6,5,4,3,1]),
  (23,14,true,[8,7,6,5,4,3]),
  (23,15,false,[7,6,5,4,3,1]),
  (23,15,true,[8,7,6,5,4,3]),
  (23,19,false,[8,7,6,5,2,1]),
  (23,21,false,[8,7,6,5,2,1]),
  (23,22,true,[8,7,6,5,3,0]),
  (23,23,false,[8,7,6,5,3,0]),
  (23,25,false,[6,5,4,3,2,1]),
  (23,25,true,[7,6,5,3,2,1]),
  (23,26,false,[7,6,5,3,2,1]),
  (23,26,true,[8,7,6,5,3,2]),
  (23,27,false,[7,6,5,3,2,1]),
  (23,27,true,[8,7,6,5,3,2]),
  (23,28,false,[7,6,5,3,2,1]),
  (23,28,true,[8,7,6,5,3,1]),
  (23,29,false,[7,6,5,3,2,1]),
  (23,29,true,[8,7,6,5,3,1])
]
private theorem checked23 : checkCerts 23 cert23 = true := by decide +kernel

def cert25 : List Cert := [
  (25,7,true,[6,5,4,3,2,1]),
  (25,11,false,[7,6,5,4,3,1]),
  (25,11,true,[8,7,6,5,4,1]),
  (25,13,false,[7,6,5,4,3,2]),
  (25,13,true,[8,7,6,5,4,2]),
  (25,14,false,[6,5,4,3,2,1]),
  (25,14,true,[7,6,5,4,2,1]),
  (25,15,false,[6,5,4,3,2,1]),
  (25,15,true,[7,6,5,4,2,1]),
  (25,19,false,[7,6,5,4,3,1]),
  (25,19,true,[8,7,6,5,3,1]),
  (25,21,false,[7,6,5,4,3,2]),
  (25,21,true,[8,7,6,5,3,2]),
  (25,22,false,[6,5,4,3,2,1]),
  (25,22,true,[7,6,5,3,2,1]),
  (25,23,false,[6,5,4,3,2,1]),
  (25,23,true,[7,6,5,3,2,1]),
  (25,25,false,[7,6,5,2,1,0]),
  (25,26,false,[7,6,5,2,1,0]),
  (25,26,true,[8,7,6,5,2,0]),
  (25,27,false,[8,7,6,5,2,0]),
  (25,28,false,[7,6,5,2,1,0]),
  (25,28,true,[8,7,6,5,1,0]),
  (25,29,false,[8,7,6,5,1,0])
]
private theorem checked25 : checkCerts 25 cert25 = true := by decide +kernel

def cert26 : List Cert := [
  (26,7,false,[6,5,4,3,2,1]),
  (26,7,true,[7,6,5,4,3,2]),
  (26,11,false,[7,6,5,4,2,0]),
  (26,11,true,[8,7,6,5,2,0]),
  (26,13,false,[6,5,4,3,2,1]),
  (26,13,true,[7,6,5,4,2,1]),
  (26,14,false,[7,6,5,4,2,0]),
  (26,14,true,[8,7,6,5,2,0]),
  (26,15,false,[7,6,5,4,2,1]),
  (26,15,true,[8,7,6,5,4,2]),
  (26,19,false,[7,6,5,3,2,0]),
  (26,19,true,[8,7,6,5,2,0]),
  (26,21,false,[6,5,4,3,2,1]),
  (26,21,true,[7,6,5,3,2,1]),
  (26,22,false,[7,6,5,3,2,0]),
  (26,22,true,[8,7,6,5,2,0]),
  (26,23,false,[7,6,5,3,2,1]),
  (26,23,true,[8,7,6,5,3,2]),
  (26,25,false,[7,6,5,2,1,0]),
  (26,25,true,[8,7,6,5,2,0]),
  (26,26,false,[7,6,5,2,1,0]),
  (26,27,true,[8,7,6,5,2,0]),
  (26,28,false,[7,6,5,2,1,0]),
  (26,28,true,[8,7,6,5,1,0]),
  (26,29,false,[7,6,5,3,2,1]),
  (26,29,true,[8,7,6,5,2,1])
]
private theorem checked26 : checkCerts 26 cert26 = true := by decide +kernel

def cert27 : List Cert := [
  (27,7,false,[6,5,4,3,2,1]),
  (27,7,true,[7,6,5,4,3,2]),
  (27,11,false,[8,7,6,5,2,0]),
  (27,13,false,[6,5,4,3,2,1]),
  (27,13,true,[7,6,5,4,2,1]),
  (27,14,false,[7,6,5,4,2,1]),
  (27,14,true,[8,7,6,5,4,2]),
  (27,15,false,[7,6,5,4,2,1]),
  (27,15,true,[8,7,6,5,4,2]),
  (27,19,false,[8,7,6,5,2,0]),
  (27,21,false,[6,5,4,3,2,1]),
  (27,21,true,[7,6,5,3,2,1]),
  (27,22,false,[7,6,5,3,2,1]),
  (27,22,true,[8,7,6,5,3,2]),
  (27,23,false,[7,6,5,3,2,1]),
  (27,23,true,[8,7,6,5,3,2]),
  (27,25,false,[8,7,6,5,2,0]),
  (27,26,true,[8,7,6,5,2,0]),
  (27,27,false,[8,7,6,5,2,0]),
  (27,28,false,[7,6,5,3,2,1]),
  (27,28,true,[8,7,6,5,2,1]),
  (27,29,false,[7,6,5,3,2,1]),
  (27,29,true,[8,7,6,5,2,1])
]
private theorem checked27 : checkCerts 27 cert27 = true := by decide +kernel

def cert28 : List Cert := [
  (28,7,false,[6,5,4,3,2,1]),
  (28,7,true,[7,6,5,4,3,1]),
  (28,11,false,[6,5,4,3,2,1]),
  (28,11,true,[7,6,5,4,2,1]),
  (28,13,false,[7,6,5,4,1,0]),
  (28,13,true,[8,7,6,5,1,0]),
  (28,14,false,[7,6,5,4,1,0]),
  (28,14,true,[8,7,6,5,1,0]),
  (28,15,false,[7,6,5,4,2,1]),
  (28,15,true,[8,7,6,5,4,1]),
  (28,19,false,[6,5,4,3,2,1]),
  (28,19,true,[7,6,5,3,2,1]),
  (28,21,false,[7,6,5,3,1,0]),
  (28,21,true,[8,7,6,5,1,0]),
  (28,22,false,[7,6,5,3,1,0]),
  (28,22,true,[8,7,6,5,1,0]),
  (28,23,false,[7,6,5,3,2,1]),
  (28,23,true,[8,7,6,5,3,1]),
  (28,25,false,[7,6,5,2,1,0]),
  (28,25,true,[8,7,6,5,1,0]),
  (28,26,false,[7,6,5,2,1,0]),
  (28,26,true,[8,7,6,5,1,0]),
  (28,27,false,[7,6,5,3,2,1]),
  (28,27,true,[8,7,6,5,2,1]),
  (28,28,false,[7,6,5,2,1,0]),
  (28,29,true,[8,7,6,5,1,0])
]
private theorem checked28 : checkCerts 28 cert28 = true := by decide +kernel

def cert29 : List Cert := [
  (29,7,false,[6,5,4,3,2,1]),
  (29,7,true,[7,6,5,4,3,1]),
  (29,11,false,[6,5,4,3,2,1]),
  (29,11,true,[7,6,5,4,2,1]),
  (29,13,false,[8,7,6,5,1,0]),
  (29,14,false,[7,6,5,4,2,1]),
  (29,14,true,[8,7,6,5,4,1]),
  (29,15,false,[7,6,5,4,2,1]),
  (29,15,true,[8,7,6,5,4,1]),
  (29,19,false,[6,5,4,3,2,1]),
  (29,19,true,[7,6,5,3,2,1]),
  (29,21,false,[8,7,6,5,1,0]),
  (29,22,false,[7,6,5,3,2,1]),
  (29,22,true,[8,7,6,5,3,1]),
  (29,23,false,[7,6,5,3,2,1]),
  (29,23,true,[8,7,6,5,3,1]),
  (29,25,false,[8,7,6,5,1,0]),
  (29,26,false,[7,6,5,3,2,1]),
  (29,26,true,[8,7,6,5,2,1]),
  (29,27,false,[7,6,5,3,2,1]),
  (29,27,true,[8,7,6,5,2,1]),
  (29,28,true,[8,7,6,5,1,0]),
  (29,29,false,[8,7,6,5,1,0])
]
private theorem checked29 : checkCerts 29 cert29 = true := by decide +kernel

theorem necessary_of_cert (a b : Nat) (e : Bool) (xs : List Cert)
    (h : checkCerts a xs = true) (hb : b ∈ masks) (ok : allowed a b e = true) :
    rule a b e = true := by
  have hp := Bool.and_eq_true_iff.mp h
  have hm := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp.2 b hb)
  have hc : (rule a b e || hasCert xs b e) = true := by
    cases e
    · exact hm.1
    · exact hm.2
  by_cases hn : rule a b e = true
  · exact hn
  exfalso
  have hh : hasCert xs b e = true := (Bool.or_eq_true_iff.mp hc).resolve_left hn
  obtain ⟨⟨pa,pb,pe,ps⟩, hm, hv⟩ := List.any_eq_true.mp hh
  have eqs := Bool.and_eq_true_iff.mp hv
  have eb : pb = b := beq_iff_eq.mp eqs.1
  have ee : pe = e := beq_iff_eq.mp eqs.2
  have okp := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp.1 (pa,pb,pe,ps) hm)
  have ea : pa = a := beq_iff_eq.mp okp.1
  subst pa; subst pb; subst pe
  have ht := Bool.and_eq_true_iff.mp okp.2
  have hs : ps ∈ six := List.contains_iff_mem.mp ht.1
  have hf : six.any (treeOn (edge a b e)) = true := List.any_eq_true.mpr ⟨ps,hs,ht.2⟩
  simp [allowed, hf] at ok

theorem necessary_rule (a b : Nat) (e : Bool) (ha : a ∈ masks) (hb : b ∈ masks)
    (ok : allowed a b e = true) : rule a b e = true := by
  simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact necessary_of_cert 7 b e cert7 checked7 hb ok
  · exact necessary_of_cert 11 b e cert11 checked11 hb ok
  · exact necessary_of_cert 13 b e cert13 checked13 hb ok
  · exact necessary_of_cert 14 b e cert14 checked14 hb ok
  · exact necessary_of_cert 15 b e cert15 checked15 hb ok
  · exact necessary_of_cert 19 b e cert19 checked19 hb ok
  · exact necessary_of_cert 21 b e cert21 checked21 hb ok
  · exact necessary_of_cert 22 b e cert22 checked22 hb ok
  · exact necessary_of_cert 23 b e cert23 checked23 hb ok
  · exact necessary_of_cert 25 b e cert25 checked25 hb ok
  · exact necessary_of_cert 26 b e cert26 checked26 hb ok
  · exact necessary_of_cert 27 b e cert27 checked27 hb ok
  · exact necessary_of_cert 28 b e cert28 checked28 hb ok
  · exact necessary_of_cert 29 b e cert29 checked29 hb ok

#print axioms necessary_rule
end Wow199.K14


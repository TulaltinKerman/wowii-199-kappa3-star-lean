import Rolled
namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

open Wow199.LocalBits

abbrev Pair := Nat × Nat
def getPair (w : List Pair) (i : Nat) : Pair := w[i]?.getD (0,0)
def endpoint (w : List Pair) (u : Nat) :=
  if u%2 = 0 then (getPair w (u/2)).1 else (getPair w (u/2)).2

def pack (p : Nat → Nat) (m n : Nat) (e : Bool) (w : List Pair) : Bits :=
  fun i => if i < 5 then (reorder m).testBit (p i)
    else if i < 10 then (reorder n).testBit (p (i-5))
    else if i = 10 then e
    else (endpoint w ((i-11)/8)).testBit (p ((i-11)%8))

variable {m n : Nat} {e : Bool} {p : Nat → Nat} {w : List Pair}
theorem packLo (i : Nat) (h : i < 5) :
    pack p m n e w i = (reorder m).testBit (p i) := by simp [pack,h]
theorem packHi (i : Nat) (h : i < 5) :
    pack p m n e w (5+i) = (reorder n).testBit (p i) := by
  simp [pack,show ¬ 5+i<5 by omega,show 5+i<10 by omega]
theorem packEnd (u i : Nat) (h : i < 8) :
    pack p m n e w (off u + i) = (endpoint w u).testBit (p i) := by
  unfold pack off
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show (11 + 8*u + i - 11) / 8 = u by omega,show (11 + 8*u + i - 11)%8 = i by omega]

def key (p : Nat → Nat) (a : Nat) : Nat := code (fun i => a.testBit (p i)) 0

theorem packKey (u : Nat) : code (pack p m n e w) (off u) = key p (endpoint w u) := by
  have t := packEnd (p:=p) (m:=m) (n:=n) (e:=e) (w:=w) u 0 (by decide)
  rw [Nat.add_zero] at t
  unfold key code
  rw [t,packEnd _ _ (by decide),packEnd _ _ (by decide),packEnd _ _ (by decide),
    packEnd _ _ (by decide)]

private theorem sumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem scoreOf {v : Bits} (hp : Leaves p) (a : Nat) (f : Bits)
    (eq : ∀ i < 4, v (a+i) = f (p i)) : score v a = score f 0 := by
  have t := sumPerm (hp.perm.map (fun i => (f i).toNat))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at t
  unfold score
  have t0 := eq 0 (by decide)
  rw [Nat.add_zero] at t0
  rw [t0,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  simp only [Nat.zero_add,Nat.add_assoc,Nat.add_zero] at t ⊢
  exact t

theorem hitsOf {u : Nat} (hp : Leaves p) (h : ∃ i < 4, (endpoint w u).testBit i = true) :
    1 ≤ score (pack p m n e w) (off u) := by
  rw [scoreOf hp _ (endpoint w u).testBit (fun i hi => packEnd _ _ (by omega))]
  obtain ⟨i,hi,ht⟩ := h
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> simp [score,ht] <;> omega

theorem baseOf (hp : Leaves p) (hm : m ∈ Wow199.K14.masks)
    (hn : n ∈ Wow199.K14.masks) (hw : 3 ≤ leafCount (m ||| n)) :
    seedOK (pack p m n e w) := by
  have gate (a : Nat) (ha : a ∈ Wow199.K14.masks) :
      2 ≤ score (reorder a).testBit 0 ∧
      3 ≤ score (reorder a).testBit 0 + ((reorder a).testBit 4).toNat := by
    simp only [Wow199.K14.masks,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h4 := hp.fixed 4 (by decide)
  unfold seedOK
  rw [scoreOf hp 0 (reorder m).testBit (fun i hi => by rw [Nat.zero_add,packLo i (by omega)]),
    scoreOf hp 5 (reorder n).testBit (fun i hi => packHi i (by omega)),
    packLo 4 (by decide),show 9=5+4 by rfl,packHi 4 (by decide),h4]
  have h := gate m hm
  have t := gate n hn
  refine ⟨h.1,h.2,t.1,t.2,?_⟩
  rw [scoreOf hp 0 (fun j => (reorder m).testBit j || (reorder n).testBit j) (by
    intro i hi
    rw [Nat.zero_add,joined,Nat.add_comm i 5,packLo _ (by omega),packHi _ (by omega)])]
  simp only [score,reorder,rowOf_testBit]
  simpa [leafCount,Bool.toNat] using hw

theorem gateBounds {m : Nat} (hm : m ∈ Wow199.K14.masks) (e : Bool) :
    let r := reorder m + 32 + (if e then 64 else 0)
    r < 128 ∧ r.testBit 5 = true ∧ r.testBit 6 = e ∧
      (∀ i < 5, r.testBit i = (reorder m).testBit i) := by
  have tab : ∀ a ∈ Wow199.K14.masks, ∀ b : Bool,
      let r := reorder a + 32 + (if b then 64 else 0)
      r < 128 ∧ r.testBit 5 = true ∧ r.testBit 6 = b ∧
      (∀ i ∈ [0,1,2,3,4], r.testBit i = (reorder a).testBit i) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := tab m hm e
  exact ⟨a,b,c,fun i hi => d i (by simp; omega)⟩

theorem gateSmall (_hm : m ∈ Wow199.K14.masks) : reorder m + 32 < 64 := by
  change rowOf [_,_,_,_,_] + 32 < 64
  have h : reorder m < 32 := rowOf_bound _
  unfold reorder at h
  omega

theorem seedLength : (roll (seed m n e)).length = 8 := by rw [length_roll]; rfl

theorem seedGood (hm : m ∈ Wow199.K14.masks) (hn : n ∈ Wow199.K14.masks) :
    Good (roll (seed m n e)) :=
  ((goodStars.more (show 0 < 2^stars.length by decide)).more
    (show reorder m + 32 < 2^(add stars 0).length from gateSmall hm)).more
    (show reorder n + 32 + (if e then 64 else 0) < 2^(add (add stars 0) (reorder m + 32)).length
      from (gateBounds hn e).1)

private theorem starAdj {i j : Nat} (hi : i < 5) (hj : j < 5) :
    adj stars j i = ((j == 4 && i < 4) || (i == 4 && j < 4)) := by
  have cases5 (a : Nat) (ha : a < 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases cases5 i hi with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j hj with rfl|rfl|rfl|rfl|rfl <;> decide

theorem seedEdge (hp : Leaves p) (hm : m ∈ Wow199.K14.masks) (hn : n ∈ Wow199.K14.masks)
    {i j : Nat} (hi : i < 8) (hj : j < 8) :
    edge (pack p m n e w) i j = adj (roll (seed m n e)) (p i) (p j) := by
  have upper (a b : Nat) (le : a ≤ b) (hb : b < 8) :
      upperEdge (pack p m n e w) a b = adj (roll (seed m n e)) (p b) (p a) := by
    by_cases lt : b < 5
    · rw [roll,unchanged _ (hp.lt (show 4 ≤ stars.length by decide) lt)
        (hp.lt (show 4 ≤ stars.length by decide) (by change a < 5; omega)),
        starAdj (hp.lt (by decide) (by omega)) (hp.lt (by decide) lt)]
      rw [upperEdge,if_pos (by omega)]
      by_cases t : b < 4
      · have u := hp.small t
        have z := hp.small (show a < 4 by omega)
        rw [beq_eq_false_iff_ne.mpr (show b ≠ 4 by omega),beq_eq_false_iff_ne.mpr (show p b ≠ 4 by omega),beq_eq_false_iff_ne.mpr (show p a ≠ 4 by omega)]
        rfl
      rw [show b=4 by omega,hp.fixed 4 (by decide)]
      by_cases t' : a < 4
      · simp [t',hp.small t']
      rw [show a=4 by omega,hp.fixed 4 (by decide)]
      decide
    have large (b' : Nat) (inB : b' < 3) (ltA : p a ≤ 5+b') :
        adj (roll (seed m n e)) (5+b') (p a) =
        ((seed m n e)[b']?.getD 0).testBit (p a) := addedLast (g:=stars) inB ltA
    have pa := hp.lt (show 4 ≤ b+1 by omega) (show a < b+1 by omega)
    rw [hp.fixed b (by omega)]
    have bc : b=5 ∨ b=6 ∨ b=7 := by omega
    rcases bc with rfl|rfl|rfl
    · rw [large 0 (by decide) (by omega)]
      change false = Nat.testBit 0 (p a)
      simp
    · rw [large 1 (by decide) (by omega)]
      change (if a < 5 then pack p m n e w (0+a) else if a == 5 then true else
        if a < 6 then pack p m n e w 10 else false) = (reorder m + 32).testBit (p a)
      by_cases ha : a < 5
      · rw [if_pos ha,Nat.zero_add,packLo _ ha]
        exact ((gateBounds hm false).2.2.2 _ (hp.lt (by decide) ha)).symm
      rw [hp.fixed a (by omega)]
      have cc : a=5 ∨ a=6 := by omega
      rcases cc with rfl|rfl
      · exact (gateBounds hm false).2.1.symm
      · exact (gateBounds hm false).2.2.1.symm
    · rw [large 2 (by decide) (by omega)]
      change (if a < 5 then pack p m n e w (5+a) else if a == 5 then true else
        if a < 7 then pack p m n e w 10 else false) =
        (reorder n + 32 + if e then 64 else 0).testBit (p a)
      by_cases ha : a < 5
      · rw [if_pos ha,packHi _ ha]
        exact ((gateBounds hn e).2.2.2 _ (hp.lt (by decide) ha)).symm
      rw [hp.fixed a (by omega)]
      have cc : a=5 ∨ a=6 ∨ a=7 := by omega
      rcases cc with rfl|rfl|rfl
      · exact (gateBounds hn e).2.1.symm
      · exact (gateBounds hn e).2.2.1.symm
      · exact (Nat.testBit_lt_two_pow (gateBounds hn e).1).symm
  unfold edge
  rcases Nat.le_total i j with h|h
  · rw [Nat.min_eq_left h,Nat.max_eq_right h,upper _ _ h hj]
    exact (seedGood hm hn).sym _ (by rw [seedLength]; exact hp.lt (by decide) hj)
      _ (by rw [seedLength]; exact hp.lt (by decide) hi)
  rw [Nat.min_eq_right h,Nat.max_eq_left h,upper _ _ h hi]
end Wow199.Resolution

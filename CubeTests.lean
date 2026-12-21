import CubeReplay
import K14PathSpliceCore

namespace Wow199.Resolution
open Wow199.Splice
abbrev Bits := Nat → Bool
def lo (w : Nat) : Bits := fun i => w.testBit (2*i+1)
def hi (w : Nat) : Bits := fun i => !w.testBit (2*i)
def LeBits (a b : Bits) := ∀ i, a i = true → b i = true

theorem bounds {v : Bits} {w : Nat} (h : Matches v w) :
    LeBits (lo w) v ∧ LeBits v (hi w) := by
  constructor
  · intro i hi'
    have a := h (2*i+1) hi'
    rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at a
    exact a
  · intro i hi'
    unfold hi
    cases e : w.testBit (2*i)
    · rfl
    have a := h (2*i) e
    rw [show 2*i/2=i by omega,show (2*i)%2=0 by omega,hi'] at a
    contradiction

/-- Tokens 0 through 7 are fixed. Each remaining piece has two tokens.
The low bit selects which of its ends is the entry. -/
def slot (u : Nat) := if u < 8 then u else 8+(u-8)/2
def other (u : Nat) := if u < 8 then u else if (u-8)%2=0 then u+1 else u-1
def off (a : Nat) := 11+8*a
def upperEdge (v : Bits) (i j : Nat) : Bool :=
  if j < 6 then (j == 4 && i < 4)
  else if j < 8 then
    if i < 5 then v ((j-6)*5+i)
    else if i == 5 then true else if i < j then v 10 else false
  else if i < 8 then v (off (j-8)+i) else false

def edge (v : Bits) (x y : Nat) : Bool := upperEdge v (min x y) (max x y)

def score (v : Bits) (a : Nat) : Nat :=
  (v a).toNat + (v (a+1)).toNat + (v (a+2)).toNat + (v (a+3)).toNat
def code (v : Bits) (a : Nat) : Nat :=
  (v a).toNat + 2*(v (a+1)).toNat + 4*(v (a+2)).toNat +
    8*(v (a+3)).toNat + 16*(v (a+4)).toNat
def joined (v : Bits) : Bits := fun i => v i || v (i+5)
def seedOK (v : Bits) : Prop :=
  2 ≤ score v 0 ∧ 3 ≤ score v 0 + (v 4).toNat ∧
  2 ≤ score v 5 ∧ 3 ≤ score v 5 + (v 9).toNat ∧ 3 ≤ score (joined v) 0
instance (v : Bits) : Decidable (seedOK v) := by unfold seedOK; infer_instance

def before (k a b : Nat) : Prop :=
  2 ≤ a ∧ a%2=0 ∧ b < 2*k ∧ (b=a+1 ∨ b=a+2)
instance (k a b : Nat) : Decidable (before k a b) := by unfold before; infer_instance

def grows (v : Bits) : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => (((y::ys).filter (edge v x)).length == 1) && grows v (y::ys)
def forcedTree (a b : Bits) : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => (((y::ys).filter (edge a x)).length == 1) &&
      (((y::ys).filter (edge b x)).length == 1) && forcedTree a b (y::ys)
def walks (v : Bits) : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => edge v (other x) y && walks v (y::ys)

structure Frame (k : Nat) (v : Bits) : Prop where
  base : seedOK v
  first : v 11 = true ∧ v 20 = true
  hits : ∀ a < 2*k, 1 ≤ score v (off a)
  sorted : ∀ a b, before k a b → code v (off a) ≤ code v (off b)
  noTree : ∀ l : List Nat, l.length = 6 → (l.map slot).Nodup →
    (∀ x ∈ l, x < 8+2*k) → grows v l = true → False
  noPath : ∀ l : List Nat, (l.map slot).Perm (List.range (8+k)) →
    (∀ x ∈ l, x < 8+2*k) → Chain (fun x y => edge v (other x) y = true) l → False

/-- The only input rules for resolution. Clause validity is checked on
the entire subcube using its lower and upper assignments. -/
def test (k w t : Nat) (l : List Nat) : Bool :=
  if t == 0 then
    l.length == 6 && decide (l.map slot).Nodup && l.all (fun x => x < 8+2*k) &&
      forcedTree (lo w) (hi w) l
  else if t == 1 then
    decide ((l.map slot).Perm (List.range (8+k))) && l.all (fun x => x < 8+2*k) &&
      walks (lo w) l
  else if t == 9 then !(hi w 11 && hi w 20)
  else if t == 6 then
    let a := l.headD 0
    a < 2*k && (score (hi w) (off a) == 0)
  else if t == 8 then
    let a := l.headD 0
    let b := l.tail.headD 0
    decide (before k a b) && decide (code (hi w) (off b) < code (lo w) (off a))
  else !decide (seedOK (hi w))

theorem LeBits.nat {a b : Bits} (ab : LeBits a b) (i : Nat) : (a i).toNat ≤ (b i).toNat := by
  cases e : a i
  · exact Nat.zero_le _
  · rw [ab i e]; exact Nat.le_refl _

theorem LeBits.score_le {a b : Bits} (ab : LeBits a b) (i : Nat) : score a i ≤ score b i := by
  unfold score
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ab.nat _) (ab.nat _)) (ab.nat _)) (ab.nat _)

theorem LeBits.code_le {a b : Bits} (ab : LeBits a b) (i : Nat) : code a i ≤ code b i := by
  have u := ab.nat i
  have v := ab.nat (i+1)
  have x := ab.nat (i+2)
  have y := ab.nat (i+3)
  have z := ab.nat (i+4)
  unfold code
  omega

theorem LeBits.base_le {a b : Bits} (ab : LeBits a b) (h : seedOK a) : seedOK b := by
  have k : LeBits (joined a) (joined b) := by
    intro i hit
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hit).imp (ab _) (ab _))
  exact ⟨Nat.le_trans h.1 (ab.score_le _),
    Nat.le_trans h.2.1 (Nat.add_le_add (ab.score_le _) (ab.nat _)),
    Nat.le_trans h.2.2.1 (ab.score_le _),
    Nat.le_trans h.2.2.2.1 (Nat.add_le_add (ab.score_le _) (ab.nat _)),
    Nat.le_trans h.2.2.2.2 (k.score_le _)⟩

theorem LeBits.edge_le {a b : Bits} (ab : LeBits a b) (i j : Nat) :
    edge a i j = true → edge b i j = true := by
  unfold edge upperEdge
  split <;> try exact id
  split
  · split
    · exact ab _
    · split <;> try exact id
      split
      · exact ab _
      · exact id
  · split
    · exact ab _
    · exact id

private theorem len_mono {a b : Bits} (ab : LeBits a b) (i : Nat) (l : List Nat) :
    (l.filter (edge a i)).length ≤ (l.filter (edge b i)).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have e := ab.edge_le i x
    rw [List.filter_cons,List.filter_cons]
    split <;> split <;> simp_all <;> omega

theorem forced_grows {a b v : Bits} (av : LeBits a v) (vb : LeBits v b)
    (l : List Nat) (h : forcedTree a b l = true) : grows v l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [forcedTree,Bool.and_eq_true,beq_iff_eq] at h
      simp only [grows,Bool.and_eq_true,beq_iff_eq]
      exact ⟨Nat.le_antisymm (Nat.le_trans (len_mono vb _ _) (Nat.le_of_eq h.1.2))
        (Nat.le_trans (Nat.le_of_eq h.1.1.symm) (len_mono av _ _)), ih h.2⟩

theorem forced_walk {a v : Bits} (av : LeBits a v)
    (l : List Nat) (h : walks a l = true) : Chain (fun x y => edge v (other x) y = true) l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .one _
    | cons y ys =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (av.edge_le _ _ h1) (ih h2)

theorem Frame.permitted {k : Nat} {v : Bits} (h : Frame k v) : Permitted (test k) v := by
  intro w t l ok matchW
  obtain ⟨a,b⟩ := bounds matchW
  unfold test at ok
  split at ok
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact h.noTree l ok.1.1.1 ok.1.1.2 ok.1.2 (forced_grows a b l ok.2)
  split at ok
  · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact h.noPath l ok.1.1 ok.1.2 (forced_walk a l ok.2)
  split at ok
  · simp [b _ h.first.1,b _ h.first.2] at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have bound := Nat.le_trans (h.hits _ ok.1) (b.score_le _)
    omega
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := Nat.le_trans (a.code_le _) (Nat.le_trans (h.sorted _ _ ok.1) (b.code_le _))
    exact Nat.not_lt_of_ge e ok.2
  · simp [b.base_le h.base] at ok

#print axioms Frame.permitted
end Wow199.Resolution

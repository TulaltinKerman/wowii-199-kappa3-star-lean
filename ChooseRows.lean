import NormalizePackets
namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

variable {m n : Nat} {e : Bool} {p : Nat → Nat} {w t : List Pair}

/-- Every permutation carries a position injection, including repeated values. -/
theorem positions {l r : List Nat} (pr : l.Perm r) :
    ∃ f : Nat → Nat, Function.Injective f ∧
      ∀ i < l.length, f i < r.length ∧ l[i]? = r[f i]? := by
  induction pr with
  | nil => exact ⟨id,fun _ _ h => h,by simp⟩
  | @cons x l r pr ih =>
    obtain ⟨f,inj,h⟩ := ih
    let g := fun i : Nat => if i = 0 then 0 else f (i-1)+1
    refine ⟨g,?_,?_⟩
    · intro i j eq
      cases i <;> cases j <;> simp [g,inj.eq_iff] at eq ⊢
      assumption
    · intro i hi
      cases i with
      | zero => simp [g]
      | succ i =>
        specialize h i (by simpa using hi)
        simpa [g] using h
  | swap x y t =>
    let g := fun i : Nat => if i=0 then 1 else if i=1 then 0 else i
    refine ⟨g,?_,?_⟩
    · intro i j eq
      unfold g at eq; split_ifs at eq <;> omega
    · rintro (_|_|i) hi
      · simp [g]
      · simp [g]
      · simpa [g] using hi
  | trans _ _ ih jh =>
    obtain ⟨f,fi,h⟩ := ih
    obtain ⟨g,gi,z⟩ := jh
    exact ⟨g ∘ f,gi.comp fi,fun i hi => ⟨(z _ (h i hi).1).1,(h i hi).2.trans (z _ (h i hi).1).2⟩⟩

def pickRow (l : List Nat) (t : List Pair) (i : Nat) :=
  if 8+2*i+1 ∈ l then (getPair t i).2 else (getPair t i).1

theorem chosen (l : List Nat) (t : List Pair) :
    Picks t ((List.range t.length).map (pickRow l t)) := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i hi hj
  simp [List.get_eq_getElem,pickRow,getPair,List.getElem?_eq_getElem hi]
  by_cases h : 8 + 2*i + 1 ∈ l <;> simp [h]

theorem valueAt {l : List Nat} (nd : (l.map slot).Nodup) {x : Nat} (hx : x ∈ l)
    (h8 : 8 ≤ x) :
    pickRow l t ((x-8)/2) = endpoint t (x-8) := by
  unfold endpoint pickRow
  by_cases h : (x-8)%2=0
  · have ne : 8 + 2*((x-8)/2)+1 ∉ l := by
      intro hy
      have eq := List.inj_on_of_nodup_map nd hx hy (by unfold slot; split_ifs <;> omega)
      omega
    rw [ite_eq_left h,ite_eq_right ne]
  · rw [ite_eq_right h,ite_eq_left (show 8+2*((x-8)/2)+1 ∈ l by
      rw [show 8+2*((x-8)/2)+1=x by omega]; exact hx)]

theorem pickedBound (c : Candidate m n e w) {ts : List Nat} (h : Picks w ts) :
    ∀ u ∈ ts, u < 256 := by
  have bounds := c.bounded
  clear c
  unfold Picks at h
  induction h with
  | nil => simp
  | @cons a b as bs e _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · have hb := bounds a (by simp)
      rcases e with rfl|rfl
      · exact hb.1
      · exact hb.2
    · exact ih (fun i hi => bounds i (by simp [hi])) u hu

theorem projectedRows (c : Candidate m n e w) (f : relates w t)
    {l : List Nat} (nd : (l.map slot).Nodup) (sub : ∀ x ∈ l, x < 8+2*t.length) :
    ∃ ts : List Nat, Legal (seed m n e ++ ts) ∧ (∀ u ∈ ts, u < 256) ∧
      ∃ g : Nat → Nat, Function.Injective g ∧
        ∀ x ∈ l, 8 ≤ x → g ((x-8)/2) < ts.length ∧
          ts[g ((x-8)/2)]?.getD 0 = endpoint t (x-8) := by
  obtain ⟨ts,picks,perm⟩ := f.picks (chosen l t)
  obtain ⟨g,inj,eq⟩ := positions perm
  refine ⟨ts,c.choices ts picks,pickedBound c picks,g,inj,?_⟩
  intro x hx h8
  have h := sub x hx
  have lt : (x-8)/2 < t.length := by omega
  obtain ⟨j,e⟩ := eq ((x-8)/2) (by simpa using lt)
  refine ⟨j,?_⟩
  rw [←e,List.getElem?_map,List.getElem?_eq_getElem (by simpa using lt)]
  simp only [List.getElem_range,Option.map_some,Option.getD_some]
  exact valueAt nd hx h8

end Wow199.Resolution

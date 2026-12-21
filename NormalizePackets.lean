import MapBits
namespace Wow199.Resolution
open Wow199.Splice Wow199.Zero Wow199.Packets
set_option maxHeartbeats 1200000

variable {m n : Nat} {e : Bool} {p : Nat → Nat} {w t : List Pair}

/-- Keep both positions, even when both rows or two packets are identical. -/
def oriented (p : Nat → Nat) (z : Pair) : Pair :=
  if key p z.1 ≤ key p z.2 then z else z.swap

def same (a b : Pair) : Prop := b = a ∨ b = a.swap
def turns (a b : Piece) : Prop := b = a ∨ b = Wow199.Packets.flip a

theorem choicesBack {u s : List Pair} (f : List.Forall₂ same u s) {l : List Nat}
    (h : Picks s l) : Picks u l := by
  induction f generalizing l with
  | nil => exact h
  | @cons a b as bs e _ ih =>
    obtain ⟨x,t,z,tailH,rfl⟩ := List.forall₂_cons_left_iff.mp h
    refine .cons ?_ (ih tailH)
    rcases e with rfl|rfl
    · exact z
    · exact Or.symm z

theorem composeTurns {u s l : List Piece} (f : List.Forall₂ turns u s)
    (h : List.Forall₂ turns s l) : List.Forall₂ turns u l := by
  induction f generalizing l with
  | nil => exact h
  | @cons a b as bs e _ ih =>
    obtain ⟨x,t,z,tailH,rfl⟩ := List.forall₂_cons_left_iff.mp h
    refine .cons ?_ (ih tailH)
    rcases e with rfl|rfl
    · exact z
    · exact Or.symm z

theorem poolTurns (rows : List Nat) (f : List.Forall₂ same w t) :
    List.Forall₂ turns (pool rows w) (pool rows t) := by
  have tail : List.Forall₂ turns (w.map packet) (t.map packet) := by
    induction f with
    | nil => exact .nil
    | cons e _ ih =>
      refine .cons ?_ ih
      rcases e with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  exact .cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl)
    (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl rfl) tail)))))))

def relates (w t : List Pair) := ∃ z, List.Forall₂ same w z ∧ z.Perm t

theorem relates.order (f : relates w t) {rows : List Nat} (h : HasOrder (pool rows t)) :
    HasOrder (pool rows w) := by
  obtain ⟨z,tz,pt⟩ := f
  obtain ⟨os,us,ho,pu,hu⟩ := h
  have perm : (pool rows z).Perm (pool rows t) := (pt.map packet).append_left _
  obtain ⟨os',ho',po⟩ := List.perm_comp_forall₂ perm ho
  exact ⟨os',us,composeTurns (poolTurns rows tz) ho',pu.trans po.symm,hu⟩

theorem relates.picks (f : relates w t) {ss : List Nat} (h : Picks t ss) :
    ∃ ts, Picks w ts ∧ ss.Perm ts := by
  obtain ⟨z,tz,pt⟩ := f
  obtain ⟨ts,ts',po⟩ := List.perm_comp_forall₂ pt h
  exact ⟨ts,choicesBack tz ts',po.symm⟩

theorem relates.len (f : relates w t) : w.length = t.length := by
  obtain ⟨z,tz,pt⟩ := f
  exact tz.length_eq.trans pt.length_eq

def hit (z : Pair) := (∃ i < 4, z.1.testBit i = true) ∧ (∃ i < 4, z.2.testBit i = true)
theorem relates.hits (f : relates w t) (h : ∀ z ∈ w, hit z) : ∀ z ∈ t, hit z := by
  obtain ⟨z,tz,pt⟩ := f
  suffices ∀ i ∈ z, hit i from fun i hi => this _ (pt.mem_iff.mpr hi)
  clear pt
  induction tz with
  | nil => simp
  | @cons x y as bs e _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · have hx := h x (by simp)
      rcases e with rfl|rfl
      · exact hx
      · exact And.symm hx
    · exact ih (fun a ha => h a (by simp [ha])) i hi

theorem normalize (c : Candidate m n e w) :
    ∃ p t, Leaves p ∧ relates w t ∧
      pack p m n e t 11 = true ∧ pack p m n e t 20 = true ∧
      ∀ i j, before t.length i j → code (pack p m n e t) (off i) ≤ code (pack p m n e t) (off j) := by
  obtain ⟨a,b,h,x,hx,y,hy,ne,ea,eb⟩ := c.exposed
  obtain ⟨p,hp,px,py⟩ := project hx hy ne
  cases w with
  | nil => contradiction
  | cons z w =>
    have he : z=(a,b) := Option.some.inj h
    subst z
    let l := w.map (oriented p)
    let r := fun u v : Pair => decide (key p u.1 ≤ key p v.1)
    let s := l.mergeSort r
    let t := (a,b)::s
    have ps : s.Perm l := List.mergeSort_perm _ _
    have inside : ∀ q ∈ s, key p q.1 ≤ key p q.2 := by
      intro q hq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp (ps.mem_iff.mp hq)
      unfold oriented
      split
      · assumption
      · exact Nat.le_of_not_le (by assumption)
    have asc : s.Pairwise (fun u v => r u v = true) := by
      apply List.pairwise_mergeSort
      · simp only [r,decide_eq_true_eq]
        exact fun a b c ab bc => Nat.le_trans ab bc
      · simp only [r,Bool.or_eq_true,decide_eq_true_eq]
        exact fun a b => Nat.le_total _ _
    refine ⟨p,t,hp,⟨(a,b)::l,.cons (.inl rfl) ?_,ps.symm.cons _⟩,?_,?_,?_⟩
    · apply List.forall₂_map_right_iff.mpr
      apply List.forall₂_same.mpr
      intro u hu
      unfold same oriented
      split <;> simp
    · rw [show 11 = off 0 + 0 by rfl,packEnd _ _ (by decide),px]; exact ea
    · rw [show 20 = off 1 + 1 by rfl,packEnd _ _ (by decide),py]; exact eb
    intro i j bij
    obtain ⟨hi,ei,hj,eq⟩ := bij
    change j < 2*((a,b)::s).length at hj
    rw [List.length_cons] at hj
    let k := i/2-1
    have eqi : i/2 = k+1 := by unfold k; omega
    have hk : k < s.length := by omega
    have ep (d : Nat) (hd : d < s.length) : getPair t (d+1) = s[d] := by
      simp [getPair,t,List.getElem?_eq_getElem hd]
    rw [packKey,packKey,endpoint,endpoint,ite_eq_left ei,eqi,ep k hk]
    rcases eq with rfl|rfl
    · rw [ite_eq_right (by omega),show (i+1)/2=k+1 by omega,ep k hk]
      exact inside _ (List.getElem_mem hk)
    · have hn : k+1 < s.length := by omega
      rw [ite_eq_left (by omega),show (i+2)/2=k+1+1 by omega,ep _ hn]
      exact of_decide_eq_true ((List.pairwise_iff_getElem.mp asc) k (k+1) hk hn (by omega))

theorem allHits (hp : Leaves p) (f : relates w t) (c : Candidate m n e w) :
    ∀ a < 2*t.length, 1 ≤ score (pack p m n e t) (off a) := by
  intro a ha
  apply hitsOf hp
  have lt : a/2 < t.length := by omega
  have ht := f.hits c.touch _ (List.getElem_mem lt)
  unfold endpoint getPair
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  split
  · exact ht.1
  · exact ht.2

end Wow199.Resolution

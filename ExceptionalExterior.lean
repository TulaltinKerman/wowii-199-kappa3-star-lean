import ExteriorPairRules

namespace Wow199.Splice
open Wow199.K14 Wow199.OneRemote Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {c i j s t x y p : V}

/-- A vertex in V₃ missing p forbids all ordinary A, B and C classes,
forces edges to mask 20, and forbids edges to mask 24. -/
theorem exceptional_left_rules (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (xp : B x p = false) (xm : hostMask B x i j s t c = 23)
    {m : Nat} (hm : m ∈ ([3,12,20,24,28] : List Nat)) (ym : hostMask B y i j s t c = m) :
    (m ≠ 3 ∧ m ≠ 12 ∧ m ≠ 28) ∧
    (m = 20 → B x y = true) ∧ (m = 24 → B x y = false) := by
  have ne : x ≠ y := by
    intro e
    subst y
    simp at hm
    omega
  have yp := fixed_types_never_touch hm (by simpa only [ym] using exterior_row sym loop free star pair hy hp)
  have bad {r : Nat} {l : List Nat} (h : m + (if B y x then 128 else 0) = r)
      (cert : Certificate [0,51,23,r] l) : False :=
    exterior_pair_forbidden sym loop free star pair hp hx hy ne (by simp [xm,xp])
      (by simpa [ym,yp] using h) cert
  have ab (e : m = 3) : False := by
    cases h : B y x
    · exact bad (by simp [h,e]) witness_59
    · exact bad (by simp [h,e]) witness_60
  have bb (e : m = 12) : False := by
    cases h : B y x
    · exact bad (by simp [h,e]) witness_61
    · exact bad (by simp [h,e]) witness_62
  have cb (e : m = 28) : False := by
    cases h : B y x
    · exact bad (by simp [h,e]) witness_63
    · exact bad (by simp [h,e]) witness_64
  refine ⟨⟨ab,bb,cb⟩,?_,?_⟩
  · intro e
    rw [sym x y]
    cases h : B y x
    · exact (bad (by simp [h,e]) witness_65).elim
    · rfl
  · intro e
    rw [sym x y]
    cases h : B y x
    · rfl
    · exact (bad (by simp [h,e]) witness_66).elim

theorem swap_star (star : IsStar (EdgeOf B) c [i,j,s,t] 4) :
    IsStar (EdgeOf B) c [i,j,t,s] 4 := by
  have mem (u : V) : u ∈ [i,j,t,s] → u ∈ [i,j,s,t] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro h
    rcases h with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have nd := ((List.Perm.swap t s []).cons j).cons i
  exact ⟨rfl,nd.nodup_iff.mp star.2.1,fun x hx y hy => star.2.2.1 x (mem x hx) y (mem y hy),
    fun x hx => star.2.2.2 x (mem x hx)⟩

theorem frame_perm : List.Perm ([i,j,s,t,c] : List V) [i,j,t,s,c] :=
  ((List.Perm.swap t s [c]).cons j).cons i

theorem remote_perm {f g : List V} (perm : f.Perm g) (u : V) :
    StarRemote B f u ↔ StarRemote B g u := by
  unfold StarRemote
  constructor
  · intro h
    exact ⟨fun m => h.1 (perm.mem_iff.mpr m),fun v e => h.2 v (perm.mem_iff.mpr e)⟩
  · intro h
    exact ⟨fun m => h.1 (perm.mem_iff.mp m),fun v e => h.2 v (perm.mem_iff.mp e)⟩

theorem gateway_perm {f g : List V} (perm : f.Perm g) (u : V) :
    StarGateway B f u ↔ StarGateway B g u := by
  unfold StarGateway Wow199.K14.Boundary
  constructor
  · rintro ⟨h,q,r,e⟩
    exact ⟨fun rr => h ((remote_perm perm u).mpr rr),q,(remote_perm perm q).mp r,e⟩
  · rintro ⟨h,q,r,e⟩
    exact ⟨fun rr => h ((remote_perm perm u).mp rr),q,(remote_perm perm q).mpr r,e⟩

theorem swap_ext (h : PairExterior B [i,j,s,t,c] x) :
    PairExterior B [i,j,t,s,c] x := by
  exact ⟨fun m => h.1 (frame_perm.mem_iff.mpr m),
    fun r => h.2.1 ((remote_perm frame_perm x).mpr r),
    fun g => h.2.2 ((gateway_perm frame_perm x).mpr g)⟩

theorem swap_pair (h : CommonPair B c i j s t) : CommonPair B c i j t s := by
  intro p hp
  obtain ⟨a,b,d,e,f⟩ := h p ((gateway_perm frame_perm p).mpr hp)
  exact ⟨a,b,e,d,f⟩

def swapCode (n : Nat) : Nat := n % 4 +
  (if n.testBit 2 then 8 else 0) + (if n.testBit 3 then 4 else 0) +
  (if n.testBit 4 then 16 else 0)

theorem swap_mask (v : V) :
    hostMask B v i j t s c = swapCode (hostMask B v i j s t c) := by
  unfold hostMask
  cases B v i <;> cases B v j <;> cases B v s <;> cases B v t <;> cases B v c <;> rfl

/-- The mirror statement for V₄. -/
theorem exceptional_right_rules (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (free : SixTreeFree B) (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (pair : CommonPair B c i j s t) (hp : StarGateway B [i,j,s,t,c] p)
    (hx : PairExterior B [i,j,s,t,c] x) (hy : PairExterior B [i,j,s,t,c] y)
    (xp : B x p = false) (xm : hostMask B x i j s t c = 27)
    {m : Nat} (hm : m ∈ ([3,12,20,24,28] : List Nat)) (ym : hostMask B y i j s t c = m) :
    (m ≠ 3 ∧ m ≠ 12 ∧ m ≠ 28) ∧
    (m = 24 → B x y = true) ∧ (m = 20 → B x y = false) := by
  have xm' : hostMask B x i j t s c = 23 := by rw [swap_mask,xm]; rfl
  have ym' : hostMask B y i j t s c = swapCode m := by rw [swap_mask,ym]
  have hm' : swapCode m ∈ ([3,12,20,24,28] : List Nat) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  have out := exceptional_left_rules sym loop free (swap_star star) (swap_pair pair)
    ((gateway_perm frame_perm p).mp hp) (swap_ext hx) (swap_ext hy) xp xm' hm' ym'
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> intro e
  · exact out.1.1 (by rw [e]; rfl)
  · exact out.1.2.1 (by rw [e]; rfl)
  · exact out.1.2.2 (by rw [e]; rfl)
  · exact out.2.1 (by rw [e]; rfl)
  · exact out.2.2 (by rw [e]; rfl)

#print axioms exceptional_left_rules
#print axioms exceptional_right_rules
end Wow199.Splice

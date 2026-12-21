import WideOrder
namespace Wow199.Splice
open Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask Wow199.OneRemote Wow199.Zero
variable {V : Type} {B : V → V → Bool}

def Residue (B : V → V → Bool) (frame : List V) (p r x : V) : Prop :=
  x ∉ frame ∧ ¬ StarRemote B frame x ∧ x ≠ p ∧ x ≠ r

theorem gate_outside {L : List V} {p : V} (hp : StarGateway B L p) : p ∉ L := by
  obtain ⟨q,hq,qp⟩ := hp.2
  intro h
  rw [hq.2 p h] at qp
  contradiction

private theorem fourCount (f : V → Bool) (i j s t : V) :
    ([i,j,s,t].filter f).length =
      (if f i then 1 else 0) + (if f j then 1 else 0) +
      (if f s then 1 else 0) + (if f t then 1 else 0) := by
  cases a : f i <;> cases b : f j <;> cases g : f s <;> cases d : f t <;>
    simp [a,b,g,d]

theorem gate_counts (c i j s t p r : V) :
    ([i,j,s,t].filter (fun x => B x p || B x r)).length =
      leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r) := by
  have bit (k : Nat) (h : k < 5) (g : V) :
      (gatewayMask B c i j s t g).testBit k = B (lab c [c,i,j,s,t] k) g :=
    encodeMask_bit _ k h
  rw [fourCount]
  simp only [leafCount,Nat.testBit_or, bit 1 (by decide),bit 2 (by decide),
    bit 3 (by decide),bit 4 (by decide)]
  rfl

theorem gate_many (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hp : StarGateway B [i,j,s,t,c] p) :
    2 ≤ ([i,j,s,t].filter (fun x => B x p)).length := by
  obtain ⟨q,hq,qp⟩ := hp.2
  have mem : gatewayMask B c i j s t p ∈ masks :=
    (gateway_signature_from_star sym loop free star hp hq qp).1
  have low : 2 ≤ leafCount (gatewayMask B c i j s t p) := by
    generalize gatewayMask B c i j s t p = m at mem ⊢
    simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h := gate_counts (B := B) c i j s t p p
  simp only [Bool.or_self,Nat.or_self] at h
  exact h.symm ▸ low

private theorem twoChoices (a b d e f g : Bool) :
    1 ≤ ([a,b,d].filter id).length →
    1 ≤ ([e,f,g].filter id).length →
    2 ≤ ([a || e,b || f,d || g].filter id).length →
    ((a = true ∧ f = true) ∨ (e = true ∧ b = true)) ∨
    ((a = true ∧ g = true) ∨ (e = true ∧ d = true)) ∨
    ((b = true ∧ g = true) ∨ (f = true ∧ d = true)) := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

private theorem after_loss {L : List V} {x y u v : V} (perm : L.Perm [x,y,u,v])
    (f : V → Bool) {k : Nat} (h : k+1 ≤ (L.filter f).length) :
    k ≤ ([f y,f u,f v].filter id).length := by
  rw [(perm.filter f).length_eq] at h
  have eq : [f y,f u,f v].filter id = ([y,u,v].filter f).map f := by
    cases a : f y <;> cases b : f u <;> cases c : f v <;>
      simp [a,b,c]
  rw [eq,List.length_map]
  rw [List.filter_cons] at h
  split at h
  · rw [List.length_cons] at h; omega
  · omega

theorem wide_link {L : List V} {p r x y u v : V} (perm : L.Perm [x,y,u,v])
    (hp : 2 ≤ (L.filter fun i => B i p).length)
    (hr : 2 ≤ (L.filter fun i => B i r).length)
    (wide : 3 ≤ (L.filter fun i => B i p || B i r).length) :
    GateLink (EdgeOf B) p r y u ∨ GateLink (EdgeOf B) p r y v ∨ GateLink (EdgeOf B) p r u v :=
  twoChoices _ _ _ _ _ _ (after_loss perm _ hp) (after_loss perm _ hr) (after_loss perm _ wide)

private theorem enoughContacts (a b d e f : Bool) (nz : mask5 a b d e f ≠ 0)
    (many : mask5 a b d e f ∉ ([1,2,4,8,16] : List Nat)) :
    1 ≤ ([a,b,d,e].filter id).length ∧ (f = false → 2 ≤ ([a,b,d,e].filter id).length) := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
    revert nz many <;> decide

theorem residue_contacts (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c a b d e p r x : V}
    (star : IsStar (EdgeOf B) c [a,b,d,e] 4)
    (res : Residue B [a,b,d,e,c] p r x) :
    1 ≤ ([a,b,d,e].filter (fun i => B i x)).length ∧
      (B c x = false → 2 ≤ ([a,b,d,e].filter (fun i => B i x)).length) := by
  classical
  have contact : ∃ v ∈ [a,b,d,e,c], B x v = true := by
    by_cases h : ∃ v ∈ [a,b,d,e,c], B x v = true
    · exact h
    · exact False.elim (res.2.1 ⟨res.1,fun v hv => Bool.eq_false_iff.mpr (fun t => h ⟨v,hv,t⟩)⟩)
  let m := hostMask B x a b d e c
  have mb : m < 32 := mask5_bound (B x a) (B x b) (B x d) (B x e) (B x c)
  have st : Realizes (fun u v => B u v = true) stars (lab c [a,b,d,e,c]) :=
    (realizes_star_frame sym loop c [a,b,d,e] star).2.2
  have emb : Realizes (fun u v => B u v = true) (roll [m]) (lab c [a,b,d,e,c,x]) := by
    apply realize_snoc sym loop (by rfl) stars_bounded st res.1
    · intro i hi
      have h := mask5_bits (B x a) (B x b) (B x d) (B x e) (B x c) i hi
      change B x (lab c [a,b,d,e,c] i) = (hostMask B x a b d e c).testBit i
      unfold hostMask
      rw [h]
      have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by change i < 5 at hi; omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> rfl
    · exact Nat.testBit_lt_two_pow mb
  have nz : hostMask B x a b d e c ≠ 0 := by
    obtain ⟨v,hv,h⟩ := contact
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;>
      simp [hostMask,mask5,mask4,h] <;> omega
  have h := enoughContacts (B x a) (B x b) (B x d) (B x e) (B x c) nz
    (nonzero_star_mask_not_singleton free emb)
  have eq : ([a,b,d,e].filter (fun i => B i x)).length =
      ([B a x,B b x,B d x,B e x].filter id).length := by
    rw [fourCount,fourCount]
    rfl
  rw [eq,sym a x,sym b x,sym d x,sym e x,sym c x]
  exact h

#print axioms wide_link
#print axioms residue_contacts
end Wow199.Splice

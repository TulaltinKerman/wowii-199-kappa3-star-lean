import PacketPicks
namespace Wow199.Packets
open Wow199.Splice Wow199.Zero Wow199.OneRemote Wow199.ZeroMask Wow199.ZeroBridge Wow199.K14 Wow199.LocalBits
variable {V : Type} {B : V → V → Bool} {A : List V} {d : V}

private theorem row_app (u v : List Bool) :
    rowOf (u++v) = rowOf u + 2^u.length * rowOf v := by
  induction u with
  | nil => simp [rowOf]
  | cons a u ih =>
    simp only [List.cons_append,rowOf,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,
      Nat.mul_assoc]
    rw [Nat.mul_left_comm (2^u.length) 2 (rowOf v)]
    omega

private theorem extend_row {F : List V} (size : F.length = 5) (x : V) (l : List V) :
    hostRow B (F++l) x = hostRow B F x + 32 * rowOf (l.map (B x)) := by
  unfold hostRow
  rw [List.map_append,row_app,List.length_map,size]

def reorder (m : Nat) : Nat :=
  rowOf [m.testBit 1,m.testBit 2,m.testBit 3,m.testBit 4,m.testBit 0]

private theorem gateway_row (sym : ∀ x y, B x y = B y x)
    (c i j s t p : V) : hostRow B [i,j,s,t,c] p = reorder (gatewayMask B c i j s t p) := by
  have bit (k : Nat) (h : k < 5) :
      (gatewayMask B c i j s t p).testBit k = B (lab c [c,i,j,s,t] k) p :=
    encodeMask_bit _ k h
  simp only [hostRow,List.map_cons,List.map_nil,reorder,bit 1 (by decide),bit 2 (by decide),
    bit 3 (by decide),bit 4 (by decide),bit 0 (by decide)]
  rw [sym p i,sym p j,sym p s,sym p t,sym p c]
  rfl


private theorem remote_row {F : List V} {q : V} (hq : StarRemote B F q) : hostRow B F q = 0 := by
  have h := hq.2
  clear hq
  unfold hostRow
  induction F with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun v hv => h v (by simp [hv]))
    simp [rowOf,e,h x (by simp)]



def seed (m n : Nat) (e : Bool) : List Nat :=
  [0,reorder m + 32,reorder n + 32 + (if e then 64 else 0)]

def anchor (g : List Nat) (i : Nat) : Piece := ⟨i,g[i]?.getD 0,g[i]?.getD 0⟩

def packet (z : Nat × Nat) : Piece := ⟨8,z.1,z.2⟩

def pool (rows : List Nat) (w : List (Nat × Nat)) : List Piece :=
  let h := anchor (roll rows)
  [h 0,h 1,h 2,h 3,h 4,h 6,h 7,⟨5,0,0⟩] ++ w.map packet

def Proxy (d : V) (A : List V) (R : V → Prop) (k : Nat) (w : V) : Prop :=
  w = lab d A k ∨ (k = 5 ∧ R w)

def Spreads (B : V → V → Bool) (d : V) (A : List V) (R : V → Prop) : Prop :=
  ∀ v, ¬ R v → B v (lab d A 5) = true → ∀ w, R w → B v w = true

theorem seed_realized (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    {c i j s t q p r : V} (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (hq : StarRemote B [i,j,s,t,c] q) (pq : B p q = true) (rq : B r q = true)
    (nd : [i,j,s,t,c,q,p,r].Nodup) :
    let rows := seed (gatewayMask B c i j s t p) (gatewayMask B c i j s t r) (B r p)
    Realizes (EdgeOf B) (roll rows) (lab c [i,j,s,t,c,q,p,r]) ∧ RowBounded (roll rows) := by
  have base : Realizes (EdgeOf B) stars (lab c [i,j,s,t,c]) :=
    (realizes_star_frame sym loop c [i,j,s,t] star).2.2
  have em := encodeHost_realizes sym loop [q,p,r] _ _ rfl stars_bounded base nd
  have ap : hostRow B ([i,j,s,t,c]++[q]) p = reorder (gatewayMask B c i j s t p) + 32 := by
    rw [extend_row (by rfl),gateway_row sym]; simp [rowOf,pq]
  have ar : hostRow B ([i,j,s,t,c]++[q]++[p]) r =
      reorder (gatewayMask B c i j s t r) + 32 + (if B r p then 64 else 0) := by
    rw [List.append_assoc,extend_row (by rfl),gateway_row sym]
    cases z : B r p <;> simp [rowOf,rq,z]
  simp only [encodeHost,remote_row hq,ap,ar] at em
  exact ⟨em.1,em.2.1⟩

private theorem endpoint {R : V → Prop} {v : V} {k m : Nat}
    (spread : Spreads B d A R) (out : ¬ R v)
    (pr : k < 8 → Proxy d A R k v)
    (contact : ∀ i, i < 8 → m.testBit i = true → B v (lab d A i) = true) :
    EndOK B (Proxy d A R) k m v := by
  refine ⟨pr,?_⟩
  intro i hi bit w hw
  rcases hw with rfl|⟨rfl,h⟩
  · exact contact i hi bit
  · exact spread v out (contact _ hi bit) w h

private theorem base_model {R : V → Prop} (spread : Spreads B d A R) {g : List Nat}
    (len : g.length = 8) (real : Realizes (EdgeOf B) g (lab d A))
    {k : Nat} {v : V} (hk : k < 8) (eq : v = lab d A k) (out : ¬ R v) :
    Models B (Proxy d A R) (anchor g k) [v] := by
  have h : EndOK B (Proxy d A R) k (g[k]?.getD 0) v := by
    apply endpoint spread out (fun _ => Or.inl eq)
    intro i hi bit
    rw [eq]
    exact (real.edgeIff k i (by omega) (by omega)).mpr bit
  exact ⟨fun x hx => (List.mem_singleton.mp (List.mem_of_head? hx)).symm ▸ h,
    fun x hx => (List.mem_singleton.mp (List.mem_of_getLast? hx)).symm ▸ h⟩

private theorem clique_model {R : V → Prop} {Q : List V} (sub : ∀ v ∈ Q, R v) :
    Models B (Proxy d A R) ⟨5,0,0⟩ Q := by
  have h (v : V) (hv : v ∈ Q) : EndOK B (Proxy d A R) 5 0 v := by
    exact ⟨fun _ => Or.inr ⟨rfl,sub v hv⟩,fun i _ hit => by simp at hit⟩
  exact ⟨fun x hx => h x (List.mem_of_head? hx),fun x hx => h x (List.mem_of_getLast? hx)⟩

theorem pack_models {R : V → Prop} {ps : List (List V)} (spread : Spreads B d A R)
    (len : A.length = 8) (out : ∀ p ∈ ps, ∀ x ∈ p, ¬ R x) :
    List.Forall₂ (Models B (Proxy d A R)) ((ps.map (labels B d A)).map packet) ps := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_left_iff,List.forall₂_same]
  intro p hp
  have h (v : V) (hv : v ∈ p) : EndOK B (Proxy d A R) 8 (hostRow B A v) v := by
    apply endpoint spread (out p hp v hv) (by omega)
    intro i hi bit
    exact (hostRow_testBit B A v d (by omega : i < A.length)).symm.trans bit
  constructor
  · intro x hx
    have e : p.headD d = x := by cases p <;> simp_all only [List.head?_nil, List.head?_cons,
      reduceCtorEq,Option.some.injEq,List.headD]
    change EndOK _ _ 8 (hostRow B A (p.headD d)) x
    rw [e]
    exact h x (List.mem_of_head? hx)
  · intro x hx
    change EndOK _ _ 8 (hostRow B A (p.getLast?.getD d)) x
    rw [hx]
    exact h x (List.mem_of_getLast? hx)

theorem pool_models {R : V → Prop} {ps : List (List V)} {Q : List V} {g : List Nat}
    {c i j s t p q r : V} (spread : Spreads B c [i,j,s,t,c,q,p,r] R)
    (len : (roll g).length = 8)
    (real : Realizes (EdgeOf B) (roll g) (lab c [i,j,s,t,c,q,p,r]))
    (ext : ∀ w ∈ [i,j,s,t,c], ¬ R w) (hp : ¬ R p) (hr : ¬ R r) (sub : ∀ v ∈ Q, R v)
    (out : ∀ P ∈ ps, ∀ x ∈ P, ¬ R x) :
    List.Forall₂ (Models B (Proxy c [i,j,s,t,c,q,p,r] R))
      (pool g (ps.map (labels B c [i,j,s,t,c,q,p,r])))
      ([i]::[j]::[s]::[t]::[c]::[p]::[r]::Q::ps) := by
  exact .cons (base_model spread len real (k := 0) (by decide) rfl (ext i (by simp)))
    (.cons (base_model spread len real (k := 1) (by decide) rfl (ext j (by simp)))
    (.cons (base_model spread len real (k := 2) (by decide) rfl (ext s (by simp)))
    (.cons (base_model spread len real (k := 3) (by decide) rfl (ext t (by simp)))
    (.cons (base_model spread len real (k := 4) (by decide) rfl (ext c (by simp)))
    (.cons (base_model spread len real (k := 6) (by decide) rfl hp)
    (.cons (base_model spread len real (k := 7) (by decide) rfl hr)
    (.cons (clique_model sub) (pack_models spread rfl out))))))))

#print axioms seed_realized
#print axioms pool_models
end Wow199.Packets

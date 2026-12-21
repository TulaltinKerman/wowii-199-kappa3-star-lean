import WideTraps
import HostInducedEncoding
namespace Wow199.Splice
open Wow199.Zero Wow199.ZeroMask Wow199.ZeroBridge Wow199.K14 Wow199.LocalBits
variable {V : Type} {B : V → V → Bool}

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

private def reorder (m : Nat) : Nat :=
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

private theorem gateRow_mem {m : Nat} (h : m ∈ masks) : reorder m ∈ gateRows := by
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem same_forbidden {a m n : Nat} (ha : a ∈ pairs) (hm : m ∈ masks) (hn : n ∈ masks)
    (wide : 3 ≤ leafCount (m ||| n)) (ra : reorder m = reorder n)
    (small : reorder m = a+16 ∨ reorder m = 31-a) : False := by
  have check : pairs.all (fun i => masks.all (fun x => masks.all (fun y =>
      (decide (3 ≤ leafCount (x ||| y)) && (reorder x == reorder y) &&
        ((reorder x == i+16) || (reorder x == 31-i))) == false))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check a ha) m hm) n hn
  rcases small with e|e <;> simp [wide,←ra,e] at h

private theorem remote_row {F : List V} {q : V} (hq : StarRemote B F q) : hostRow B F q = 0 := by
  have h := hq.2
  clear hq
  unfold hostRow
  induction F with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun v hv => h v (by simp [hv]))
    simp [rowOf,e,h x (by simp)]

private theorem no_gate_pair {F : List V} {x q : V}
    (legal : ∀ w, StarGateway B F w → hostRow B F w ∈ gateRows)
    (hq : StarRemote B F q) (nx : ¬ StarRemote B F x)
    (pair : hostRow B F x ∈ pairs) : B q x = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have h := legal x ⟨nx,q,hq,e⟩
  generalize hostRow B F x = a at h pair
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at pair
  rcases pair with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

private theorem force_one {F : List V} {d q x y p : V} {a : Nat}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    (base : Realizes (EdgeOf B) stars (lab d F)) (n : F.length = 5)
    (nd : (F++[x,y,q,p]).Nodup) (hq : StarRemote B F q)
    (xy : B y x = false) (qx : B q x = false) (qy : B q y = false) (pq : B p q = true)
    (ha : a ∈ pairs) (rx : hostRow B F x = a) (ry : hostRow B F y = 15-a)
    (hp : hostRow B F p ∈ gateRows) :
    hostRow B F p = a+16 ∨ hostRow B F p = 31-a := by
  let e := rowOf [B p x,B p y]
  have h := (encodeHost_realizes sym loop _ F stars n stars_bounded base nd).1
  have ry' : hostRow B (F++[x]) y = 15-a := by rw [extend_row n,ry]; simp [xy,rowOf]
  have rq : hostRow B (F++[x]++[y]) q = 0 := by
    rw [List.append_assoc,extend_row n,remote_row hq]
    simp [qx,qy,rowOf]
  have rp : hostRow B (F++[x]++[y]++[q]) p = hostRow B F p + 128 + 32*e := by
    rw [List.append_assoc,List.append_assoc,extend_row n]
    cases a1 : B p x <;> cases a2 : B p y <;> simp [e,pq,a1,a2,rowOf] <;> omega
  simp only [encodeHost,rx,ry',rq,rp] at h
  exact forced_gate_row free ha hp (show e < 4 from rowOf_bound _) h

private theorem force_both {F : List V} {d q p r : V} {a : Nat}
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    (base : Realizes (EdgeOf B) stars (lab d F)) (n : F.length = 5)
    (nd : (F++[q,p,r]).Nodup) (hq : StarRemote B F q)
    (pq : B p q = true) (rq : B r q = true) (ha : a ∈ pairs)
    (hp : hostRow B F p = a+16) (hr : hostRow B F r = 31-a) : False := by
  have h := (encodeHost_realizes sym loop _ F stars n stars_bounded base nd).1
  have rp : hostRow B (F++[q]) p = a+48 := by
    rw [extend_row n,hp]; simp [rowOf,pq]
  let e := rowOf [B r p]
  have rr : hostRow B (F++[q]++[p]) r = 63-a+64*e := by
    rw [List.append_assoc,extend_row n,hr]
    have al : a ≤ 15 := by simp [pairs] at ha; omega
    cases a1 : B r p <;> simp [e,rq,a1,rowOf] <;> omega
  simp only [encodeHost,remote_row hq,rp,rr] at h
  exact shared_pairs_impossible free ha (show e < 2 from rowOf_bound _) h

theorem wide_no_complement (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    {x y : V} {a : Nat} (hx : Residue B [i,j,s,t,c] p r x)
    (hy : Residue B [i,j,s,t,c] p r y) (xy : B y x = false)
    (ha : a ∈ pairs) (ax : hostRow B [i,j,s,t,c] x = a)
    (ay : hostRow B [i,j,s,t,c] y = 15-a) : False := by
  let F := [i,j,s,t,c]
  have ndF : F.Nodup := (realizes_star_frame sym loop c [i,j,s,t] star).2.1
  have base : Realizes (EdgeOf B) stars (lab c F) := (realizes_star_frame sym loop c [i,j,s,t] star).2.2
  obtain ⟨q,hq,qp⟩ := hp.2
  obtain ⟨v,hv,vr⟩ := hr.2
  have pq := (sym p q).trans qp
  have rq := ((gateway_signature_from_star sym loop free star hr hv vr).2.1 q hq).mpr (one v hv q hq)
  have sig (w : V) (hw : StarGateway B F w) : gatewayMask B c i j s t w ∈ masks := by
    obtain ⟨u,hu,uw⟩ := hw.2
    exact (gateway_signature_from_star sym loop free star hw hu uw).1
  have legal (w : V) (hw : StarGateway B F w) : hostRow B F w ∈ gateRows := by
    rw [show F = [i,j,s,t,c] by rfl,gateway_row sym]
    exact gateRow_mem (sig w hw)
  have qx := no_gate_pair legal hq hx.2.1 (ax.symm ▸ ha)
  have h15 : 15-a ∈ pairs := by
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have qy := no_gate_pair legal hq hy.2.1 (ay.symm ▸ h15)
  have xq : x ≠ q := fun e => hx.2.1 (e.symm ▸ hq)
  have yq : y ≠ q := fun e => hy.2.1 (e.symm ▸ hq)
  have diff : x ≠ y := by
    intro e
    subst y
    rw [ax] at ay
    omega
  have force (w : V) (hw : StarGateway B F w) (xw : x ≠ w) (yw : y ≠ w)
      (wq : B w q = true) : hostRow B F w = a+16 ∨ hostRow B F w = 31-a := by
    have qw : q ≠ w := fun e => hw.1 (e ▸ hq)
    have nd : (F++[x,y,q,w]).Nodup := by
      refine List.nodup_append.mpr ⟨ndF,by simp [diff,xq,yq,xw,yw,qw],?_⟩
      intro z hz b hb eq
      subst b
      simp at hb
      rcases hb with rfl|rfl|rfl|rfl
      · exact hx.1 hz
      · exact hy.1 hz
      · exact hq.1 hz
      · exact gate_outside hw hz
    exact force_one sym loop free base rfl nd hq xy qx qy wq ha ax ay (legal w hw)
  have fp := force p hp hx.2.2.1 hy.2.2.1 pq
  have fr := force r hr hx.2.2.2 hy.2.2.2 rq
  have different : hostRow B F p ≠ hostRow B F r := by
    intro eq
    unfold F at eq fp
    rw [gateway_row sym,gateway_row sym] at eq
    rw [gateway_row sym] at fp
    exact same_forbidden ha (sig p hp) (sig r hr) wide eq fp
  have both (u v : V) (hu : StarGateway B F u) (hv : StarGateway B F v)
      (uv : u ≠ v) (uq : B u q = true) (vq : B v q = true)
      (au : hostRow B F u = a+16) (av : hostRow B F v = 31-a) : False := by
    have qu : q ≠ u := fun e => hu.1 (e ▸ hq)
    have qv : q ≠ v := fun e => hv.1 (e ▸ hq)
    have nd : (F++[q,u,v]).Nodup := by
      refine List.nodup_append.mpr ⟨ndF,by simp [qu,qv,uv],?_⟩
      intro z hz b hb eq
      subst b
      simp at hb
      rcases hb with rfl|rfl|rfl
      · exact hq.1 hz
      · exact gate_outside hu hz
      · exact gate_outside hv hz
    exact force_both sym loop free base rfl nd hq uq vq ha au av
  rcases fp with f|f <;> rcases fr with g|g
  · exact different (f.trans g.symm)
  · exact both p r hp hr ne pq rq f g
  · exact both r p hr hp ne.symm rq pq g f
  · exact different (f.trans g.symm)

#print axioms wide_no_complement
end Wow199.Splice

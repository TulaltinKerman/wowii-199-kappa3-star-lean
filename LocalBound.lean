import VisibleCover
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {D X : V → Prop}
set_option maxHeartbeats 1200000

open Wow199.Zero Wow199.LocalBits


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

theorem localExclude (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    {x y : V} {a : Nat} (hx : Residue B [i,j,s,t,c] p r x)
    (hy : Residue B [i,j,s,t,c] p r y) (xy : B y x = false)
    (ha : a ∈ pairs) (ax : hostRow B [i,j,s,t,c] x = a)
    (ay : hostRow B [i,j,s,t,c] y = 15-a) : False := by
  let F := [i,j,s,t,c]
  have ndF : F.Nodup := (realizes_star_frame sym loop c [i,j,s,t] star).2.1
  have base : Realizes (EdgeOf B) stars (lab c F) := (realizes_star_frame sym loop c [i,j,s,t] star).2.2
  have pq := (sym p q).trans qp
  have rq := (sym r q).trans qr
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



private def hasOpposite (w : List Nat) : Bool :=
  pairs.any fun a => w.contains a && w.contains (15-a)

private theorem neg_length {D : List Nat} (cap k : Nat)
    (mask : ∀ a ∈ D, a ∈ negativeMasks)
    (pair : D.Pairwise fun a b => compatible a b = true)
    (deg : ∀ i ∈ leaves, degree D i ≤ cap)
    (no : ∀ a ∈ pairs, a ∈ D → 15-a ∈ D → False)
    (ck : (gen cap k).all hasOpposite = true) : D.length < k := by
  apply Classical.byContradiction
  intro h
  let W := D.take k
  have sub : W.Sublist D := List.take_sublist k D
  have hw : W.length = k := by simp [W]; omega
  have valid := accepted cap W (fun a ha => mask a (sub.subset ha)) (pair.sublist sub)
    (fun i hi => Nat.le_trans (sub.filter (fun a => a.testBit i)).length_le (deg i hi))
  rw [hw] at valid
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp ck W valid)
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp hit
  exact no a ha (sub.subset (List.contains_iff_mem.mp m)) (sub.subset (List.contains_iff_mem.mp n))

private theorem neg_sum {D : List Nat} {b : Nat} (hb : b ≤ 4)
    (mask : ∀ a ∈ D, a ∈ negativeMasks)
    (pair : D.Pairwise fun a c => compatible a c = true)
    (deg : ∀ i ∈ leaves, degree D i ≤ 3 ∧ 2 * degree D i + b ≤ 7)
    (no : ∀ a ∈ pairs, a ∈ D → 15-a ∈ D → False) :
    D.length + b ≤ 5 := by
  by_cases h : b ≤ 1
  · have n := neg_length 3 5 mask pair (fun i hi => (deg i hi).1) no
      (by rw [few_negatives_table]; rfl)
    omega
  by_cases k : b ≤ 3
  · have n := neg_length 2 3 mask pair (fun i hi => by have d := (deg i hi).2; omega) no
      (by decide +kernel)
    omega
  have n := neg_length 1 2 mask pair (fun i hi => by have d := (deg i hi).2; omega) no
    (by decide +kernel)
  omega

private theorem near_cap (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (x : V) {W : List V} (nd : W.Nodup) (ind : Independent (EdgeOf B) W) :
    (W.filter (B x)).length ≤ 4 := by
  have s : (W.filter (B x)).Sublist W := List.filter_sublist
  exact neighborhood_of_no_six free sym loop x _ (nd.sublist s)
    ((nd.sublist s).imp_of_mem (fun ha hb _ => ind _ (s.subset ha) _ (s.subset hb)))
    (fun _ h => (List.mem_filter.mp h).2)

private theorem degrees_host (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {P D : List V} {c v : V}
    (nd : (P++D).Nodup) (ind : Independent (EdgeOf B) (P++D))
    (cv : B c v = true) (near : ∀ w ∈ P, B c w = true)
    (far : ∀ w ∈ D, B c w = false) (out : c ∉ P++D) (bp : P.length ≤ 4) :
    (D.filter (B v)).length ≤ 3 ∧ 2 * (D.filter (B v)).length + P.length ≤ 7 := by
  have lo := near_cap sym loop free v nd ind
  rw [List.filter_append,List.length_append] at lo
  have dc : D ⊆ P++D := fun _ h => List.mem_append_right _ h
  have ext : (c::D).Nodup := List.nodup_cons.mpr
    ⟨fun h => out (dc h),(List.nodup_append.mp nd).2.1⟩
  have exi : Independent (EdgeOf B) (c::D) := by
    intro x hx0 y hy0 e
    rcases List.mem_cons.mp hx0 with rfl|hx <;> rcases List.mem_cons.mp hy0 with rfl|hy
    · exact Bool.eq_false_iff.mp (loop _) e
    · exact Bool.eq_false_iff.mp (far _ hy) e
    · exact Bool.eq_false_iff.mp (far _ hx) ((sym _ _).trans e)
    · exact ind _ (dc hx) _ (dc hy) e
  have bound := near_cap sym loop free v ext exi
  rw [List.filter_cons,ite_eq_left ((sym v c).trans cv),List.length_cons] at bound
  by_cases h : 0 < (D.filter (B v)).length
  · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp h
    have os := opposite_pendant_count free sym loop c v cv P D nd
      (fun a ha b hb => Bool.eq_false_iff.mpr (ind a ha b hb)) out near far
      ⟨x,List.mem_filter.mp hx⟩
    omega
  · omega

theorem localAlpha (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    {W : List V} (nd : W.Nodup) (ind : Independent (EdgeOf B) W)
    (sub : ∀ x ∈ W, Residue B [i,j,s,t,c] p r x) : W.length ≤ 5 := by
  let F := [i,j,s,t,c]
  let m := hostRow B F
  let P := W.filter (B c)
  let D := W.filter (fun x => ! B c x)
  have perm : (P++D).Perm W := List.filter_append_perm _ _
  have di : D.Sublist W := List.filter_sublist
  have dnd := nd.sublist di
  have out (x : V) (hx : x ∈ D) := sub x (di.subset hx)
  have near (x : V) (hx : x ∈ P) : B c x = true := (List.mem_filter.mp hx).2
  have far (x : V) (hx : x ∈ D) : B c x = false := by simpa using (List.mem_filter.mp hx).2
  have bp : P.length ≤ 4 := near_cap sym loop free c nd ind
  have base : Realizes (EdgeOf B) stars (lab c F) :=
    (realizes_star_frame sym loop c [i,j,s,t] star).2.2
  have ndF : F.Nodup := (realizes_star_frame sym loop c [i,j,s,t] star).2.1
  have real (U : List V) (nu : U.Nodup) (su : U ⊆ D) :
      Realizes (EdgeOf B) (roll (U.map m)) (lab c (F++U)) := by
    refine append_codes_realized sym loop m rfl base ?_ ?_ ?_ ?_
    · exact List.nodup_append.mpr ⟨ndF,nu,fun x hx y hy eq => (out y (su hy)).1 (eq ▸ hx)⟩
    · exact fun x hx y hy => Bool.eq_false_iff.mpr
        (ind x (di.subset (su hx)) y (di.subset (su hy)))
    · intro x _
      have e := rowOf_bound (F.map (B x))
      rw [List.length_map] at e
      exact e
    · exact fun x _ _ h => (hostRow_testBit B F x c h).symm
  have mask (x : V) (hx : x ∈ D) : m x ∈ negativeMasks := by
    have bound : m x < 16 := by
      change rowOf [B x i,B x j,B x s,B x t,B x c] < 16
      rw [sym x c, far x hx]
      have h : rowOf [B x i,B x j,B x s,B x t] < 16 := rowOf_bound _
      simpa [rowOf] using h
    have pos : m x ≠ 0 := by
      intro h
      apply (out _ hx).2.1
      refine ⟨(out _ hx).1,?_⟩
      intro w hw
      obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hw
      have e : (m x).testBit k = B x w :=
        (hostRow_testBit B F x c hk).trans (by simp [lab,F,List.getElem?_eq_getElem hk,eq])
      simpa [h] using e.symm
    exact negative_mask_of_realization bound pos free (real [x] (by simp) (by simpa using hx))
  have cmp : (D.map m).Pairwise (fun a b => compatible a b = true) := by
    rw [List.pairwise_map]
    apply dnd.imp_of_mem
    intro x y hx hy nxy
    exact compatible_of_realization (mask x hx) (mask y hy) free
      (real [x,y] (by simp [nxy]) (by simp [hx,hy]))
  have nm (a : Nat) (ha : a ∈ D.map m) : a ∈ negativeMasks := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact mask x hx
  have nop (a : Nat) (ha : a ∈ pairs) (u : a ∈ D.map m) (v : 15-a ∈ D.map m) : False := by
    obtain ⟨x,hx,ax⟩ := List.mem_map.mp u
    obtain ⟨y,hy,ay⟩ := List.mem_map.mp v
    exact localExclude sym loop free star hq qp qr hp hr ne wide (out x hx) (out y hy)
      (Bool.eq_false_iff.mpr (ind y (di.subset hy) x (di.subset hx))) ha ax ay
  have deg (k : Nat) (hk : k ∈ leaves) :
      degree (D.map m) k ≤ 3 ∧ 2 * degree (D.map m) k + P.length ≤ 7 := by
    have k4 : k < 4 := by simp [leaves] at hk; omega
    have ks : k < F.length := by change k < 5; omega
    let v := lab c F k
    have ev : v ∈ [i,j,s,t] := by
      have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h with rfl|rfl|rfl|rfl <;> simp [v,lab,F]
    have he (x : V) : (m x).testBit k = B v x := (hostRow_testBit B F x c ks).trans (sym x v)
    rw [mask_degree_eq D m k (B v) he]
    exact degrees_host sym loop free (perm.nodup_iff.mpr nd)
      (independent_mono ind perm.subset) (star.2.2.2 v ev) near far
      (fun hc => (sub c (perm.subset hc)).1 (by simp)) bp
  have bound := neg_sum bp nm cmp deg nop
  rw [List.length_map] at bound
  have size := perm.length_eq
  rw [List.length_append] at size
  omega

theorem localBound [DecidableEq V] (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    {q : V} (hq : StarRemote B [i,j,s,t,c] q) (qp : B q p = true) (qr : B q r = true)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    {ps : List (List V)} (m : Best (EdgeOf B) X (Residue B [i,j,s,t,c] p r) ps) :
    ps.length ≤ 5 := by
  have es : ∀ {x y : V}, EdgeOf B x y → EdgeOf B y x := fun {x y} e => (sym y x).trans e
  obtain ⟨nd,ind⟩ := bestHeads es m c
  have bound := localAlpha sym loop free star hq qp qr hp hr ne wide nd
    (independent_of_pairwise sym loop ind) (by
      intro x hx
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hx
      refine m.2.1 _ hA _ (.inl ?_)
      cases A with
      | nil => exact False.elim (m.1.nonempty [] hA rfl)
      | cons a tail => rfl)
  simpa using bound


#print axioms localBound
end Wow199.Multi

import WideExclusion
import LongestIndependent
import DominatingStarHostPartition
namespace Wow199.Splice
open Wow199.Zero Wow199.ZeroMask Wow199.ZeroBridge Wow199.K14 Wow199.LocalBits
variable {V : Type} {B : V → V → Bool}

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

theorem wide_independence (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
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
    exact wide_no_complement sym loop free star one hp hr ne wide (out x hx) (out y hy)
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

theorem wide_size [DecidableEq V] (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {c i j s t p r : V}
    (star : IsStar (EdgeOf B) c [i,j,s,t] 4)
    (one : ∀ u, StarRemote B [i,j,s,t,c] u → ∀ v, StarRemote B [i,j,s,t,c] v →
      RestrictedReach B (StarRemote B [i,j,s,t,c]) u v)
    (hp : StarGateway B [i,j,s,t,c] p) (hr : StarGateway B [i,j,s,t,c] r) (ne : p ≠ r)
    (wide : 3 ≤ leafCount (gatewayMask B c i j s t p ||| gatewayMask B c i j s t r))
    {ps : List (List V)} (m : MinimumCover (EdgeOf B) (Residue B [i,j,s,t,c] p r) ps) :
    ps.length ≤ 5 := by
  have es : ∀ {x y : V}, EdgeOf B x y → EdgeOf B y x := fun {x y} e => (sym y x).trans e
  obtain ⟨nd,ind⟩ := minimum_cover_heads_independent es m c
  have bound := wide_independence sym loop free star one hp hr ne wide nd
    (independent_of_pairwise sym loop ind) (by
      intro x hx
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hx
      apply (m.1.spans _).mp
      refine List.mem_flatten.mpr ⟨A,hA,?_⟩
      cases A with
      | nil => exact False.elim (m.1.nonempty [] hA rfl)
      | cons a tail => simp [List.headD])
  simpa using bound

#print axioms wide_size
#print axioms wide_independence
end Wow199.Splice

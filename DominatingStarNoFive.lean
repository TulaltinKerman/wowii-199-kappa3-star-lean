import DominatingStarExtract
import DominatingStarHostPartition
import DominatingStarNegWitness
import DominatingStarObstruction

namespace Wow199.ZeroMask
open Wow199.Zero Wow199.ZeroBridge Wow199.K14
variable {V : Type}

theorem no_independent_five_of_dominating_star [DecidableEq V]
    {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (dom : ∀ c l, IsStar (fun x y => B x y = true) c l 4 →
      Dominates (fun x y => B x y = true) c l)
    (S : List V) (d : V) (hs : S.length = 5) (hsnd : S.Nodup)
    (base : Realizes (fun x y => B x y = true) stars (lab d S))
    (W : List V) (hw : W.length = 5) (hnd : W.Nodup)
    (hind : Independent (fun x y => B x y = true) W) : False := by
  let c := lab d S 4
  let L := S.take 4
  let P := positives B c W
  let D := negatives B c W
  let m := lc B d S
  let r := sc B d S
  have spoke (i : Nat) (hi : i < 4) : B c (lab d S i) = true := by
    apply (base.edgeIff 4 i (by decide) (by simpa [stars] using (show i < 5 by omega))).mpr
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide
  have memS (v : V) (hv : v ∈ S) : ∃ i < 5, lab d S i = v := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
    refine ⟨i,by omega,?_⟩
    simpa [lab,List.getElem?_eq_getElem hi] using he
  have memL (v : V) (hv : v ∈ L) : ∃ i < 4, lab d S i = v := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
    have h4 : L.length = 4 := by simp [L,hs]
    have hi4 : i < 4 := by omega
    have hiS : i < S.length := by omega
    refine ⟨i,hi4,?_⟩
    simpa [L,lab,List.getElem?_eq_getElem hiS] using he
  have star : IsStar (fun x y => B x y = true) c L 4 := by
    refine ⟨by simp [L,hs],hsnd.sublist (List.take_sublist 4 S),?_,?_⟩
    · intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := memL x hx
      obtain ⟨j,hj,rfl⟩ := memL y hy
      intro e
      have eA := (base.edgeIff i j (by simpa [stars] using (show i < 5 by omega))
        (by simpa [stars] using (show j < 5 by omega))).mp e
      have ci : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      have cj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases ci with rfl | rfl | rfl | rfl <;> rcases cj with rfl | rfl | rfl | rfl <;>
        contradiction
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := memL x hx
      exact spoke i hi
  have hPerm : (P++D).Perm (W.erase c) := List.filter_append_perm _ _
  have hsub (x : V) (hx : x ∈ P++D) : x ∈ W := List.mem_of_mem_erase (hPerm.mem_iff.mp hx)
  have inP (x : V) (hx : x ∈ P) : x ∈ W ∧ B c x = true :=
    ⟨hsub x (List.mem_append_left _ hx),(List.mem_filter.mp hx).2⟩
  have inD (x : V) (hx : x ∈ D) : x ∈ W ∧ B c x = false ∧ x ≠ c := by
    have hh := List.mem_filter.mp hx
    exact ⟨List.mem_of_mem_erase hh.1, by simpa using hh.2, (hnd.mem_erase_iff.mp hh.1).1⟩
  have pd (x y : V) (hx : x ∈ P) (hy : y ∈ D) : x ≠ y := by
    intro e; subst y
    have h1 := (inP x hx).2
    have h2 := (inD x hy).2.1
    simp [h2] at h1
  have dNotS (x : V) (hx : x ∈ D) : x ∉ S := by
    intro hxS
    obtain ⟨i,hi,he⟩ := memS x hxS
    by_cases hi4 : i < 4
    · have h := spoke i hi4
      rw [he,(inD x hx).2.1] at h
      contradiction
    · have h : i = 4 := by omega
      exact (inD x hx).2.2 ((h ▸ he).symm)
  have rowD (x : V) (hx : x ∈ D) : r x = m x := by
    have n := (inD x hx).2.1
    rw [sym c x] at n
    simp [r,sc,mask5,m,lc,c,n]
  have rowP (x : V) (hx : x ∈ P) : r x = 16+m x := by
    have n := (inP x hx).2
    rw [sym c x] at n
    simp [r,sc,mask5,m,lc,c,n,Nat.add_comm]
  have realize (xs : List V) (n : xs.Nodup) (hm : xs ⊆ W)
      (disj : ∀ x ∈ xs, x ∉ S) :
      Realizes (fun x y => B x y = true) (roll (xs.map r)) (lab d (S++xs)) := by
    refine append_codes_realized sym loop r hs base
      (List.nodup_append.mpr ⟨hsnd,n,fun x hx y hy e => disj y hy (e ▸ hx)⟩)
      (fun x hx y hy => Bool.eq_false_iff.mpr (hind x (hm hx) y (hm hy)))
      (fun x _ => mask5_bound _ _ _ _ _) ?_
    intro x hx i hi
    exact (sc_bit B d S x i hi).symm
  have negMask (x : V) (hx : x ∈ D) : m x ∈ negativeMasks := by
    have ha : m x < 16 := mask4_bound _ _ _ _
    have hno : m x ≠ 0 := by
      intro h
      have hmiss (i : Nat) (hi : i < 4) : B x (lab d S i) = false := by
        rw [←lc_bit B d S x i hi]
        change (m x).testBit i = false
        simp [h]
      rcases dom c L star x with e | e | e | ⟨y,hy,he⟩
      · exact (inD x hx).2.2 e
      · exact dNotS x hx ((List.take_sublist 4 S).subset e)
      · have no := (inD x hx).2.1
        simp [no] at e
      · obtain ⟨j,hj,he'⟩ := memL y hy
        change B y x = true at he
        rw [sym y x, ←he', hmiss j hj] at he
        contradiction
    apply negative_mask_of_realization ha hno free
    have h := realize [x] (by simp) (by simpa using (inD x hx).1) (by simpa using dNotS x hx)
    simpa [rowD x hx] using h
  have negCompat (x y : V) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
      compatible (m x) (m y) = true := by
    apply compatible_of_realization (negMask x hx) (negMask y hy) free
    have hxW := (inD x hx).1
    have hyW := (inD y hy).1
    have hxS := dNotS x hx
    have hyS := dNotS y hy
    have hh := realize [x,y] (by simp [ne]) (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl <;> assumption) (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl <;> assumption)
    simpa [rowD x hx,rowD y hy] using hh
  have negNod : D.Nodup := (List.nodup_append.mp (hPerm.nodup_iff.mpr (hnd.sublist List.erase_sublist))).2.1
  have posNod : P.Nodup := (List.nodup_append.mp (hPerm.nodup_iff.mpr (hnd.sublist List.erase_sublist))).1
  have hM : ∀ a ∈ D.map m, a ∈ negativeMasks := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact negMask v hv
  have hC : (D.map m).Pairwise (fun a b => compatible a b = true) := by
    rw [List.pairwise_map]
    exact negNod.imp_of_mem (fun hx hy he => negCompat _ _ hx hy he)
  have cnt : Counts (decide (c ∈ W)) (D.map m) (P.map m) :=
    counts_of_partition free sym loop dom W hw hnd hind c (lab d S) m
      (by
        intro i hi
        have hh : i < 4 := by simp [leaves] at hi; omega
        exact spoke i hh)
      (by
        intro i hi x
        have hh : i < 4 := by simp [leaves] at hi; omega
        exact (lc_bit B d S x i hh).trans (sym _ _))
  obtain ⟨a,ha,had,hbd⟩ := complementary_in_negative cnt hM hC
  obtain ⟨u,hu,hau⟩ := List.mem_map.mp had
  obtain ⟨v,hv,hbv⟩ := List.mem_map.mp hbd
  have pNotS (p : V) (hp : p ∈ P) : p ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := memS p h
    by_cases hi4 : i < 4
    · rcases complementary_hit a ha i hi4 with hit | hit
      · have hit' := (lc_bit B d S u i hi4)
        change (m u).testBit i = _ at hit'
        rw [hau,he,hit] at hit'
        exact hind u (inD u hu).1 p (inP p hp).1 hit'.symm
      · have hit' := (lc_bit B d S v i hi4)
        change (m v).testBit i = _ at hit'
        rw [hbv,he,hit] at hit'
        exact hind v (inD v hv).1 p (inP p hp).1 hit'.symm
    · have hi' : i=4 := by omega
      have hc := hi' ▸ he
      change c = p at hc
      have h := (inP p hp).2
      rw [←hc,loop] at h
      contradiction
  have realize3 (x y z : V) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
      (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
      (sx : x ∉ S) (sy : y ∉ S) (sz : z ∉ S) :
      Realizes (fun x y => B x y = true) (roll [r x,r y,r z]) (lab d (S++[x,y,z])) := by
    apply realize [x,y,z] (by simp [nxy,nxz,nyz])
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
  have emb : PositiveEmbeddings B (D.map m) (P.map m) := by
    constructor
    · intro p hp
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      exact mask4_bound _ _ _ _
    · intro e ep ed fd p hp
      obtain ⟨x,hx,hxx⟩ := List.mem_map.mp ed
      obtain ⟨y,hy,hyy⟩ := List.mem_map.mp fd
      obtain ⟨z,hz,hzz⟩ := List.mem_map.mp hp
      have ne : x ≠ y := by
        intro e'
        subst y
        rw [hxx] at hyy
        exact complementary_neq e hyy
      refine ⟨lab d (S++[x,y,z]),?_⟩
      have h := realize3 x y z ne (pd z x hz hx).symm (pd z y hz hy).symm
        (inD x hx).1 (inD y hy).1 (inP z hz).1 (dNotS x hx) (dNotS y hy) (pNotS z hz)
      simpa [rowD x hx,rowD y hy,rowP z hz,hxx,hyy,hzz] using h
    · intro e ep ed aP fullD
      obtain ⟨x,hx,hxx⟩ := List.mem_map.mp ed
      obtain ⟨y,hy,hyy⟩ := List.mem_map.mp aP
      obtain ⟨z,hz,hzz⟩ := List.mem_map.mp fullD
      have neq15 : e ≠ 15 := by intro eq; subst e; simp [pairs,eq] at ep
      have ne : x ≠ z := by intro eq; subst z; rw [hxx] at hzz; exact neq15 hzz
      refine ⟨lab d (S++[x,y,z]),?_⟩
      have h := realize3 x y z (pd y x hy hx).symm ne (pd y z hy hz)
        (inD x hx).1 (inP y hy).1 (inD z hz).1 (dNotS x hx) (pNotS y hy) (dNotS z hz)
      simpa [rowD x hx,rowP y hy,rowD z hz,hxx,hyy,hzz] using h
    · intro e ep ed aP fullP
      obtain ⟨x,hx,hxx⟩ := List.mem_map.mp ed
      obtain ⟨y,hy,hyy⟩ := List.mem_map.mp aP
      obtain ⟨z,hz,hzz⟩ := List.mem_map.mp fullP
      have neq15 : e ≠ 15 := by intro eq; subst e; simp [pairs,eq] at ep
      have ne : y ≠ z := by intro eq; subst z; rw [hyy] at hzz; exact neq15 hzz
      refine ⟨lab d (S++[x,y,z]),?_⟩
      have h := realize3 x y z (pd y x hy hx).symm (pd z x hz hx).symm ne
        (inD x hx).1 (inP y hy).1 (inP z hz).1 (dNotS x hx) (pNotS y hy) (pNotS z hz)
      simpa [rowD x hx,rowP y hy,rowP z hz,hxx,hyy,hzz] using h
    · intro e ep ed dup
      obtain ⟨x,hx,hxx⟩ := List.mem_map.mp ed
      obtain ⟨j,k,hj,hk,hne,hej,hek⟩ := dup
      have hj' : j < P.length := by simpa using hj
      have hk' : k < P.length := by simpa using hk
      let y := P[j]'hj'
      let z := P[k]'hk'
      have hy : y ∈ P := List.getElem_mem hj'
      have hz : z ∈ P := List.getElem_mem hk'
      have hyy : m y = e := by simpa [y] using hej
      have hzz : m z = e := by simpa [z] using hek
      have ne : y ≠ z := fun eq => hne (posNod.eq_of_getElem_eq hj' hk' eq)
      refine ⟨lab d (S++[x,y,z]),?_⟩
      have h := realize3 x y z (pd y x hy hx).symm (pd z x hz hx).symm ne
        (inD x hx).1 (inP y hy).1 (inP z hz).1 (dNotS x hx) (pNotS y hy) (pNotS z hz)
      simpa [rowD x hx,rowP y hy,rowP z hz,hxx,hyy,hzz] using h
  exact no_zero_case_data free (fun i j h => (sym j i).trans h)
    (fun i h => by rw [loop] at h; contradiction) dom cnt emb hM hC

#print axioms no_independent_five_of_dominating_star
end Wow199.ZeroMask

import DominatingStarEncoding
import K14GraphBridge
namespace Wow199.Zero
variable {V : Type}

theorem subsets_properties {n : Nat} {s : List Nat} (hs : s ∈ subsets n) :
    s.Nodup ∧ ∀ i ∈ s, i < n := by
  induction n generalizing s with
  | zero =>
    simp [subsets] at hs
    subst s
    simp
  | succ n ih =>
    simp only [subsets, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t,ht,rfl⟩
    · obtain ⟨hn, hb⟩ := ih hs
      exact ⟨hn,fun i hi => by have := hb i hi; omega⟩
    · obtain ⟨hn,hb⟩ := ih ht
      constructor
      · exact List.nodup_cons.mpr ⟨fun h => by have := hb n h; omega, hn⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := hb i hi
          omega

theorem lastSix_properties {n : Nat} {s : List Nat} (hs : s ∈ lastSix n) :
    s.length = 6 ∧ s.Nodup ∧ ∀ i ∈ s, i < n+1 := by
  simp only [lastSix, List.mem_map, List.mem_filter] at hs
  obtain ⟨t,⟨ht,hlen⟩,rfl⟩ := hs
  obtain ⟨hn,hb⟩ := subsets_properties ht
  have hlen' : t.length = 5 := beq_iff_eq.mp hlen
  constructor
  · simp [hlen']
  constructor
  · exact List.nodup_cons.mpr ⟨fun h => by have := hb n h; omega, hn⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := hb i hi
      omega

theorem local_treeOn_eq (g : List Nat) (s : List Nat) :
    treeOn g s = Wow199.K14.treeOn (adj g) s := by rfl

theorem no_tree_in_lastSix {B : V → V → Bool} {g : List Nat} {f : Nat → V} {n : Nat}
    (hfree : Wow199.K14.SixTreeFree B) (hr : Realizes (fun x y => B x y = true) g f)
    (hn : n+1 = g.length) : (lastSix n).any (treeOn g) = false := by
  apply List.any_eq_false.mpr
  intro s hs
  have ⟨hlen,hnd,hbound⟩ := lastSix_properties hs
  have hmap : (s.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hnd.imp_of_mem (fun hi hj hne eq =>
      hne (hr.inj _ _ (hn ▸ hbound _ hi) (hn ▸ hbound _ hj) eq))
  have hnonempty : s ≠ [] := by intro he; rw [he] at hlen; contradiction
  have hh := hfree f s hlen hmap
  have hEq := Wow199.K14.treeOn_congr (fun i j => B (f i) (f j)) (adj g) s hnonempty
    (fun i hi j hj => Bool.eq_iff_iff.mpr
      (hr.edgeIff i j (hn ▸ hbound i hi) (hn ▸ hbound j hj)))
  rw [local_treeOn_eq, ← hEq, hh]
  decide

theorem validStep_of_realization {B : V → V → Bool} {g : List Nat} {f : Nat → V} {w r : Nat}
    (hfree : Wow199.K14.SixTreeFree B)
    (hr : Realizes (fun x y => B x y = true) (add g r) f)
    (hdeg : ((add g r).take 5).all (fun v => pop (v &&& (w ||| bit g.length)) ≤ 3) = true) :
    validStep g w r = true := by
  have h := no_tree_in_lastSix hfree hr (length_add g r).symm
  simp [validStep, hdeg, h]

#print axioms validStep_of_realization
end Wow199.Zero

import Lean
namespace Wow199.ZeroBridge
variable {V : Type}

def Independent (E : V → V → Prop) (l : List V) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ¬ E x y

def IsStar (E : V → V → Prop) (c : V) (l : List V) (n : Nat) : Prop :=
  l.length = n ∧ l.Nodup ∧ Independent E l ∧ ∀ x ∈ l, E c x

def Dominates (E : V → V → Prop) (c : V) (l : List V) : Prop :=
  ∀ z, z = c ∨ z ∈ l ∨ E c z ∨ ∃ x ∈ l, E x z

theorem independent_mono {E : V → V → Prop} {l r : List V}
    (hl : Independent E l) (h : r ⊆ l) : Independent E r :=
  fun x hx y hy => hl x (h hx) y (h hy)

theorem independent_five_neighbor_bound (E : V → V → Prop) [DecidableRel E]
    (noFive : ∀ c l, ¬ IsStar E c l 5)
    (allDom : ∀ c l, IsStar E c l 4 → Dominates E c l)
    (W : List V) (hw : W.length = 5) (hn : W.Nodup) (hi : Independent E W)
    (c : V) : (W.filter (fun x => decide (E c x))).length ≤ 3 := by
  let L := W.filter (fun x => decide (E c x))
  have hsub : List.Sublist L W := List.filter_sublist
  have hmem : ∀ x ∈ L, E c x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hLnod : L.Nodup := hsub.nodup hn
  have hLI : Independent E L := independent_mono hi hsub.subset
  change L.length ≤ 3
  have hLt : L.length < 5 := by
    by_cases h : L.length < 5
    · exact h
    · have h5 : (L.take 5).length = 5 := by simp [List.length_take]; omega
      have hs := List.take_sublist 5 L
      exact False.elim (noFive c (L.take 5)
        ⟨h5,hs.nodup hLnod,independent_mono hLI hs.subset,fun x hx => hmem x (hs.subset hx)⟩)
  by_cases h4 : L.length = 4
  · have he : ∃ z ∈ W, ¬ E c z := by
      by_cases h : ∃ z ∈ W, ¬ E c z
      · exact h
      · have heq : L = W := by
          apply List.filter_eq_self.mpr
          intro x hx
          by_cases hcx : E c x
          · simp [hcx]
          · exact False.elim (h ⟨x,hx,hcx⟩)
        rw [heq, hw] at h4; omega
    obtain ⟨z,hz,hcz⟩ := he
    have hzL : z ∉ L := fun h => hcz (hmem z h)
    have hzc : z ≠ c := by
      intro h
      have hne : L ≠ [] := fun e => by simp [e] at h4
      let a := L.head hne
      have ha : a ∈ L := List.head_mem hne
      have hza := hi z hz a (hsub.subset ha)
      exact hza (h ▸ hmem a ha)
    rcases allDom c L ⟨h4,hLnod,hLI,hmem⟩ z with r | r | r | ⟨x,hx,hxz⟩
    · exact False.elim (hzc r)
    · exact False.elim (hzL r)
    · exact False.elim (hcz r)
    · exact False.elim (hi x (hsub.subset hx) z hz hxz)
  · omega

#print axioms independent_five_neighbor_bound
end Wow199.ZeroBridge

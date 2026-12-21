import DominatingStarEncoding
namespace Wow199.ZeroMask
open Wow199.Zero
variable {V : Type}

def lab (d : V) (S : List V) (i : Nat) : V := S[i]?.getD d

theorem lab_mem {d : V} {S : List V} {i : Nat} (hi : i < S.length) : lab d S i ∈ S := by
  simpa [lab,List.getElem?_eq_getElem hi] using (List.getElem_mem (l := S) hi)

theorem lab_injective {d : V} {S : List V} {i j : Nat}
    (nd : S.Nodup) (hi : i < S.length) (hj : j < S.length)
    (eq : lab d S i = lab d S j) : i = j := by
  simp [lab,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
  exact nd.eq_of_getElem_eq hi hj eq

theorem lab_append_left {d : V} {S T : List V} {i : Nat} (hi : i < S.length) :
    lab d (S++T) i = lab d S i := by simp [lab,List.getElem?_append_left hi]

theorem lab_append_right {d : V} {S T : List V} {i : Nat} (hi : S.length ≤ i) :
    lab d (S++T) i = lab d T (i-S.length) := by simp [lab,List.getElem?_append_right hi]

theorem lab_last {d x : V} {S : List V} : lab d (S++[x]) S.length = x := by
  rw [lab_append_right (by omega)]
  simp [lab]

theorem realize_snoc {B : V → V → Bool} (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) {d x : V} {S : List V} {g : List Nat} {a : Nat}
    (hlen : S.length = g.length) (bounded : RowBounded g)
    (real : Realizes (fun u v => B u v = true) g (lab d S))
    (fresh : x ∉ S)
    (row : ∀ i, i < S.length → B x (lab d S i) = a.testBit i)
    (diag : a.testBit g.length = false) :
    Realizes (fun u v => B u v = true) (add g a) (lab d (S++[x])) := by
  have ext : Realizes (fun u v => B u v = true) g (lab d (S++[x])) := by
    constructor
    · intro i j hi hj e
      rw [lab_append_left (by omega),lab_append_left (by omega)] at e
      exact real.inj i j hi hj e
    · intro i j hi hj
      rw [lab_append_left (by omega),lab_append_left (by omega)]
      exact real.edgeIff i j hi hj
  have lim : lab d (S++[x]) g.length = x := by rw [←hlen,lab_last]
  apply realizes_add (fun u v => by rw [sym u v]; exact id)
    (fun v e => by rw [loop] at e; contradiction) ext bounded ?_ ?_ diag
  · intro i hi e
    rw [lim,lab_append_left (by omega)] at e
    exact fresh (e ▸ lab_mem (by omega))
  · intro i hi
    rw [lim,lab_append_left (by omega),row i (by omega)]

theorem append_codes_realized {B : V → V → Bool} (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) {d : V} {S : List V} {xs : List V} (m : V → Nat)
    (hl : S.length = 5)
    (base : Realizes (fun u v => B u v = true) stars (lab d S))
    (nd : (S++xs).Nodup)
    (indep : ∀ x ∈ xs, ∀ y ∈ xs, B x y = false)
    (bound : ∀ x ∈ xs, m x < 32)
    (codes : ∀ x ∈ xs, ∀ i, i < 5 → B x (lab d S i) = (m x).testBit i) :
    Realizes (fun u v => B u v = true) (roll (xs.map m)) (lab d (S++xs)) := by
  have aux : ∀ ys : List V, ∀ T : List V, ∀ g : List Nat,
      5 ≤ T.length → T.length = g.length → RowBounded g →
      Realizes (fun u v => B u v = true) g (lab d T) →
      (T++ys).Nodup →
      (∀ x ∈ ys, ∀ y ∈ ys, B x y = false) →
      (∀ x ∈ ys, m x < 32) →
      (∀ x ∈ ys, ∀ i, i < T.length → B x (lab d T i) = (m x).testBit i) →
      Realizes (fun u v => B u v = true) ((ys.map m).foldl add g) (lab d (T++ys)) := by
    intro ys
    induction ys with
    | nil =>
      intro T g h5 hg hb real nd i b co
      simpa using real
    | cons x ys ih =>
      intro T g h5 hg hb real nd i b co
      have big (j : Nat) (hj : T.length ≤ j) : (m x).testBit j = false := by
        have h32 : 32 ≤ 2^j := Nat.pow_le_pow_right (show 0<2 by decide) (by omega : 5≤j)
        have hm := b x (by simp)
        exact Nat.testBit_lt_two_pow (by omega)
      have r' := realize_snoc sym loop hg hb real
        (fun h => ((List.nodup_append.mp nd).2.2 x h x (by simp)) rfl)
        (co x (by simp)) (big g.length (by omega))
      have hB := bounded_add g (m x) hb (fun j hj => big j (by omega))
      have hNd : ((T++[x])++ys).Nodup := by simpa [List.append_assoc] using nd
      have r := ih (T++[x]) (add g (m x)) (by simp; omega)
        (by simp [length_add,hg]) hB r' hNd (fun p hp q hq => i p (by simp [hp]) q (by simp [hq]))
        (fun q hq => b q (by simp [hq])) (by
          intro y hy j hj
          by_cases small : j < T.length
          · rw [lab_append_left small]
            exact co y (by simp [hy]) j small
          · have eq : j = T.length := by simp at hj; omega
            rw [eq,lab_last]
            have h1 := i y (by simp [hy]) x (by simp)
            have h32 : 32 ≤ 2^T.length := Nat.pow_le_pow_right (show 0<2 by decide) h5
            have hm := b y (by simp [hy])
            rw [h1, Nat.testBit_lt_two_pow (by omega : m y < 2^T.length)])
      simpa [List.append_assoc] using r
  exact aux xs S stars (by omega) (by simpa [stars] using hl) stars_bounded base nd indep bound
    (fun x hx i hi => codes x hx i (by omega))

#print axioms realize_snoc
#print axioms append_codes_realized
end Wow199.ZeroMask

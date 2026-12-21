import OppositePairs
namespace Wow199.Multi
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop}
variable {X Y Z D F : V → Prop} {i j c s t : V}
set_option maxHeartbeats 1800000
theorem broom (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {a b c d e f : V} (nef : e ≠ f)
    (hab : B a b = true) (hac : B a c = false) (had : B a d = false) (hae : B a e = true) (haf : B a f = true) (hbc : B b c = true) (hbd : B b d = false) (hbe : B b e = false) (hbf : B b f = false) (hcd : B c d = true) (hce : B c e = false) (hcf : B c f = false) (hde : B d e = false) (hdf : B d f = false) (hef : B e f = false) : False := by
  have hba := (sym b a).trans hab
  have hca := (sym c a).trans hac
  have hda := (sym d a).trans had
  have hea := (sym e a).trans hae
  have hfa := (sym f a).trans haf
  have hcb := (sym c b).trans hbc
  have hdb := (sym d b).trans hbd
  have heb := (sym e b).trans hbe
  have hfb := (sym f b).trans hbf
  have hdc := (sym d c).trans hcd
  have hec := (sym e c).trans hce
  have hfc := (sym f c).trans hcf
  have hed := (sym e d).trans hde
  have hfd := (sym f d).trans hdf
  have hfe := (sym f e).trans hef
  have ne {x y} (h : B x y = true) : x ≠ y := fun eq => by subst y; rw [loop] at h; contradiction
  have sep {x y z} (h : B x z = true) (g : B y z = false) : x ≠ y := by
    intro e; subst y; rw [g] at h; contradiction
  have nd : [a,b,c,d,e,f].Nodup := by simp [ne hab,(sep hcd had).symm,sep hab hdb,ne hae,ne haf,ne hbc,sep hba hda,sep hbc hec,sep hbc hfc,ne hcd,(sep hea hca).symm,(sep hfa hca).symm,(sep hea hda).symm,(sep hfa hda).symm,nef]
  let T := fun i : Nat => [a,b,c,d,e,f][i]?.getD a
  let w := [0,1,2,3,4,5]
  let mat := fun i j : Nat => ([50,5,10,4,1,1][i]?.getD 0 : Nat).testBit j
  have ok : Wow199.K14.treeOn mat w = true := by decide
  have no := free T w rfl nd
  have eq : ∀ i ∈ w, ∀ j ∈ w, B (T i) (T j) = mat i j := by
    intro i hi j hj
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [T,loop,hab,hba,hac,hca,had,hda,hae,hea,haf,hfa,hbc,hcb,hbd,hdb,hbe,heb,hbf,hfb,hcd,hdc,hce,hec,hcf,hfc,hde,hed,hdf,hfd,hef,hfe] <;> rfl
  rw [treeOn_congr _ mat w (by simp [w]) eq,ok] at no
  contradiction

theorem double (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {a b c d e f : V} (ncd : c ≠ d) (nef : e ≠ f)
    (hab : B a b = true) (hac : B a c = true) (had : B a d = true) (hae : B a e = false) (haf : B a f = false) (hbc : B b c = false) (hbd : B b d = false) (hbe : B b e = true) (hbf : B b f = true) (hcd : B c d = false) (hce : B c e = false) (hcf : B c f = false) (hde : B d e = false) (hdf : B d f = false) (hef : B e f = false) : False := by
  have hba := (sym b a).trans hab
  have hca := (sym c a).trans hac
  have hda := (sym d a).trans had
  have hea := (sym e a).trans hae
  have hfa := (sym f a).trans haf
  have hcb := (sym c b).trans hbc
  have hdb := (sym d b).trans hbd
  have heb := (sym e b).trans hbe
  have hfb := (sym f b).trans hbf
  have hdc := (sym d c).trans hcd
  have hec := (sym e c).trans hce
  have hfc := (sym f c).trans hcf
  have hed := (sym e d).trans hde
  have hfd := (sym f d).trans hdf
  have hfe := (sym f e).trans hef
  have ne {x y} (h : B x y = true) : x ≠ y := fun eq => by subst y; rw [loop] at h; contradiction
  have sep {x y z} (h : B x z = true) (g : B y z = false) : x ≠ y := by
    intro e; subst y; rw [g] at h; contradiction
  have nd : [a,b,c,d,e,f].Nodup := by simp [ne hab,ne hac,ne had,sep hac hec,sep hac hfc,sep hbe hce,sep hbe hde,ne hbe,ne hbf,ncd,sep hca hea,sep hca hfa,sep hda hea,sep hda hfa,nef]
  let T := fun i : Nat => [a,b,c,d,e,f][i]?.getD a
  let w := [0,1,2,3,4,5]
  let mat := fun i j : Nat => ([14,49,1,1,2,2][i]?.getD 0 : Nat).testBit j
  have ok : Wow199.K14.treeOn mat w = true := by decide
  have no := free T w rfl nd
  have eq : ∀ i ∈ w, ∀ j ∈ w, B (T i) (T j) = mat i j := by
    intro i hi j hj
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [T,loop,hab,hba,hac,hca,had,hda,hae,hea,haf,hfa,hbc,hcb,hbd,hdb,hbe,heb,hbf,hfb,hcd,hdc,hce,hec,hcf,hfc,hde,hed,hdf,hfd,hef,hfe] <;> rfl
  rw [treeOn_congr _ mat w (by simp [w]) eq,ok] at no
  contradiction

end Wow199.Multi

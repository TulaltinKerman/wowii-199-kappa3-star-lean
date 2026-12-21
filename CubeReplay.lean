import CubeKernel
namespace Wow199.Resolution
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic

def Permitted (test : Nat → Nat → List Nat → Bool) (v : Nat → Bool) : Prop :=
  ∀ w t cert, test w t cert = true → Denied v w

theorem source (test : Nat → Nat → List Nat → Bool) (v : Nat → Bool)
    (h : Permitted test v) (w t : Nat) (cert : List Nat)
    (ok : test w t cert = true) : Denied v w := h w t cert ok

/-- Certificate parser and proof constructor. All generated facts are
ordinary kernel-checked theorems. The numerical data can be adversarial. -/
def replay (data : String) (test v h : Expr) : MetaM Expr := do
  let mut db : Array (Nat × Expr) := #[(0, mkConst ``True.intro)]
  let trueRefl := mkEqRefl (mkConst ``Bool.true)
  let ok ← trueRefl
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let fields := (line.splitOn " ").toArray
    let goal := fields[1]!.toNat!
    let ty := mkApp2 (mkConst ``Denied) v (mkNatLit goal)
    let mut pr := mkConst ``True.intro
    if fields[0]! == "i" then
      let tag := fields[2]!.toInt!
      let t := if tag < 0 then tag.natAbs+1 else tag.natAbs
      let mut args := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
      for x in (fields.extract 3 fields.size).reverse do
        args := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit x.toNat!) args
      pr := mkApp7 (mkConst ``source) test v h (mkNatLit goal) (mkNatLit t) args ok
    else
      let st := db[fields[2]!.toNat!]!
      let mut mask := st.1
      pr := st.2
      for j in [3:fields.size:2] do
        let p := fields[j]!.toInt!
        let pivot := p.natAbs-1
        let (other,op) := db[fields[j+1]!.toNat!]!
        let (a,b,pa,pb) := if p > 0 then (other,mask,op,pr) else (mask,other,pr,op)
        pr := mkApp6 (mkConst ``step) v (mkNatLit a) (mkNatLit b) (mkNatLit pivot) pa pb
        mask := resolve a b pivot
      unless mask == goal do throwError "bad resolution at {db.size}"
    let fact ← mkAuxTheorem ty pr (cache := false)
    db := db.push (goal,fact)
  return mkApp2 (mkConst ``empty) v db.back!.2

elab "resolve_cert " cert:str " with " test:term "," v:ident "," h:ident : tactic => do
  let data ← IO.FS.readFile cert.getString
  withMainContext do
    let test ← elabTerm test none
    let v ← getFVarId v
    let h ← getFVarId h
    let body ← replay data test (mkFVar v) (mkFVar h)
    (← getMainGoal).assign body
    replaceMainGoal []

end Wow199.Resolution

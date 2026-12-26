/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PEval
public meta import Lean.Elab.Command
public meta import WitsBenchmark.PEval

@[expose] public section

open Lean Meta Elab
/-- no clock is read; the printed times are 0 -/
meta def cpuMs : IO Nat := do
  return 0
/-- `ktm n s t`: add `theorem n : t = true := rfl` by the kernel alone, with time and memory -/
elab "ktm " n:ident t:term : command => Command.liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let d := Declaration.thmDecl {name := n.getId, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true), value := mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)}
  withOptions (fun o => Elab.async.set o false) (Lean.addDecl d)
/-- kernel value of a closed number -/
meta def kval (e : Expr) : MetaM Nat := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok v => match v.rawNatLit? with | some n => return n | none => throwError "no literal: {v}"
  | .error _ => throwError "kernel error"
meta def litL (l : List Nat) : Expr := l.foldr (fun a e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit a) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
meta def cut (w n x : Nat) : List Nat := (List.range n).map fun i => (x >>> (w*i)) % 2^w
meta def addL (n : Name) (t v : Expr) : MetaM Unit := do
  addDecl (forceExpose := true) (.defnDecl {name := n, levelParams := [], type := t, value := v, hints := .regular 0, safety := .safe})
/-- `defL n k w t`: define `n : List Nat` as the `k` slots of `w` bits of the number `t` -/
elab "defL " n:ident k:num w:num t:term : command => Command.liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Nat); Term.synthesizeSyntheticMVarsNoPostponing
  let t0 ← cpuMs; let x ← kval (← instantiateMVars e)
  addL n.getId (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (litL (cut w.getNat k.getNat x)); IO.println s!"{n.getId}: value {(← cpuMs)-t0} ms, {x.log2} bits"
elab "defLL " n:ident m:num k:num w:num t:term : command => Command.liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Nat); Term.synthesizeSyntheticMVarsNoPostponing
  let t0 ← cpuMs; let x ← kval (← instantiateMVars e); let ty := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let v := (cut (w.getNat*k.getNat) m.getNat x).foldr (fun a e => mkApp3 (mkConst ``List.cons [0]) ty (litL (cut w.getNat k.getNat a)) e) (mkApp (mkConst ``List.nil [0]) ty)
  addL n.getId (mkApp (mkConst ``List [0]) ty) v; IO.println s!"{n.getId}: value {(← cpuMs)-t0} ms, {x.log2} bits"
/-- as `defLL`, but the first list has only two entries (the results of a segment) -/
elab "defLS " n:ident m:num k:num w:num t:term : command => Command.liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Nat); Term.synthesizeSyntheticMVarsNoPostponing
  let t0 ← cpuMs; let x ← kval (← instantiateMVars e); let ty := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let c := (cut (w.getNat*k.getNat) m.getNat x).map fun a => cut w.getNat k.getNat a
  let c := match c with | a::l => (a.take 2)::l | [] => []
  let v := c.foldr (fun a e => mkApp3 (mkConst ``List.cons [0]) ty (litL a) e) (mkApp (mkConst ``List.nil [0]) ty)
  addL n.getId (mkApp (mkConst ``List [0]) ty) v; IO.println s!"{n.getId}: value {(← cpuMs)-t0} ms, {x.log2} bits"
namespace Pan
noncomputable def lenL {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun _ _ ih a => fc (Nat.succ a) ih) l 0
noncomputable def isOk (a n : ℕ) : Bool := Nat.beq a n
end Pan

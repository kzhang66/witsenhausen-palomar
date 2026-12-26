/- Compile-time evaluation of a closed natural number to a literal. The result is not trusted: every use is followed by a kernel-checked equation. -/
module
public import Init
public meta import Lean.Elab.Command
public meta import Lean.Meta.Eval

public meta section
namespace Wits.NatLit
open Lean Elab Term Meta

/-- Run compiled code for the term `s : Nat` and return the raw literal. Unlike a direct call it may use ordinary definitions of the same module. -/
unsafe def evalImpl (s : Term) : TermElabM Expr := do
  let e ← elabTermEnsuringType s (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let n ← evalExpr Nat (mkConst ``Nat) e (safety := .unsafe) (checkMeta := false)
  return mkRawNatLit n

@[implemented_by evalImpl] opaque eval (s : Term) : TermElabM Expr

end Wits.NatLit

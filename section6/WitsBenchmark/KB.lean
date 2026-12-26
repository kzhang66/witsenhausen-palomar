/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Lean
public meta import Lean.Elab.Command
public meta import Lean

@[expose] public section

open Lean Elab Tactic Meta
/-- closes `b = true` by `Eq.refl true`; only the kernel checks it -/
elab "kb" : tactic => do
  let g ← getMainGoal
  g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  replaceMainGoal []
/-- closes `a = b` by `Eq.refl a`; only the kernel checks it -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (α,a,_) := (← whnfR t).consumeMData.eq? | throwError "krfl: not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)
  replaceMainGoal []
/-- closes the goal by the given term; only the kernel compares the types -/
elab "kexact " t:term : tactic => do
  let g ← getMainGoal
  let e ← g.withContext (Lean.Elab.Tactic.elabTerm t none)
  g.assign e
  replaceMainGoal []

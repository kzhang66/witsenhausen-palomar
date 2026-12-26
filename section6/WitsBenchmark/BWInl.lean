/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWRaw
public meta import Lean.Elab.Command
public meta import WitsBenchmark.BWRaw

@[expose] public section

/-! `inl% t`: `t` with all `let`s substituted (as a shared term) and turned into raw operations. The kernel evaluates a
shared closed subterm once, so a substituted `let` costs less than `force`. -/
open Lean Meta Elab Term
namespace BW
meta partial def modE (e : Expr) : MetaM Expr := Meta.transform e (post := fun e => do
  if e.isAppOfArity ``HMod.hMod 6 && e.getArg! 0 == Lean.mkConst ``Nat then return .done (mkApp2 (Lean.mkConst ``Nat.mod) (e.getArg! 4) (e.getArg! 5))
  return .done e)
elab "inl% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← zetaReduce (← instantiateMVars e)
  let e ← rawE (← Core.betaReduce e)
  let e ← modE e
  return ShareCommon.shareCommon' e
end BW

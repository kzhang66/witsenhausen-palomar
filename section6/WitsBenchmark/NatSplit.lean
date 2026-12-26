/- A closed number, computed at compile time, as a tree of small literals. The result is not trusted: every use is followed by an equation that the kernel checks. -/
module
public import Init
public import WitsBenchmark.NatLit
public meta import Lean.Elab.Command
public meta import WitsBenchmark.NatLit

public meta section
namespace Wits.NatLit
open Lean Elab Term Meta

/-- `n` as `lo + hi * 2^k`, again and again, down to pieces of 8192 bits; `k` is `8192 * 2^j`, at most `2^23` -/
partial def pieces (n : Nat) : Expr :=
  if n.log2 < 8192 then mkRawNatLit n else
    let k := 8192 * 2 ^ min 10 (n.log2 / 8192).log2
    mkApp2 (mkConst ``Nat.add) (pieces (n % 2 ^ k)) (mkApp2 (mkConst ``Nat.shiftLeft) (pieces (n >>> k)) (mkRawNatLit k))

/-- numbers up to 2^19 bits stay literals -/
def split (n : Nat) : Expr := if n.log2 < 524288 then mkRawNatLit n else pieces n

/-- as `eval`, but a large number is split -/
def evalSplit (s : Term) : TermElabM Expr := do
  let e ← Wits.NatLit.eval s
  match e.rawNatLit? with
  | some n => return split n
  | none => throwError "no literal"

end Wits.NatLit

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerPaid
public import WitsBenchmark.V14NewInnerPaidOther

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem paid_both : Paid := by
  intro i
  cases i
  · exact oneRay0
  · exact oneRay1
theorem paid_tables (i : Bool) :
    (∀ n, 311 ≤ n → n < 480 → lowCheck i n = true) ∧
    (∀ m ≤ 9, ∀ k, 0 ≤ k → k < 201 → highCheck i m k = true) :=
  paid_both i
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast

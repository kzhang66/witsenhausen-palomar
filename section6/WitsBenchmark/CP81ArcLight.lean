/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcPairs012
public import WitsBenchmark.CP81PureRows096By03W24

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Twin.Finish
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false

theorem light_pair (c H K s : Nat) (xs : List Pair) :
    Light.paired c H K s xs = paired c H K s xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [Light.paired,paired,ih]
    all_goals rfl

end Wits.Gaussian.V14.Phase.Twin.Finish

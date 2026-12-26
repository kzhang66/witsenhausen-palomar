/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarGrid_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

def bendOk (i : Nat) : Bool := bendPass i && (List.range 320).all (fun j => decide (0 ≤ gain i j))
def chunk (f : Nat → Bool) (start count : Nat) : Bool := (List.range count).all (fun i => f (start+i))

end Wits.Gaussian.Local.Low.Far

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareLocks3220_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3460 : inspectAll (fun n => ticketOK (lockAt (3460+n))) 240 = true := by decide +kernel

theorem lockProof3700 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3700, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3460 seed) verify3460

end Wits.Gaussian.V14.Geo.Bare

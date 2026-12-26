/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareLocks3460

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3700 : inspectAll (fun n => ticketOK (lockAt (3700+n))) 240 = true := by decide +kernel

theorem lockProof3940 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3940, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3700 seed) verify3700

end Wits.Gaussian.V14.Geo.Bare

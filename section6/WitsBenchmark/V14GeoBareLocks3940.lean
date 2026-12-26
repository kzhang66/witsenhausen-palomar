/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareLocks3700

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3940 : inspectAll (fun n => ticketOK (lockAt (3940+n))) 240 = true := by decide +kernel

theorem lockProof4180 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4180, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3940 seed) verify3940

end Wits.Gaussian.V14.Geo.Bare

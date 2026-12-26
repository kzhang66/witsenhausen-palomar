/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareLocks3940

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify4180 : inspectAll (fun n => ticketOK (lockAt (4180+n))) 61 = true := by decide +kernel

theorem lockProof4241 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4241, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof4180 seed) verify4180

end Wits.Gaussian.V14.Geo.Bare

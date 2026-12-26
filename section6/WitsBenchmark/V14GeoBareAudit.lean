/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareBillBook

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 14000000
set_option maxRecDepth 6500

def tabLedger : Ledger := ⟨ringAt,supplyAt,tollAt⟩

end Wits.Gaussian.V14.Geo.Bare

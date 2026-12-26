/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBoxSource
public import WitsBenchmark.V14GeoRegionRegistry

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500


def regionPay (k : ℕ) :=
  let i := iL k
  let j := jL k
  let I := iH k
  let J := jH k
  decide (40 ≤ i ∧ 60 ≤ j ∧ I ≤ 113 ∧ J ≤ 166 ∧
    1510000000000000 + (boxStage i j I J + regionCost k) ≤ boxMoney i j I J (fSquare J))

end Wits.Gaussian.V14.Geo

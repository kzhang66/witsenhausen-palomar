/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defL Pan.hsA 20 409856 (tabN gda false)
defL Pan.hrA 20 409856 (tabN gda true)
ktm Pan.tab_a (tabT gda hsA hrA)
ktm Pan.tab_w (tabT gdw hsA hrA)
end Pan

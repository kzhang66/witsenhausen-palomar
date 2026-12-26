/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d10

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d10 12 21 6144 (cellsN gda pd_d10)
ktm Pan.tA_d10 (cellsT gda pd_d10 as_d10)
ktm Pan.tG_d10 (gate pd_d10 as_d10)
ktm Pan.tX_d10 (extraT 11 pd_d10 as_d10 [sg_d10_0,sg_d10_1,sg_d10_2,sg_d10_3,sg_d10_4,sg_d10_5,sg_d10_6,sg_d10_7,sg_d10_8,sg_d10_9,sg_d10_10,sg_d10_11,sg_d10_12])
end Pan

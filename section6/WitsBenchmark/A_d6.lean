/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d6

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d6 12 21 6144 (cellsN gda pd_d6)
ktm Pan.tA_d6 (cellsT gda pd_d6 as_d6)
ktm Pan.tG_d6 (gate pd_d6 as_d6)
ktm Pan.tX_d6 (extraT 11 pd_d6 as_d6 [sg_d6_0,sg_d6_1,sg_d6_2,sg_d6_3,sg_d6_4,sg_d6_5,sg_d6_6,sg_d6_7,sg_d6_8,sg_d6_9,sg_d6_10,sg_d6_11,sg_d6_12])
end Pan

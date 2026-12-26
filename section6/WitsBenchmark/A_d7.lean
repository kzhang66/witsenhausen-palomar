/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d7

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d7 12 21 6144 (cellsN gda pd_d7)
ktm Pan.tA_d7 (cellsT gda pd_d7 as_d7)
ktm Pan.tG_d7 (gate pd_d7 as_d7)
ktm Pan.tX_d7 (extraT 11 pd_d7 as_d7 [sg_d7_0,sg_d7_1,sg_d7_2,sg_d7_3,sg_d7_4,sg_d7_5,sg_d7_6,sg_d7_7,sg_d7_8,sg_d7_9,sg_d7_10,sg_d7_11,sg_d7_12])
end Pan

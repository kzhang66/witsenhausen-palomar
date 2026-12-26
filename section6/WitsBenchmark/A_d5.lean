/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d5

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d5 12 21 6144 (cellsN gda pd_d5)
ktm Pan.tA_d5 (cellsT gda pd_d5 as_d5)
ktm Pan.tG_d5 (gate pd_d5 as_d5)
ktm Pan.tX_d5 (extraT 11 pd_d5 as_d5 [sg_d5_0,sg_d5_1,sg_d5_2,sg_d5_3,sg_d5_4,sg_d5_5,sg_d5_6,sg_d5_7,sg_d5_8,sg_d5_9,sg_d5_10,sg_d5_11,sg_d5_12])
end Pan

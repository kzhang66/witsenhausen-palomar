/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d2

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d2 12 21 6144 (cellsN gda pd_d2)
ktm Pan.tA_d2 (cellsT gda pd_d2 as_d2)
ktm Pan.tG_d2 (gate pd_d2 as_d2)
ktm Pan.tX_d2 (extraT 11 pd_d2 as_d2 [sg_d2_0,sg_d2_1,sg_d2_2,sg_d2_3,sg_d2_4,sg_d2_5,sg_d2_6,sg_d2_7,sg_d2_8,sg_d2_9,sg_d2_10,sg_d2_11,sg_d2_12])
end Pan

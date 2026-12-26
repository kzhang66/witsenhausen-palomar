/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d1

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d1 12 21 6144 (cellsN gda pd_d1)
ktm Pan.tA_d1 (cellsT gda pd_d1 as_d1)
ktm Pan.tG_d1 (gate pd_d1 as_d1)
ktm Pan.tX_d1 (extraT 11 pd_d1 as_d1 [sg_d1_0,sg_d1_1,sg_d1_2,sg_d1_3,sg_d1_4,sg_d1_5,sg_d1_6,sg_d1_7,sg_d1_8,sg_d1_9,sg_d1_10,sg_d1_11,sg_d1_12])
end Pan

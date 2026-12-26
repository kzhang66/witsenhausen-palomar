/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d4

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d4 12 21 6144 (cellsN gda pd_d4)
ktm Pan.tA_d4 (cellsT gda pd_d4 as_d4)
ktm Pan.tG_d4 (gate pd_d4 as_d4)
ktm Pan.tX_d4 (extraT 11 pd_d4 as_d4 [sg_d4_0,sg_d4_1,sg_d4_2,sg_d4_3,sg_d4_4,sg_d4_5,sg_d4_6,sg_d4_7,sg_d4_8,sg_d4_9,sg_d4_10,sg_d4_11,sg_d4_12])
end Pan

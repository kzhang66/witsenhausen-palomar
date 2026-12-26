/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d3

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d3 12 21 6144 (cellsN gda pd_d3)
ktm Pan.tA_d3 (cellsT gda pd_d3 as_d3)
ktm Pan.tG_d3 (gate pd_d3 as_d3)
ktm Pan.tX_d3 (extraT 11 pd_d3 as_d3 [sg_d3_0,sg_d3_1,sg_d3_2,sg_d3_3,sg_d3_4,sg_d3_5,sg_d3_6,sg_d3_7,sg_d3_8,sg_d3_9,sg_d3_10,sg_d3_11,sg_d3_12])
end Pan

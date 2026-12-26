/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_x0

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_x0 13 21 6144 (cellsN gdw pd_x0)
ktm Pan.tA_x0 (cellsT gdw pd_x0 as_x0)
ktm Pan.tG_x0 (gate pd_x0 as_x0)
ktm Pan.tX_x0 (extraT 12 pd_x0 as_x0 [sg_x0_0,sg_x0_1,sg_x0_2,sg_x0_3,sg_x0_4,sg_x0_5,sg_x0_6,sg_x0_7,sg_x0_8,sg_x0_9,sg_x0_10,sg_x0_11,sg_x0_12,sg_x0_13])
end Pan

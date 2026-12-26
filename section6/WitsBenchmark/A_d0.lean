/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d0

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d0 12 21 6144 (cellsN gda pd_d0)
ktm Pan.tA_d0 (cellsT gda pd_d0 as_d0)
ktm Pan.tG_d0 (gate pd_d0 as_d0)
ktm Pan.tX_d0 (extraT 11 pd_d0 as_d0 [sg_d0_0,sg_d0_1,sg_d0_2,sg_d0_3,sg_d0_4,sg_d0_5,sg_d0_6,sg_d0_7,sg_d0_8,sg_d0_9,sg_d0_10,sg_d0_11,sg_d0_12])
end Pan

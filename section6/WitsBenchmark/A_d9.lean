/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d9

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d9 12 21 6144 (cellsN gda pd_d9)
ktm Pan.tA_d9 (cellsT gda pd_d9 as_d9)
ktm Pan.tG_d9 (gate pd_d9 as_d9)
ktm Pan.tX_d9 (extraT 11 pd_d9 as_d9 [sg_d9_0,sg_d9_1,sg_d9_2,sg_d9_3,sg_d9_4,sg_d9_5,sg_d9_6,sg_d9_7,sg_d9_8,sg_d9_9,sg_d9_10,sg_d9_11,sg_d9_12])
end Pan

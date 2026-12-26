/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d8

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d8 12 21 6144 (cellsN gda pd_d8)
ktm Pan.tA_d8 (cellsT gda pd_d8 as_d8)
ktm Pan.tG_d8 (gate pd_d8 as_d8)
ktm Pan.tX_d8 (extraT 11 pd_d8 as_d8 [sg_d8_0,sg_d8_1,sg_d8_2,sg_d8_3,sg_d8_4,sg_d8_5,sg_d8_6,sg_d8_7,sg_d8_8,sg_d8_9,sg_d8_10,sg_d8_11,sg_d8_12])
end Pan

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_q13

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_q13 12 21 6144 (cellsN gda pd_q13)
ktm Pan.tA_q13 (cellsT gda pd_q13 as_q13)
ktm Pan.tG_q13 (gate pd_q13 as_q13)
ktm Pan.tX_q13 (extraT 11 pd_q13 as_q13 [sg_q13_0,sg_q13_1,sg_q13_2,sg_q13_3,sg_q13_4,sg_q13_5,sg_q13_6,sg_q13_7,sg_q13_8,sg_q13_9,sg_q13_10,sg_q13_11,sg_q13_12])
end Pan

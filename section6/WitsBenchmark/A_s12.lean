/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_s12

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_s12 12 21 6144 (cellsN gda pd_s12)
ktm Pan.tA_s12 (cellsT gda pd_s12 as_s12)
ktm Pan.tG_s12 (gate pd_s12 as_s12)
ktm Pan.tX_s12 (extraT 11 pd_s12 as_s12 [sg_s12_0,sg_s12_1,sg_s12_2,sg_s12_3,sg_s12_4,sg_s12_5,sg_s12_6,sg_s12_7,sg_s12_8,sg_s12_9,sg_s12_10,sg_s12_11,sg_s12_12])
end Pan

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PUtil
public import WitsBenchmark.PG_M
public import WitsBenchmark.D_d11

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d11 12 21 6144 (cellsN gda pd_d11)
ktm Pan.tA_d11 (cellsT gda pd_d11 as_d11)
ktm Pan.tG_d11 (gate pd_d11 as_d11)
ktm Pan.tX_d11 (extraT 11 pd_d11 as_d11 [sg_d11_0,sg_d11_1,sg_d11_2,sg_d11_3,sg_d11_4,sg_d11_5,sg_d11_6,sg_d11_7,sg_d11_8,sg_d11_9,sg_d11_10,sg_d11_11,sg_d11_12])
end Pan

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreDyadic

@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Grid
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem grid4905_4999 : checked 4999 5150 1750000 1233 := by decide +kernel
theorem grid4905_5150 : checked 5150 5210 1750000 781 := by decide +kernel
theorem grid4905_5210 : checked 5210 5235 1750000 592 := by decide +kernel
theorem grid4905_5235 : checked 5235 5255 1750000 433 := by decide +kernel
theorem grid4905_5255 : checked 5255 5263 1750000 391 := by decide +kernel
theorem grid4940_4999 : checked 4999 5150 5200000 1667 := by decide +kernel
theorem grid4940_5150 : checked 5150 5210 5200000 1093 := by decide +kernel
theorem grid4940_5210 : checked 5210 5235 5200000 839 := by decide +kernel
theorem grid4940_5235 : checked 5235 5255 5200000 621 := by decide +kernel
theorem grid4940_5255 : checked 5255 5263 5200000 563 := by decide +kernel
end Wits.Gaussian.V14.Inward.Reach.Grid

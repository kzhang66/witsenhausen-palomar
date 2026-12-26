/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSliceCode

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem slice_0 : wholeSlice 40 132 49 135 = 31935804662540192 := by decide +kernel
theorem slice_1 : wholeSlice 59 140 76 143 = 33412513073464250 := by decide +kernel
theorem slice_2 : wholeSlice 40 136 49 139 = 31021966203867200 := by decide +kernel
theorem slice_3 : wholeSlice 50 136 58 139 = 31528620245218447 := by decide +kernel
theorem slice_4 : wholeSlice 50 132 58 135 = 32510884846003517 := by decide +kernel
theorem slice_5 : wholeSlice 40 140 58 143 = 32052649472160549 := by decide +kernel
theorem slice_6 : wholeSlice 96 136 104 139 = 37736407496385191 := by decide +kernel
theorem slice_7 : wholeSlice 77 140 95 143 = 35961453208677827 := by decide +kernel
end Wits.Gaussian.V14.Geo

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckPaid2

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem pos_b_6400 : ∀ i < 6400, 0 < B i := pos_more (n:=256) pos_b_6144 (by decide +kernel)
theorem pos_b_6656 : ∀ i < 6656, 0 < B i := pos_more (n:=256) pos_b_6400 (by decide +kernel)
theorem pos_b_6912 : ∀ i < 6912, 0 < B i := pos_more (n:=256) pos_b_6656 (by decide +kernel)
theorem pos_b_7168 : ∀ i < 7168, 0 < B i := pos_more (n:=256) pos_b_6912 (by decide +kernel)
theorem pos_b_7424 : ∀ i < 7424, 0 < B i := pos_more (n:=256) pos_b_7168 (by decide +kernel)
theorem pos_b_7680 : ∀ i < 7680, 0 < B i := pos_more (n:=256) pos_b_7424 (by decide +kernel)
theorem pos_b_7936 : ∀ i < 7936, 0 < B i := pos_more (n:=256) pos_b_7680 (by decide +kernel)
theorem pos_b_8192 : ∀ i < 8192, 0 < B i := pos_more (n:=256) pos_b_7936 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckPaid1

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem pos_b_4352 : ∀ i < 4352, 0 < B i := pos_more (n:=256) pos_b_4096 (by decide +kernel)
theorem pos_b_4608 : ∀ i < 4608, 0 < B i := pos_more (n:=256) pos_b_4352 (by decide +kernel)
theorem pos_b_4864 : ∀ i < 4864, 0 < B i := pos_more (n:=256) pos_b_4608 (by decide +kernel)
theorem pos_b_5120 : ∀ i < 5120, 0 < B i := pos_more (n:=256) pos_b_4864 (by decide +kernel)
theorem pos_b_5376 : ∀ i < 5376, 0 < B i := pos_more (n:=256) pos_b_5120 (by decide +kernel)
theorem pos_b_5632 : ∀ i < 5632, 0 < B i := pos_more (n:=256) pos_b_5376 (by decide +kernel)
theorem pos_b_5888 : ∀ i < 5888, 0 < B i := pos_more (n:=256) pos_b_5632 (by decide +kernel)
theorem pos_b_6144 : ∀ i < 6144, 0 < B i := pos_more (n:=256) pos_b_5888 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

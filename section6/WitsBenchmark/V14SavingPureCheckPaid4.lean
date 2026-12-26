/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckPaid3

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem pos_b_8448 : ∀ i < 8448, 0 < B i := pos_more (n:=256) pos_b_8192 (by decide +kernel)
theorem pos_b_8704 : ∀ i < 8704, 0 < B i := pos_more (n:=256) pos_b_8448 (by decide +kernel)
theorem pos_b_8960 : ∀ i < 8960, 0 < B i := pos_more (n:=256) pos_b_8704 (by decide +kernel)
theorem pos_b_9216 : ∀ i < 9216, 0 < B i := pos_more (n:=256) pos_b_8960 (by decide +kernel)
theorem pos_b_9472 : ∀ i < 9472, 0 < B i := pos_more (n:=256) pos_b_9216 (by decide +kernel)
theorem pos_b_9728 : ∀ i < 9728, 0 < B i := pos_more (n:=256) pos_b_9472 (by decide +kernel)
theorem pos_b_9984 : ∀ i < 9984, 0 < B i := pos_more (n:=256) pos_b_9728 (by decide +kernel)
theorem pos_b_10240 : ∀ i < 10240, 0 < B i := pos_more (n:=256) pos_b_9984 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

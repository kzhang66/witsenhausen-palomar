/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck00_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem pos_b_2304 : ∀ i < 2304, 0 < B i := pos_more (n:=256) pos_b_2048 (by decide +kernel)
theorem pos_b_2560 : ∀ i < 2560, 0 < B i := pos_more (n:=256) pos_b_2304 (by decide +kernel)
theorem pos_b_2816 : ∀ i < 2816, 0 < B i := pos_more (n:=256) pos_b_2560 (by decide +kernel)
theorem pos_b_3072 : ∀ i < 3072, 0 < B i := pos_more (n:=256) pos_b_2816 (by decide +kernel)
theorem pos_b_3328 : ∀ i < 3328, 0 < B i := pos_more (n:=256) pos_b_3072 (by decide +kernel)
theorem pos_b_3584 : ∀ i < 3584, 0 < B i := pos_more (n:=256) pos_b_3328 (by decide +kernel)
theorem pos_b_3840 : ∀ i < 3840, 0 < B i := pos_more (n:=256) pos_b_3584 (by decide +kernel)
theorem pos_b_4096 : ∀ i < 4096, 0 < B i := pos_more (n:=256) pos_b_3840 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

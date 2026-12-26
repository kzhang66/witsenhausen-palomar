/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckPaid4

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem pos_b_10496 : ∀ i < 10496, 0 < B i := pos_more (n:=256) pos_b_10240 (by decide +kernel)
theorem pos_b_10752 : ∀ i < 10752, 0 < B i := pos_more (n:=256) pos_b_10496 (by decide +kernel)
theorem pos_b_11008 : ∀ i < 11008, 0 < B i := pos_more (n:=256) pos_b_10752 (by decide +kernel)
theorem pos_b_11264 : ∀ i < 11264, 0 < B i := pos_more (n:=256) pos_b_11008 (by decide +kernel)
theorem pos_b_11520 : ∀ i < 11520, 0 < B i := pos_more (n:=256) pos_b_11264 (by decide +kernel)
theorem pos_b_11776 : ∀ i < 11776, 0 < B i := pos_more (n:=256) pos_b_11520 (by decide +kernel)
theorem pos_b_11963 : ∀ i < 11963, 0 < B i := pos_more (n:=187) pos_b_11776 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

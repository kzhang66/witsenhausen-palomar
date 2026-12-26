/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock01

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked1792 : Checked row 1792 :=
  grow (n:=256) checked1536 (by decide +kernel)
theorem checked2048 : Checked row 2048 :=
  grow (n:=256) checked1792 (by decide +kernel)
theorem checked2304 : Checked row 2304 :=
  grow (n:=256) checked2048 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock05

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked4864 : Checked row 4864 :=
  grow (n:=256) checked4608 (by decide +kernel)
theorem checked5120 : Checked row 5120 :=
  grow (n:=256) checked4864 (by decide +kernel)
theorem checked5376 : Checked row 5376 :=
  grow (n:=256) checked5120 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

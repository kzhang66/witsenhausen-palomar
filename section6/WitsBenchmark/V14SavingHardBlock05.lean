/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock04

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked4096 : Checked row 4096 :=
  grow (n:=256) checked3840 (by decide +kernel)
theorem checked4352 : Checked row 4352 :=
  grow (n:=256) checked4096 (by decide +kernel)
theorem checked4608 : Checked row 4608 :=
  grow (n:=256) checked4352 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

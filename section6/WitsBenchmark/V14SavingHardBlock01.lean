/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock00

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked1024 : Checked row 1024 :=
  grow (n:=256) checked768 (by decide +kernel)
theorem checked1280 : Checked row 1280 :=
  grow (n:=256) checked1024 (by decide +kernel)
theorem checked1536 : Checked row 1536 :=
  grow (n:=256) checked1280 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

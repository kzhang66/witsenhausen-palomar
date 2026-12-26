/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock09

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked7936 : Checked row 7936 :=
  grow (n:=256) checked7680 (by decide +kernel)
theorem checked8192 : Checked row 8192 :=
  grow (n:=256) checked7936 (by decide +kernel)
theorem checked8448 : Checked row 8448 :=
  grow (n:=256) checked8192 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

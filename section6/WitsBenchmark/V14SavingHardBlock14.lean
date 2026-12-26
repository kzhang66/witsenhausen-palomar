/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock13

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked11008 : Checked row 11008 :=
  grow (n:=256) checked10752 (by decide +kernel)
theorem checked11264 : Checked row 11264 :=
  grow (n:=256) checked11008 (by decide +kernel)
theorem checked11520 : Checked row 11520 :=
  grow (n:=256) checked11264 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

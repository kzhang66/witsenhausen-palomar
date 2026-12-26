/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock03

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked3328 : Checked row 3328 :=
  grow (n:=256) checked3072 (by decide +kernel)
theorem checked3584 : Checked row 3584 :=
  grow (n:=256) checked3328 (by decide +kernel)
theorem checked3840 : Checked row 3840 :=
  grow (n:=256) checked3584 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

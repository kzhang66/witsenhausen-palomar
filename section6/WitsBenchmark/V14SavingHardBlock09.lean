/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock08

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked7168 : Checked row 7168 :=
  grow (n:=256) checked6912 (by decide +kernel)
theorem checked7424 : Checked row 7424 :=
  grow (n:=256) checked7168 (by decide +kernel)
theorem checked7680 : Checked row 7680 :=
  grow (n:=256) checked7424 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

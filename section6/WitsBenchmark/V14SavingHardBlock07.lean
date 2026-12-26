/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock06

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked5632 : Checked row 5632 :=
  grow (n:=256) checked5376 (by decide +kernel)
theorem checked5888 : Checked row 5888 :=
  grow (n:=256) checked5632 (by decide +kernel)
theorem checked6144 : Checked row 6144 :=
  grow (n:=256) checked5888 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

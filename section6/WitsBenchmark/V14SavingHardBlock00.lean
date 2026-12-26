/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardData_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked256 : Checked row 256 :=
  grow (n:=256) checked0 (by decide +kernel)
theorem checked512 : Checked row 512 :=
  grow (n:=256) checked256 (by decide +kernel)
theorem checked768 : Checked row 768 :=
  grow (n:=256) checked512 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

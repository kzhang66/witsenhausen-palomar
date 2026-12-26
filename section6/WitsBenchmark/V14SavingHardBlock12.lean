/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock11

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked9472 : Checked row 9472 :=
  grow (n:=256) checked9216 (by decide +kernel)
theorem checked9728 : Checked row 9728 :=
  grow (n:=256) checked9472 (by decide +kernel)
theorem checked9984 : Checked row 9984 :=
  grow (n:=256) checked9728 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

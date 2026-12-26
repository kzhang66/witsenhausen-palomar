/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock12

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked10240 : Checked row 10240 :=
  grow (n:=256) checked9984 (by decide +kernel)
theorem checked10496 : Checked row 10496 :=
  grow (n:=256) checked10240 (by decide +kernel)
theorem checked10752 : Checked row 10752 :=
  grow (n:=256) checked10496 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

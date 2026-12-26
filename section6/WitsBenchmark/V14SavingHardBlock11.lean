/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock10

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked8704 : Checked row 8704 :=
  grow (n:=256) checked8448 (by decide +kernel)
theorem checked8960 : Checked row 8960 :=
  grow (n:=256) checked8704 (by decide +kernel)
theorem checked9216 : Checked row 9216 :=
  grow (n:=256) checked8960 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

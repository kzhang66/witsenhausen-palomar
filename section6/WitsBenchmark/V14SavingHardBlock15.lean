/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock14

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked11776 : Checked row 11776 :=
  grow (n:=256) checked11520 (by decide +kernel)
theorem checked11963 : Checked row 11963 :=
  grow (n:=187) checked11776 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

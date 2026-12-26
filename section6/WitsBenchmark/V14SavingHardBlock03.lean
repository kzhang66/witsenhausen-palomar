/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock02

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked2560 : Checked row 2560 :=
  grow (n:=256) checked2304 (by decide +kernel)
theorem checked2816 : Checked row 2816 :=
  grow (n:=256) checked2560 (by decide +kernel)
theorem checked3072 : Checked row 3072 :=
  grow (n:=256) checked2816 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

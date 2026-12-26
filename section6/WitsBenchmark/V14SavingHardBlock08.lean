/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock07

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem checked6400 : Checked row 6400 :=
  grow (n:=256) checked6144 (by decide +kernel)
theorem checked6656 : Checked row 6656 :=
  grow (n:=256) checked6400 (by decide +kernel)
theorem checked6912 : Checked row 6912 :=
  grow (n:=256) checked6656 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard

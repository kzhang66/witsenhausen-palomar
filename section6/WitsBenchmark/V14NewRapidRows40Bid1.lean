/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GainTrace

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
set_option maxHeartbeats 380000000
set_option maxRecDepth 74000
set_option Elab.async false

def lower40_104 : Quote := ⟨40,104,40,1383505805528216832,1005167020930173986,830,364,96,119998183381895413760⟩
theorem lower40_104_ok : Good lower40_104 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack

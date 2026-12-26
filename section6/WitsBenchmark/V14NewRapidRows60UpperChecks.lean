/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Core

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60.UpperChecks
set_option maxHeartbeats 50000000
set_option maxRecDepth 54000
set_option Elab.async false
def high451 : Quote := ⟨45,79,40,1106804644422573056,553129554015075656,776,355,86,95820495652119838720⟩
def high452 : Quote := ⟨45,104,40,1222096794883257856,707864850087248839,798,362,90,114145802919501070336⟩
def high51 : Quote := ⟨50,79,40,1014570924054025344,389379605314763553,756,348,82,80437187808765722624⟩
theorem band65_10 :
    Band high451 65 28275 33425 250 1250 4230 := by decide +kernel
theorem band65_51 :
    Band high451 65 28275 33425 1275 1950 3376 := by decide +kernel
theorem band65_79 :
    Band high51 65 28275 33425 1975 2750 2914 := by decide +kernel
theorem band65_111 :
    Band high51 65 28275 33425 2775 3100 2489 := by decide +kernel
theorem band80_10 :
    Band high452 80 28275 33425 250 1475 4880 := by decide +kernel
theorem band80_60 :
    Band high452 80 28275 33425 1500 2100 3839 := by decide +kernel
theorem band80_85 :
    Band high452 80 28275 33425 2125 2450 3422 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60.UpperChecks

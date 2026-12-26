/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingOuterSelection

@[expose] public section

/-! ### V14SavingOuterChecks0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify0 : ∀ i : Fin 60, tested i 0 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify1 : ∀ i : Fin 60, tested i 1 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify2 : ∀ i : Fin 60, tested i 2 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

/-! ### V14SavingOuterChecks3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem verify3 : ∀ i : Fin 64, tested (i.val+60) 3 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end

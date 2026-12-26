/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingHDef

@[expose] public section

/-! ### V14SavingPureCheckR -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem small_0 : inspectAll (fun i => rTest (0+i)) 250 = true := by decide +kernel
theorem small_250 : inspectAll (fun i => rTest (250+i)) 250 = true := by decide +kernel
theorem small_500 : inspectAll (fun i => rTest (500+i)) 250 = true := by decide +kernel
theorem small_750 : inspectAll (fun i => rTest (750+i)) 250 = true := by decide +kernel
theorem small_1000 : inspectAll (fun i => rTest (1000+i)) 250 = true := by decide +kernel
theorem small_1250 : inspectAll (fun i => rTest (1250+i)) 250 = true := by decide +kernel
theorem small_1500 : inspectAll (fun i => rTest (1500+i)) 250 = true := by decide +kernel
theorem small_1750 : inspectAll (fun i => rTest (1750+i)) 250 = true := by decide +kernel
theorem small_2000 : inspectAll (fun i => rTest (2000+i)) 250 = true := by decide +kernel
theorem small_2250 : inspectAll (fun i => rTest (2250+i)) 250 = true := by decide +kernel
theorem small_2500 : inspectAll (fun i => rTest (2500+i)) 250 = true := by decide +kernel
theorem small_2750 : inspectAll (fun i => rTest (2750+i)) 250 = true := by decide +kernel
theorem small_3000 : inspectAll (fun i => rTest (3000+i)) 250 = true := by decide +kernel
theorem small_3250 : inspectAll (fun i => rTest (3250+i)) 250 = true := by decide +kernel
theorem small_3500 : inspectAll (fun i => rTest (3500+i)) 200 = true := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPureCheckRMax -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_285 : rateOK 479 2857651118063092224 926 1 2310 515492614062793623588146341860909 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

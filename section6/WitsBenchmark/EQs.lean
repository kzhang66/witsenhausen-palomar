/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQc_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem cs_0 : runN (fun l => chkSm 0 l) 11 = 0 := by decide +kernel
theorem cs_1 : runN (fun l => chkSm 1 l) 11 = 0 := by decide +kernel
theorem cs_2 : runN (fun l => chkSm 2 l) 11 = 0 := by decide +kernel
theorem cs_3 : runN (fun l => chkSm 3 l) 11 = 0 := by decide +kernel
theorem cs_4 : runN (fun l => chkSm 4 l) 11 = 0 := by decide +kernel
theorem cs_5 : runN (fun l => chkSm 5 l) 11 = 0 := by decide +kernel
theorem cs_6 : runN (fun l => chkSm 6 l) 11 = 0 := by decide +kernel
theorem cs_7 : runN (fun l => chkSm 7 l) 11 = 0 := by decide +kernel
theorem cs_8 : runN (fun l => chkSm 8 l) 11 = 0 := by decide +kernel
theorem cs_9 : runN (fun l => chkSm 9 l) 11 = 0 := by decide +kernel
theorem cs_10 : runN (fun l => chkSm 10 l) 11 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP

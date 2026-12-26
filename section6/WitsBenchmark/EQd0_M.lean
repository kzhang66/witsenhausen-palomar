/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQc_M

@[expose] public section

/-! ### EQd0 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_0 : runN (chk2 0) 48 = 0 := by decide +kernel
theorem c2_4 : runN (chk2 4) 48 = 0 := by decide +kernel
theorem c2_8 : runN (chk2 8) 48 = 0 := by decide +kernel
theorem c2_12 : runN (chk2 12) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd1 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_1 : runN (chk2 1) 48 = 0 := by decide +kernel
theorem c2_5 : runN (chk2 5) 48 = 0 := by decide +kernel
theorem c2_9 : runN (chk2 9) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd2 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_2 : runN (chk2 2) 48 = 0 := by decide +kernel
theorem c2_6 : runN (chk2 6) 48 = 0 := by decide +kernel
theorem c2_10 : runN (chk2 10) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd3 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_3 : runN (chk2 3) 48 = 0 := by decide +kernel
theorem c2_7 : runN (chk2 7) 48 = 0 := by decide +kernel
theorem c2_11 : runN (chk2 11) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

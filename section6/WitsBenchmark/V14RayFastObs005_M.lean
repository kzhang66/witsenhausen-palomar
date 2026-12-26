/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayFastData

@[expose] public section

/-! ### V14RayFastObs005 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs005_3750 : chunk (lowOK false) 3750 50 = true := by decide +kernel
theorem obs005_3800 : chunk (lowOK false) 3800 50 = true := by decide +kernel
theorem obs005_3850 : chunk (lowOK false) 3850 50 = true := by decide +kernel
theorem obs005_3900 : chunk (lowOK false) 3900 50 = true := by decide +kernel
theorem obs005_3950 : chunk (lowOK false) 3950 50 = true := by decide +kernel
theorem obs005_4000 : chunk (lowOK false) 4000 50 = true := by decide +kernel
theorem obs005_4050 : chunk (lowOK false) 4050 50 = true := by decide +kernel
theorem obs005_4100 : chunk (lowOK false) 4100 50 = true := by decide +kernel
theorem obs005_4150 : chunk (lowOK false) 4150 50 = true := by decide +kernel
theorem obs005_4200 : chunk (lowOK false) 4200 50 = true := by decide +kernel
theorem obs005_4250 : chunk (lowOK false) 4250 50 = true := by decide +kernel
theorem obs005_4300 : chunk (lowOK false) 4300 50 = true := by decide +kernel
theorem obs005_4350 : chunk (lowOK false) 4350 50 = true := by decide +kernel
theorem obs005_4400 : chunk (lowOK false) 4400 50 = true := by decide +kernel
theorem obs005_4450 : chunk (lowOK false) 4450 50 = true := by decide +kernel
theorem obs005 : Span (lowOK false) 3750 4500 :=
  (join (join (join (paid obs005_3750) (join (paid obs005_3800) (paid obs005_3850))) (join (join (paid obs005_3900) (paid obs005_3950)) (join (paid obs005_4000) (paid obs005_4050)))) (join (join (join (paid obs005_4100) (paid obs005_4150)) (join (paid obs005_4200) (paid obs005_4250))) (join (join (paid obs005_4300) (paid obs005_4350)) (join (paid obs005_4400) (paid obs005_4450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs006 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs006_4500 : chunk (lowOK false) 4500 50 = true := by decide +kernel
theorem obs006_4550 : chunk (lowOK false) 4550 50 = true := by decide +kernel
theorem obs006_4600 : chunk (lowOK false) 4600 50 = true := by decide +kernel
theorem obs006_4650 : chunk (lowOK false) 4650 50 = true := by decide +kernel
theorem obs006_4700 : chunk (lowOK false) 4700 50 = true := by decide +kernel
theorem obs006_4750 : chunk (lowOK false) 4750 50 = true := by decide +kernel
theorem obs006_4800 : chunk (lowOK false) 4800 50 = true := by decide +kernel
theorem obs006_4850 : chunk (lowOK false) 4850 50 = true := by decide +kernel
theorem obs006_4900 : chunk (lowOK false) 4900 50 = true := by decide +kernel
theorem obs006_4950 : chunk (lowOK false) 4950 50 = true := by decide +kernel
theorem obs006_5000 : chunk (lowOK false) 5000 50 = true := by decide +kernel
theorem obs006_5050 : chunk (lowOK false) 5050 50 = true := by decide +kernel
theorem obs006_5100 : chunk (lowOK false) 5100 50 = true := by decide +kernel
theorem obs006_5150 : chunk (lowOK false) 5150 50 = true := by decide +kernel
theorem obs006_5200 : chunk (lowOK false) 5200 50 = true := by decide +kernel
theorem obs006 : Span (lowOK false) 4500 5250 :=
  (join (join (join (paid obs006_4500) (join (paid obs006_4550) (paid obs006_4600))) (join (join (paid obs006_4650) (paid obs006_4700)) (join (paid obs006_4750) (paid obs006_4800)))) (join (join (join (paid obs006_4850) (paid obs006_4900)) (join (paid obs006_4950) (paid obs006_5000))) (join (join (paid obs006_5050) (paid obs006_5100)) (join (paid obs006_5150) (paid obs006_5200)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs007 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs007_5250 : chunk (lowOK false) 5250 50 = true := by decide +kernel
theorem obs007_5300 : chunk (lowOK false) 5300 50 = true := by decide +kernel
theorem obs007_5350 : chunk (lowOK false) 5350 50 = true := by decide +kernel
theorem obs007_5400 : chunk (lowOK false) 5400 50 = true := by decide +kernel
theorem obs007_5450 : chunk (lowOK false) 5450 50 = true := by decide +kernel
theorem obs007_5500 : chunk (lowOK false) 5500 50 = true := by decide +kernel
theorem obs007_5550 : chunk (lowOK false) 5550 50 = true := by decide +kernel
theorem obs007_5600 : chunk (lowOK false) 5600 50 = true := by decide +kernel
theorem obs007_5650 : chunk (lowOK false) 5650 50 = true := by decide +kernel
theorem obs007_5700 : chunk (lowOK false) 5700 50 = true := by decide +kernel
theorem obs007_5750 : chunk (lowOK false) 5750 50 = true := by decide +kernel
theorem obs007_5800 : chunk (lowOK false) 5800 50 = true := by decide +kernel
theorem obs007_5850 : chunk (lowOK false) 5850 50 = true := by decide +kernel
theorem obs007_5900 : chunk (lowOK false) 5900 50 = true := by decide +kernel
theorem obs007_5950 : chunk (lowOK false) 5950 50 = true := by decide +kernel
theorem obs007 : Span (lowOK false) 5250 6000 :=
  (join (join (join (paid obs007_5250) (join (paid obs007_5300) (paid obs007_5350))) (join (join (paid obs007_5400) (paid obs007_5450)) (join (paid obs007_5500) (paid obs007_5550)))) (join (join (join (paid obs007_5600) (paid obs007_5650)) (join (paid obs007_5700) (paid obs007_5750))) (join (join (paid obs007_5800) (paid obs007_5850)) (join (paid obs007_5900) (paid obs007_5950)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs008 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs008_6000 : chunk (lowOK false) 6000 50 = true := by decide +kernel
theorem obs008_6050 : chunk (lowOK false) 6050 50 = true := by decide +kernel
theorem obs008_6100 : chunk (lowOK false) 6100 50 = true := by decide +kernel
theorem obs008_6150 : chunk (lowOK false) 6150 50 = true := by decide +kernel
theorem obs008_6200 : chunk (lowOK false) 6200 50 = true := by decide +kernel
theorem obs008_6250 : chunk (lowOK false) 6250 50 = true := by decide +kernel
theorem obs008_6300 : chunk (lowOK false) 6300 50 = true := by decide +kernel
theorem obs008_6350 : chunk (lowOK false) 6350 50 = true := by decide +kernel
theorem obs008_6400 : chunk (lowOK false) 6400 50 = true := by decide +kernel
theorem obs008_6450 : chunk (lowOK false) 6450 50 = true := by decide +kernel
theorem obs008_6500 : chunk (lowOK false) 6500 50 = true := by decide +kernel
theorem obs008_6550 : chunk (lowOK false) 6550 50 = true := by decide +kernel
theorem obs008_6600 : chunk (lowOK false) 6600 50 = true := by decide +kernel
theorem obs008_6650 : chunk (lowOK false) 6650 50 = true := by decide +kernel
theorem obs008_6700 : chunk (lowOK false) 6700 50 = true := by decide +kernel
theorem obs008 : Span (lowOK false) 6000 6750 :=
  (join (join (join (paid obs008_6000) (join (paid obs008_6050) (paid obs008_6100))) (join (join (paid obs008_6150) (paid obs008_6200)) (join (paid obs008_6250) (paid obs008_6300)))) (join (join (join (paid obs008_6350) (paid obs008_6400)) (join (paid obs008_6450) (paid obs008_6500))) (join (join (paid obs008_6550) (paid obs008_6600)) (join (paid obs008_6650) (paid obs008_6700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs009 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs009_6750 : chunk (lowOK false) 6750 50 = true := by decide +kernel
theorem obs009_6800 : chunk (lowOK false) 6800 50 = true := by decide +kernel
theorem obs009_6850 : chunk (lowOK false) 6850 50 = true := by decide +kernel
theorem obs009_6900 : chunk (lowOK false) 6900 50 = true := by decide +kernel
theorem obs009_6950 : chunk (lowOK false) 6950 50 = true := by decide +kernel
theorem obs009_7000 : chunk (lowOK false) 7000 50 = true := by decide +kernel
theorem obs009_7050 : chunk (lowOK false) 7050 50 = true := by decide +kernel
theorem obs009_7100 : chunk (lowOK false) 7100 50 = true := by decide +kernel
theorem obs009_7150 : chunk (lowOK false) 7150 50 = true := by decide +kernel
theorem obs009_7200 : chunk (lowOK false) 7200 50 = true := by decide +kernel
theorem obs009_7250 : chunk (lowOK false) 7250 50 = true := by decide +kernel
theorem obs009_7300 : chunk (lowOK false) 7300 50 = true := by decide +kernel
theorem obs009_7350 : chunk (lowOK false) 7350 50 = true := by decide +kernel
theorem obs009_7400 : chunk (lowOK false) 7400 50 = true := by decide +kernel
theorem obs009_7450 : chunk (lowOK false) 7450 50 = true := by decide +kernel
theorem obs009 : Span (lowOK false) 6750 7500 :=
  (join (join (join (paid obs009_6750) (join (paid obs009_6800) (paid obs009_6850))) (join (join (paid obs009_6900) (paid obs009_6950)) (join (paid obs009_7000) (paid obs009_7050)))) (join (join (join (paid obs009_7100) (paid obs009_7150)) (join (paid obs009_7200) (paid obs009_7250))) (join (join (paid obs009_7300) (paid obs009_7350)) (join (paid obs009_7400) (paid obs009_7450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs100 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs100_0 : chunk (lowOK true) 0 50 = true := by decide +kernel
theorem obs100_50 : chunk (lowOK true) 50 50 = true := by decide +kernel
theorem obs100_100 : chunk (lowOK true) 100 50 = true := by decide +kernel
theorem obs100_150 : chunk (lowOK true) 150 50 = true := by decide +kernel
theorem obs100_200 : chunk (lowOK true) 200 50 = true := by decide +kernel
theorem obs100_250 : chunk (lowOK true) 250 50 = true := by decide +kernel
theorem obs100_300 : chunk (lowOK true) 300 50 = true := by decide +kernel
theorem obs100_350 : chunk (lowOK true) 350 50 = true := by decide +kernel
theorem obs100_400 : chunk (lowOK true) 400 50 = true := by decide +kernel
theorem obs100_450 : chunk (lowOK true) 450 50 = true := by decide +kernel
theorem obs100_500 : chunk (lowOK true) 500 50 = true := by decide +kernel
theorem obs100_550 : chunk (lowOK true) 550 50 = true := by decide +kernel
theorem obs100_600 : chunk (lowOK true) 600 50 = true := by decide +kernel
theorem obs100_650 : chunk (lowOK true) 650 50 = true := by decide +kernel
theorem obs100_700 : chunk (lowOK true) 700 50 = true := by decide +kernel
theorem obs100 : Span (lowOK true) 0 750 :=
  (join (join (join (paid obs100_0) (join (paid obs100_50) (paid obs100_100))) (join (join (paid obs100_150) (paid obs100_200)) (join (paid obs100_250) (paid obs100_300)))) (join (join (join (paid obs100_350) (paid obs100_400)) (join (paid obs100_450) (paid obs100_500))) (join (join (paid obs100_550) (paid obs100_600)) (join (paid obs100_650) (paid obs100_700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs101 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs101_750 : chunk (lowOK true) 750 50 = true := by decide +kernel
theorem obs101_800 : chunk (lowOK true) 800 50 = true := by decide +kernel
theorem obs101_850 : chunk (lowOK true) 850 50 = true := by decide +kernel
theorem obs101_900 : chunk (lowOK true) 900 50 = true := by decide +kernel
theorem obs101_950 : chunk (lowOK true) 950 50 = true := by decide +kernel
theorem obs101_1000 : chunk (lowOK true) 1000 50 = true := by decide +kernel
theorem obs101_1050 : chunk (lowOK true) 1050 50 = true := by decide +kernel
theorem obs101_1100 : chunk (lowOK true) 1100 50 = true := by decide +kernel
theorem obs101_1150 : chunk (lowOK true) 1150 50 = true := by decide +kernel
theorem obs101_1200 : chunk (lowOK true) 1200 50 = true := by decide +kernel
theorem obs101_1250 : chunk (lowOK true) 1250 50 = true := by decide +kernel
theorem obs101_1300 : chunk (lowOK true) 1300 50 = true := by decide +kernel
theorem obs101_1350 : chunk (lowOK true) 1350 50 = true := by decide +kernel
theorem obs101_1400 : chunk (lowOK true) 1400 50 = true := by decide +kernel
theorem obs101_1450 : chunk (lowOK true) 1450 50 = true := by decide +kernel
theorem obs101 : Span (lowOK true) 750 1500 :=
  (join (join (join (paid obs101_750) (join (paid obs101_800) (paid obs101_850))) (join (join (paid obs101_900) (paid obs101_950)) (join (paid obs101_1000) (paid obs101_1050)))) (join (join (join (paid obs101_1100) (paid obs101_1150)) (join (paid obs101_1200) (paid obs101_1250))) (join (join (paid obs101_1300) (paid obs101_1350)) (join (paid obs101_1400) (paid obs101_1450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs102 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs102_1500 : chunk (lowOK true) 1500 50 = true := by decide +kernel
theorem obs102_1550 : chunk (lowOK true) 1550 50 = true := by decide +kernel
theorem obs102_1600 : chunk (lowOK true) 1600 50 = true := by decide +kernel
theorem obs102_1650 : chunk (lowOK true) 1650 50 = true := by decide +kernel
theorem obs102_1700 : chunk (lowOK true) 1700 50 = true := by decide +kernel
theorem obs102_1750 : chunk (lowOK true) 1750 50 = true := by decide +kernel
theorem obs102_1800 : chunk (lowOK true) 1800 50 = true := by decide +kernel
theorem obs102_1850 : chunk (lowOK true) 1850 50 = true := by decide +kernel
theorem obs102_1900 : chunk (lowOK true) 1900 50 = true := by decide +kernel
theorem obs102_1950 : chunk (lowOK true) 1950 50 = true := by decide +kernel
theorem obs102_2000 : chunk (lowOK true) 2000 50 = true := by decide +kernel
theorem obs102_2050 : chunk (lowOK true) 2050 50 = true := by decide +kernel
theorem obs102_2100 : chunk (lowOK true) 2100 50 = true := by decide +kernel
theorem obs102_2150 : chunk (lowOK true) 2150 50 = true := by decide +kernel
theorem obs102_2200 : chunk (lowOK true) 2200 50 = true := by decide +kernel
theorem obs102 : Span (lowOK true) 1500 2250 :=
  (join (join (join (paid obs102_1500) (join (paid obs102_1550) (paid obs102_1600))) (join (join (paid obs102_1650) (paid obs102_1700)) (join (paid obs102_1750) (paid obs102_1800)))) (join (join (join (paid obs102_1850) (paid obs102_1900)) (join (paid obs102_1950) (paid obs102_2000))) (join (join (paid obs102_2050) (paid obs102_2100)) (join (paid obs102_2150) (paid obs102_2200)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs103 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs103_2250 : chunk (lowOK true) 2250 50 = true := by decide +kernel
theorem obs103_2300 : chunk (lowOK true) 2300 50 = true := by decide +kernel
theorem obs103_2350 : chunk (lowOK true) 2350 50 = true := by decide +kernel
theorem obs103_2400 : chunk (lowOK true) 2400 50 = true := by decide +kernel
theorem obs103_2450 : chunk (lowOK true) 2450 50 = true := by decide +kernel
theorem obs103_2500 : chunk (lowOK true) 2500 50 = true := by decide +kernel
theorem obs103_2550 : chunk (lowOK true) 2550 50 = true := by decide +kernel
theorem obs103_2600 : chunk (lowOK true) 2600 50 = true := by decide +kernel
theorem obs103_2650 : chunk (lowOK true) 2650 50 = true := by decide +kernel
theorem obs103_2700 : chunk (lowOK true) 2700 50 = true := by decide +kernel
theorem obs103_2750 : chunk (lowOK true) 2750 50 = true := by decide +kernel
theorem obs103_2800 : chunk (lowOK true) 2800 50 = true := by decide +kernel
theorem obs103_2850 : chunk (lowOK true) 2850 50 = true := by decide +kernel
theorem obs103_2900 : chunk (lowOK true) 2900 50 = true := by decide +kernel
theorem obs103_2950 : chunk (lowOK true) 2950 50 = true := by decide +kernel
theorem obs103 : Span (lowOK true) 2250 3000 :=
  (join (join (join (paid obs103_2250) (join (paid obs103_2300) (paid obs103_2350))) (join (join (paid obs103_2400) (paid obs103_2450)) (join (paid obs103_2500) (paid obs103_2550)))) (join (join (join (paid obs103_2600) (paid obs103_2650)) (join (paid obs103_2700) (paid obs103_2750))) (join (join (paid obs103_2800) (paid obs103_2850)) (join (paid obs103_2900) (paid obs103_2950)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs104 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs104_3000 : chunk (lowOK true) 3000 50 = true := by decide +kernel
theorem obs104_3050 : chunk (lowOK true) 3050 50 = true := by decide +kernel
theorem obs104_3100 : chunk (lowOK true) 3100 50 = true := by decide +kernel
theorem obs104_3150 : chunk (lowOK true) 3150 50 = true := by decide +kernel
theorem obs104_3200 : chunk (lowOK true) 3200 50 = true := by decide +kernel
theorem obs104_3250 : chunk (lowOK true) 3250 50 = true := by decide +kernel
theorem obs104_3300 : chunk (lowOK true) 3300 50 = true := by decide +kernel
theorem obs104_3350 : chunk (lowOK true) 3350 50 = true := by decide +kernel
theorem obs104_3400 : chunk (lowOK true) 3400 50 = true := by decide +kernel
theorem obs104_3450 : chunk (lowOK true) 3450 50 = true := by decide +kernel
theorem obs104_3500 : chunk (lowOK true) 3500 50 = true := by decide +kernel
theorem obs104_3550 : chunk (lowOK true) 3550 50 = true := by decide +kernel
theorem obs104_3600 : chunk (lowOK true) 3600 50 = true := by decide +kernel
theorem obs104_3650 : chunk (lowOK true) 3650 50 = true := by decide +kernel
theorem obs104_3700 : chunk (lowOK true) 3700 50 = true := by decide +kernel
theorem obs104 : Span (lowOK true) 3000 3750 :=
  (join (join (join (paid obs104_3000) (join (paid obs104_3050) (paid obs104_3100))) (join (join (paid obs104_3150) (paid obs104_3200)) (join (paid obs104_3250) (paid obs104_3300)))) (join (join (join (paid obs104_3350) (paid obs104_3400)) (join (paid obs104_3450) (paid obs104_3500))) (join (join (paid obs104_3550) (paid obs104_3600)) (join (paid obs104_3650) (paid obs104_3700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs105 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs105_3750 : chunk (lowOK true) 3750 50 = true := by decide +kernel
theorem obs105_3800 : chunk (lowOK true) 3800 50 = true := by decide +kernel
theorem obs105_3850 : chunk (lowOK true) 3850 50 = true := by decide +kernel
theorem obs105_3900 : chunk (lowOK true) 3900 50 = true := by decide +kernel
theorem obs105_3950 : chunk (lowOK true) 3950 50 = true := by decide +kernel
theorem obs105_4000 : chunk (lowOK true) 4000 50 = true := by decide +kernel
theorem obs105_4050 : chunk (lowOK true) 4050 50 = true := by decide +kernel
theorem obs105_4100 : chunk (lowOK true) 4100 50 = true := by decide +kernel
theorem obs105_4150 : chunk (lowOK true) 4150 50 = true := by decide +kernel
theorem obs105_4200 : chunk (lowOK true) 4200 50 = true := by decide +kernel
theorem obs105_4250 : chunk (lowOK true) 4250 50 = true := by decide +kernel
theorem obs105_4300 : chunk (lowOK true) 4300 50 = true := by decide +kernel
theorem obs105_4350 : chunk (lowOK true) 4350 50 = true := by decide +kernel
theorem obs105_4400 : chunk (lowOK true) 4400 50 = true := by decide +kernel
theorem obs105_4450 : chunk (lowOK true) 4450 50 = true := by decide +kernel
theorem obs105 : Span (lowOK true) 3750 4500 :=
  (join (join (join (paid obs105_3750) (join (paid obs105_3800) (paid obs105_3850))) (join (join (paid obs105_3900) (paid obs105_3950)) (join (paid obs105_4000) (paid obs105_4050)))) (join (join (join (paid obs105_4100) (paid obs105_4150)) (join (paid obs105_4200) (paid obs105_4250))) (join (join (paid obs105_4300) (paid obs105_4350)) (join (paid obs105_4400) (paid obs105_4450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs106 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs106_4500 : chunk (lowOK true) 4500 50 = true := by decide +kernel
theorem obs106_4550 : chunk (lowOK true) 4550 50 = true := by decide +kernel
theorem obs106_4600 : chunk (lowOK true) 4600 50 = true := by decide +kernel
theorem obs106_4650 : chunk (lowOK true) 4650 50 = true := by decide +kernel
theorem obs106_4700 : chunk (lowOK true) 4700 50 = true := by decide +kernel
theorem obs106_4750 : chunk (lowOK true) 4750 50 = true := by decide +kernel
theorem obs106_4800 : chunk (lowOK true) 4800 50 = true := by decide +kernel
theorem obs106_4850 : chunk (lowOK true) 4850 50 = true := by decide +kernel
theorem obs106_4900 : chunk (lowOK true) 4900 50 = true := by decide +kernel
theorem obs106_4950 : chunk (lowOK true) 4950 50 = true := by decide +kernel
theorem obs106_5000 : chunk (lowOK true) 5000 50 = true := by decide +kernel
theorem obs106_5050 : chunk (lowOK true) 5050 50 = true := by decide +kernel
theorem obs106_5100 : chunk (lowOK true) 5100 50 = true := by decide +kernel
theorem obs106_5150 : chunk (lowOK true) 5150 50 = true := by decide +kernel
theorem obs106_5200 : chunk (lowOK true) 5200 50 = true := by decide +kernel
theorem obs106 : Span (lowOK true) 4500 5250 :=
  (join (join (join (paid obs106_4500) (join (paid obs106_4550) (paid obs106_4600))) (join (join (paid obs106_4650) (paid obs106_4700)) (join (paid obs106_4750) (paid obs106_4800)))) (join (join (join (paid obs106_4850) (paid obs106_4900)) (join (paid obs106_4950) (paid obs106_5000))) (join (join (paid obs106_5050) (paid obs106_5100)) (join (paid obs106_5150) (paid obs106_5200)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs107 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs107_5250 : chunk (lowOK true) 5250 50 = true := by decide +kernel
theorem obs107_5300 : chunk (lowOK true) 5300 50 = true := by decide +kernel
theorem obs107_5350 : chunk (lowOK true) 5350 50 = true := by decide +kernel
theorem obs107_5400 : chunk (lowOK true) 5400 50 = true := by decide +kernel
theorem obs107_5450 : chunk (lowOK true) 5450 50 = true := by decide +kernel
theorem obs107_5500 : chunk (lowOK true) 5500 50 = true := by decide +kernel
theorem obs107_5550 : chunk (lowOK true) 5550 50 = true := by decide +kernel
theorem obs107_5600 : chunk (lowOK true) 5600 50 = true := by decide +kernel
theorem obs107_5650 : chunk (lowOK true) 5650 50 = true := by decide +kernel
theorem obs107_5700 : chunk (lowOK true) 5700 50 = true := by decide +kernel
theorem obs107_5750 : chunk (lowOK true) 5750 50 = true := by decide +kernel
theorem obs107_5800 : chunk (lowOK true) 5800 50 = true := by decide +kernel
theorem obs107_5850 : chunk (lowOK true) 5850 50 = true := by decide +kernel
theorem obs107_5900 : chunk (lowOK true) 5900 50 = true := by decide +kernel
theorem obs107_5950 : chunk (lowOK true) 5950 50 = true := by decide +kernel
theorem obs107 : Span (lowOK true) 5250 6000 :=
  (join (join (join (paid obs107_5250) (join (paid obs107_5300) (paid obs107_5350))) (join (join (paid obs107_5400) (paid obs107_5450)) (join (paid obs107_5500) (paid obs107_5550)))) (join (join (join (paid obs107_5600) (paid obs107_5650)) (join (paid obs107_5700) (paid obs107_5750))) (join (join (paid obs107_5800) (paid obs107_5850)) (join (paid obs107_5900) (paid obs107_5950)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs108 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs108_6000 : chunk (lowOK true) 6000 50 = true := by decide +kernel
theorem obs108_6050 : chunk (lowOK true) 6050 50 = true := by decide +kernel
theorem obs108_6100 : chunk (lowOK true) 6100 50 = true := by decide +kernel
theorem obs108_6150 : chunk (lowOK true) 6150 50 = true := by decide +kernel
theorem obs108_6200 : chunk (lowOK true) 6200 50 = true := by decide +kernel
theorem obs108_6250 : chunk (lowOK true) 6250 50 = true := by decide +kernel
theorem obs108_6300 : chunk (lowOK true) 6300 50 = true := by decide +kernel
theorem obs108_6350 : chunk (lowOK true) 6350 50 = true := by decide +kernel
theorem obs108_6400 : chunk (lowOK true) 6400 50 = true := by decide +kernel
theorem obs108_6450 : chunk (lowOK true) 6450 50 = true := by decide +kernel
theorem obs108_6500 : chunk (lowOK true) 6500 50 = true := by decide +kernel
theorem obs108_6550 : chunk (lowOK true) 6550 50 = true := by decide +kernel
theorem obs108_6600 : chunk (lowOK true) 6600 50 = true := by decide +kernel
theorem obs108_6650 : chunk (lowOK true) 6650 50 = true := by decide +kernel
theorem obs108_6700 : chunk (lowOK true) 6700 50 = true := by decide +kernel
theorem obs108 : Span (lowOK true) 6000 6750 :=
  (join (join (join (paid obs108_6000) (join (paid obs108_6050) (paid obs108_6100))) (join (join (paid obs108_6150) (paid obs108_6200)) (join (paid obs108_6250) (paid obs108_6300)))) (join (join (join (paid obs108_6350) (paid obs108_6400)) (join (paid obs108_6450) (paid obs108_6500))) (join (join (paid obs108_6550) (paid obs108_6600)) (join (paid obs108_6650) (paid obs108_6700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs109 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs109_6750 : chunk (lowOK true) 6750 50 = true := by decide +kernel
theorem obs109_6800 : chunk (lowOK true) 6800 50 = true := by decide +kernel
theorem obs109_6850 : chunk (lowOK true) 6850 50 = true := by decide +kernel
theorem obs109_6900 : chunk (lowOK true) 6900 50 = true := by decide +kernel
theorem obs109_6950 : chunk (lowOK true) 6950 50 = true := by decide +kernel
theorem obs109_7000 : chunk (lowOK true) 7000 50 = true := by decide +kernel
theorem obs109_7050 : chunk (lowOK true) 7050 50 = true := by decide +kernel
theorem obs109_7100 : chunk (lowOK true) 7100 50 = true := by decide +kernel
theorem obs109_7150 : chunk (lowOK true) 7150 50 = true := by decide +kernel
theorem obs109_7200 : chunk (lowOK true) 7200 50 = true := by decide +kernel
theorem obs109_7250 : chunk (lowOK true) 7250 50 = true := by decide +kernel
theorem obs109_7300 : chunk (lowOK true) 7300 50 = true := by decide +kernel
theorem obs109_7350 : chunk (lowOK true) 7350 50 = true := by decide +kernel
theorem obs109_7400 : chunk (lowOK true) 7400 50 = true := by decide +kernel
theorem obs109_7450 : chunk (lowOK true) 7450 50 = true := by decide +kernel
theorem obs109 : Span (lowOK true) 6750 7500 :=
  (join (join (join (paid obs109_6750) (join (paid obs109_6800) (paid obs109_6850))) (join (join (paid obs109_6900) (paid obs109_6950)) (join (paid obs109_7000) (paid obs109_7050)))) (join (join (join (paid obs109_7100) (paid obs109_7150)) (join (paid obs109_7200) (paid obs109_7250))) (join (join (paid obs109_7300) (paid obs109_7350)) (join (paid obs109_7400) (paid obs109_7450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastOps -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
def read (x k : Nat) := (x >>> (32*k)) % 4294967296
def left : Bool → Nat → Nat
  | false => read 0x7f13a5e07e078ea07cfca5507bf2eab07aea5ee079e301c078dcd30077d7d0c076d3fd3075d1587074cfe28073cf9b5072d0811071d294c070d5d7306fda48706edfe8806de6b6c06ceeb1a06bf7db606b0233f06a0dbb60691a71a068285460673765806647a58065591450646bb210637f7d50629475e061aa9d6060c1f3c05fda79005ef42cc05e0f0cf05d2b1c105c485a105b66c7005a8662e059a72b2058c921e
  | true => read 0x7f4617607e39e0407d2ed7f07c24fe707b1c52307a14d380790e83b0780962b0770570907602acd0750115807400ad1073017380720368d071068cf0700addb06f105cc06e170ab06d1ee7906c27f3406b322c806a3d9330694a28b06857ed306766e09066770250658850b0649acdf063ae7a2062c3554061d95f6060f095a06008fab05f228ec05e3d51c05d5943c05c7662805b94af705ab42b7059d4d66058f6b06
def weight : Nat → Nat
  | 0 => 25426628016
  | 1 => 24924132522
  | 2 => 24431470849
  | 3 => 23948452480
  | 4 => 23474890552
  | 5 => 23010601788
  | 6 => 22555406421
  | 7 => 22109128139
  | 8 => 21671594008
  | 9 => 21242634416
  | _ => 0
def goal : Bool → Nat → Nat → Nat
  | false, 0 => read 0x33bd2e003589db0037617d00394430003b3210003d2b34003f2fb700413faf00435b37004582660047b5540049f419004c3eca004e957d0050f84b005367450055e28300586a1a005afe1d005d9ea200604bba0063057c0065cbf900689f41006b7f6c006e6c86007166a500746ddb00778237007aa3c9007dd2a300810ed30084586b0087af7d008b1418008e8643009206190095939e00992ee9009cd80300a08ef900a453dd00a826bb00ac079f00aff69700b3f3b000b7fef700bc187900c0403c00c4765200c8baca00cd0da500d16efb00d5decc00da5d2a00deea2200e385b400e82ff300ece8ea00f1b0a000f6872100fb6c76010060a8010563c2010a75cd010f96d40114c6e1011a05f4011f541f0124b16e012a1ddc012f998101352458013abe77014067d70146208e014be89c0151c0090157a6e1015d9d2c0163a2ea0169b827016fdcec01761140017c55280182a8ad01890bd5018f7ea70196012a019c936501a3356001a9e71901b0a89f01b779f801be5b2c01c54c3701cc4d2801d35e0801da7ed001e1af9401e8f04f01f0411001f7a1d201ff12a902069388020e24870215c59e021d76d70225383d022d09cc0234eb8a023cdd830244dfb9024cf231025514e9025d47ed02658b42026ddeec027642ee027eb74f02873c11028fd13a029876ce02a12cd202a9f34a02b2ca3b02bbb1a802c4a99802cdb20e02d6cb0602dff48d02e92ea802f2795b02fbd4a603054088030ebd1103184a430321e813032b9696033555cd033f25ae034906500352f7a8035cf9c003670c9d0371303c037b64a90385a9dd038fffe7039a66c103a4de7203af670203ba006703c4aab703cf65e203da31f703e50efe03effce603fafbc304060b9a04112c60041c5e1f0427a0df0432f4a2043e59600449cf23045555f10460edcd046c96b7047850b104841bb9048ff7d9049be51204a7e36804b3f2dd04c0137304cc452d04d8880d04e4dc1504f1414904fdb7aa050a3f3b0516d7fe052381f705303d27053d09910549e7380556d61f0563d6470570e7b3057e0a66058b3e63059883a705a5da3505b3421205c0bb4305ce45ca05dbe1a905e98ed905f74d6206051d49
  | false, 1 => read 0x33f68b0035c4a300379db4003981d9003b712e003d6bcc003f71cc004183450043a0520045c9090047fd82004a3dd6004c8a19004ee260005146c60053b75b005634370058bd6f005b5317005df5420060a40600635f750066279f0068fc9b006bde79006ecd4d0071c9250074d2170077e831007b0b85007e3c2300817a1b0084c57e00881e5d008b84c1008ef8bf00927a65009609c20099a6e0009d51d400a10aa900a4d16900a8a62500ac88eb00b079c600b478c600b885f100bca15800c0cb0900c5030e00c9496f00cd9e4100d2018300d6734c00daf39f00df828900e4201800e8cc5500ed874800f250fb00f7297b00fc10d10101070701060c27010b20360110434201157554011ab677012006ad01256604012ad488013052360135df26013b7b50014126ca0146e194014cabb70152853f01586e32015e669101646e6c016a85c80170acac0176e320017d292901837ed00189e41a0190590f0196ddb7019d721701a4163801aaca2001b18dcf01b8615001bf44ae01c637eb01cd3b0801d44e1501db711001e2a40201e9e6f301f139e301f89cdd02000fe4020792fd020f26350216c980021e7cf502264096022e145b0235f857023dec8d0245f102024e05b402562aac025e5ff10266a587026efb73027761b9027fd85d02885f640290f6d202999eac02a256f602ab1fb502b3f8ee02bce2a402c5dcdd02cee79e02d802e402e12eb702ea6b1e02f3b81e02fd15b9030683ea031002c10319924403233267032ce33b0336a4c6034076fa034a59ef03544d9d035e520a0368673e03728d33037cc3f803870b84039163e7039bcd1a03a6472603b0d21003bb6dd103c61a7d03d0d80503dba67703e685db03f1762203fc775f040789940412acbc041de0dc042925fd04347c21043fe345044b5b6a0456e49c04627edb046e2a2a0479e68b0485b3fa04919280049d822004a982de04b594ba04c1b7b904cdebdc04da312504e6879804f2ef3604ff6803050bf20005188d30052539960531f734053ec60d054ba6230558977905659a110572adef057fd314058d097f059a513105a7aa3105b5148305c2902805d01d2405ddbb7405eb6b1605f92c150606fe75
  | false, 2 => read 0x3430100035ff930037da150039bfae003bb079003dac92003fb40f0041c7090043e59b00460fda004845df004a87c1004cd596004f2f7300519571005407a30056861c005910f6005ba842005e4c150060fc830063b99f0066837800695a28006c3dba006f2e4700722bda0075368700784e61007b7377007ea5d90081e599008532c700888d6e008bf5a1008f6b720092eee800968019009a1f11009dcbdb00a1868900a54f2800a925c400ad0a6b00b0fd2900b4fe0b00b90d1f00bd2a7300c1560d00c58ffd00c9d85200ce2f0e00d2944800d7080000db8a4a00e01b3000e4bab500e968ea00ee25d900f2f18b00f7cc0b00fcb5620101ad9a0106b4bd010bcad50110efec01162404011b672e0120b97401261ad8012b8b6701310b2a01369a25013c38660141e5f30147a2d1014d6f0e01534aad015935b5015f303201653a2a016b53a501717ca80177b53a017dfd640184552c018abc9b019133b40197ba7f019e510501a4f74b01abad5a01b2733801b948e401c02e6a01c723d501ce292201d53e5b01dc638a01e398aa01eaddd101f232f001f9982202010d5a020892ac021028160217cd9c021f834b02274921022f1f230237055c023efbd102470280024f196f025740a7025f782d0267c00502701833027880bb0280f9a3028982ee02921ca1029ac6c102a3815102ac4c5802b527d802be13d702c7105a02d01d6502d93af802e2691702eba7ca02f4f71702fe57020307c782031148a8031ada7b03247cf0032e30150337f3f40341c87b034badc40355a3c7035faa890369c2130373ea5f037e237c03886d600392c81b039d33a803a7b00e03b23d5303bcdb6f03c78a7603d24a5c03dd1b2b03e7fcec03f2ef9303fdf32e040907c204142d4d041f63cc042aab4e043603d404416d5c044ce7e4045873790464101b046fbdce047b7c9504874c6e04932d5a049f1f6104ab228504b736ca04c35c3104cf92bc04dbda6f04e8334c04f49d550501188d050da4f6051a42930526f1660533b172054082b9054d653e055a590405675e0c0574745b05819bed058ed4c5059c1eea05a97a5e05b6e72305c4653d05d1f4ad05df956a05ed478205fb0af80608dfcf
  | false, 3 => read 0x3469c100363ab0003816a10039fdaf003beff0003ded85003ff67f00420afb00442b12004656da00488e6b004ad1dc004d2143004f7cb50051e44b0054581a0056d833005964ae005bfd9e005ea31900615532006413f90066df840069b7e7006c9d2e006f8f7100728ec200759b2d0078b4c6007bdb9e007f0fc60082514e0085a0410088fcb4008c66b9008fde55009363a20096f6a5009a9774009e461b00a202a300a5cd1d00a9a59900ad8c2100b180c300b5838d00b9948900bdb3c100c1e14700c61d2800ca676500cec01900d3273f00d79cef00dc212f00e0b40800e5558800ea05bb00eec4a800f3925800f86ed800fd5a300102546b01075d90010c75ac01119cc70116d2ed011c182301216c700126cfe5012c42800131c45401375561013cf5b60142a5530148644b014e329d015410510159fd75015ffa0f01660623016c21b701724cd601788788017ed1d201852bbc018b954d01920e8c01989781019f302d01a5d89a01ac90cf01b358d501ba30b201c1186101c80ff601cf177601d62edb01dd563901e48d8c01ebd4e101f32c3701fa939b02020b090209929402112a300218d1f1022089db022851e602302a250238129b02400b4b0248143402502d63025856db026090a20268dabb0271352b02799ff602821b21028aa6b0029342a8029bef0d02a4abe402ad793202b656fa02bf454202c8440d02d1536202da734402e3a3ae02ece4ad02f6364702ff988003090b5003128ec6031c22e80325c7b0032f7d260339435703431a32034d01cf0356fa270361033e036b1d1e037547c0037f83340389cf7103942c85039e9a6b03a9192a03b3a8cb03be494203c8faa403d3bce703de901303e9743103f4693803ff6f31040a86240415ae100420e6f0042c30d204378bb90442f7a7044e7492045a02890465a18f047151a6047d12d10488e5120494c86604a0bcd304acc25f04b8d90b04c500da04d139cf04dd83eb04e9df3204f64ba60502c949050f581e051bf8270528a96705356be105423f96054f248a055c1abf0569223805763af3058364f30590a03c059decd305ab4aba05b8b9f405c63a8205d3cc5d05e16f8f05ef241e05fcea0b060ac158
  | false, 4 => read 0x34a39d003675f900385359003a3bdc003c2f94003e2ea40040391c00424f1b004470b700469e080048d725004b1c26004d6d1f004fca28005233560054a8c200572a7a0059b896005c532c005efa500061ae1300646e8600673bc3006a15d7006cfcd6006ff0d00072f1db0076000500791b5f007c43fa007f79e50082bd3200860df000896c32008cd801009051710093d88f00976d6a009b100d009ec08c00a27ef200a64b4c00aa25a700ae0e1100b2049500b6094200ba1c2400be3d4900c26cbb00c6aa8400caf6b700cf515400d3ba7300d8321300dcb84900e14d1d00e5f09600eaa2c000ef63a800f4335700f911d600fdff300102fb6e0108069a010d20bf011249e10117820c011cc94d01221fa901278526012cf9d701327db5013810d9013db33a014364f1014925fb014ef6620154d632015ac5720160c4210166d24e016cf00101731d3f01795a11017fa67c01860288018c6e3b0192e99e019974b601a00f8b01a6ba2301ad747f01b43eac01bb18b201c2029301c8fc5201d005fe01d71f9501de492001e582a901eccc2b01f425b801fb8f4c020308f2020a92b002122c840219d67f0221909d02295ae40231355f0239201302411afa024926220251419002596d480261a94f0269f5a90272525b027abf6902833cd6028bcaa9029468e7029d179202a5d6af02aea64302b7865302c076e302c977f802d2899702dbabc402e4de7b02ee21c702f775ad0300da34030a4f550313d519031d6b8c032712a60330ca6d033a92f003446c1f034e560f035850bc03625c28036c785f0376a5570380e322038b31b70395912303a0016303aa827c03b5147703bfb74903ca6b0703d52fa703e0052f03eaebaa03f5e3100400eb67040c04b904172f0704226a47042db68a043913d20444822104500171045b91cc046733350472e5b0047ea940048a7de6049663a404a25a7804ae626b04ba7b7e04c6a5b604d2e11304df2d9904eb8b4a04f7fa2805047a3605110b76051dadec052a6199053726800543fca40550e407055ddcab056ae690057801b705852e2805926be3059fbaed05ad1b4705ba8cf305c80ff005d5a43d05e349e405f100e805fec94c060ca306
  | false, 5 => read 0x34dda50036b16d0038903e003a7a33003c6f65003e6fef00407be7004293690044b68b0046e5640049200e004b669f004db92b005017ca005282920054f99900577cf1005a0cb1005ca8ec005f51b8006207240064c94600679834006a73fa006d5cb100705263007355270076650f00798229007cac86007fe4370083294c00867bd60089dbe3008d49800090c4c300944db10097e461009b88e0009f3b3500a2fb7500a6c9ac00aaa5e600ae903200b2889b00b68f2f00baa3fb00bec70700c2f86300c7381e00cb863900cfe2cd00d44dd900d8c77200dd4f9d00e1e66500e68bd800eb400000f002e600f4d49300f9b51300fea46d0103a2ad0108afdc010dcc050112f73101183169011d7ab00122d31701283aa5012db15f013337530138cc82013e70fc014424c50149e7e2014fba6401559c4c015b8d9f01618e6b01679eb6016dbe870173ede5017a2cd601807b620186d98f018d47650193c4eb019a522701a0ef2101a79be001ae586b01b524bf01bc00ec01c2ecfb01c9e8e801d0f4bf01d8108a01df3c4101e677fc01edc3b001f51f7201fc8b3702040715020b930402132f12021adb4702229799022a641c023240d3023a2dbf02422ae2024a3848025255f5025a83ed0262c234026b10d002736fc1027bdf0f02845ebf028ceed702958f59029e404c02a701b102afd38c02b8b5e402c1a8bc02caac1a02d3c00202dce47a02e6198002ef5f1702f8b54a03021c1e030b939003151ba3031eb46503285dd1033217ea033be2be0345be41034faa850359a7870363b548036dd3d40378032303824345038c94320396f5f603a1688f03abec0203b6805803c1258403cbdb9d03d6a29a03e17a7f03ec635703f75d1c040267d2040d83820418b0310423edd2042f3c75043a9c1e04460ccf04518e84045d21410468c50e047479ed04803fe1048c16ec0497ff1104a3f84f04b002a804bc1e2404c84ac304d4888904e0d77804ed379204f9a8db05062b540512bf00051f63e2052c19fc0538e1500545b9e20552a3b4055f9ec3056cab140579c8ac0586f78d059437ba05a1893605aeec0305bc602005c9e58a05d77c4c05e5246805f2dde20600a8b8060e84e4
  | false, 6 => read 0x3517d90036ed0d0038cd4e003ab8b8003caf63003eb1680040bedf0042d7e40044fc8c00472cef00496926004bb147004e05660050659c0052d1fd00554aa10057cf9a005a60fc005cfedd005fa95000626067006524380067f4d7006ad250006dbcbc0070b42a0073b8a90076ca4d0079e927007d154800804ebe0083959d0086e9f0008a4bc7008dbb36009138460094c30c00985b8f009c01e3009fb61600a3783200a7484600ab266000af128e00b30cdc00b7155400bb2c0400bf50fb00c3844600c7c5e800cc15f900d0747800d4e17c00d95d0500dde72600e27fea00e7275700ebdd7700f0a25800f5760300fa588200ff49df01044a240109595a010e77880113a4b80118e0f8011e2c50012386bf0128f05a012e69240133f12601398868013f2ef50144e4cf014aaa0701507e9d0156629a015c5609016258f201686b5a016e8d470174bec1017affd10181507d0187b0cd018e20c80194a073019b2fd301a1cef201a87dd601af3c8801b60b0c01bce96201c3d79901cad5b901d1e3ba01d901b201e02f9d01e76d8501eebb6e01f6195f01fd875b0205056e020c9392021431da021be04102239ece022b6d8c02334c7f023b3ba202433b03024b4aa702536a93025b9acb0263db51026c2c2a02748d5c027cfeed028580e1028e133c0296b603029f693b02a82ce802b1010d02b9e5ac02c2dacc02cbe07302d4f6a502de1d6702e754bb02f09c9e02f9f51e03035e3f030cd80103166263031ffd750329a9330333659d033d32c30347109a0350ff30035afe8703650e9d036f2f7f037961240383a39d038df6e103985afe03a2cff003ad55bc03b7ec6d03c293f403cd4c6803d815c203e2f00303eddb3803f8d75c0403e46f040f027f041a318d042571900430c293043c249d044797af04531bca045eb0ea046a571a04760e5d0481d6b5048db02504999aaf04a5965504b1a31804bdc0fb04c9f00204d6303004e2818904eee40d04fb57c00507dca4051472bb05211a09052dd290053a9c52054777510554638b05616108056e6fc9057b8fd10588c123059603c105a357af05b0bcef05be337605cbbb5405d9548a05e6ff1c05f4bb0c0602884d061066f0
  | false, 7 => read 0x355236003728d900390a8b003af769003cef8e003ef30d0041020500431c8d004542bc004774a90049b26c004bfc1e004e51d10050b39e0053219800559bd900582272005ab578005d54fe006001190062b9dc00657f5e006851ab006b30da006e1cfb0071162200741c5f00772fc0007a505b007d7e3f0080b97c008402200087583c008abbe2008e2d1f0091ac01009538980098d2f5009c7b1e00a0312900a3f52100a7c71400aba70e00af951d00b3914d00b79bac00bbb44800bfdb2900c4105a00c853f000cca5ea00d1066000d5755000d9f2d200de7eeb00e319a200e7c30800ec7b2500f1420400f617ae00fafc2d00ffef8b0104f1d1010a030a010f23400114527d011990c2011ede2101243aa40129a647012f21220134ab32013a4489013fed240145a517014b6c620151430d01572924015d1eb0016323b101693831016f5c3b01758fd4017bd303018225d001888842018efa5f01957c2e019c0db801a2aefe01a9600801b020e001b6f18d01bdd21201c4c27201cbc2bd01d2d2f001d9f31301e1233301e8634701efb36701f7138601fe83ba020603fd020d945a021534db021ce5750224a63d022c77360234585f023c49be02444b5c024c5d3f02547f6a025cb1df0264f4a2026d47bb0275ab30027e1f030286a33a028f37d90297dce502a0926202a9585502b22ec202bb15ab02c40d1402cd150302d62d7f02df568b02e8902c02f1da5c02fb35280304a097030e1ca90317a95a032146ba032af4cb0334b385033e82fd0348632703525411035c55bc0366682703708b5f037abf5a0385042b038f59c60399c03b03a4378603aebfab03b958b703c4029803cebd6703d9891e03e465ba03ef534c03fa51d004056141041081af041bb31c0426f581043248e4043dad4f044922c20454a941046040c5046be9580477a2fe04836dbb048f4990049b367f04a7348b04b343b704bf640304cb957304d7d80a04e42bcb04f090b904fd06d605098e24051626a70522d061052f8b54053c5781054934e9055623920563237d057034ad057d5726058a8ae90597cff905a5265805b28e0205c006fc05cd914d05db2cf805e8d9ff05f6985c060468120612492c
  | false, 8 => read 0x358cbd003764ce003947f4003b3646003d2fe4003f34e000414558004361640045891a0047bc910049fbe2004c4724004e9e6b005101d0005371640055ed410058757b005b0a23005dab5000605914006313840065dab50068aeb2006b8f98006e7d6d0071784c0074804500779568007ab7c4007de76a0081246b00846ed70087c6bf008b2c33008e9f3c00921ff30095ae5b00994a8b009cf49100a0ac7500a4724800a8461800ac27f300b017e400b415fa00b8224100bc3cc000c0658a00c49cac00c8e22900cd361700d1987900d6096300da88d500df16e200e3b39500e85ef700ed190e00f1e1e800f6b99000fba00f01009570010599bc010aacf9010fcf3201150073011a40c7011f902f0124eeb9012a5c71012fd9550135657b013b00dd0140ab9001466595014c2ef4015207b90157efeb015de78a0163eea5016a054201702b6a01766122017ca6710182fb5f01895ff2018fd43101965823019cebd101a38f4001aa427501b1057301b7d84701bebaf901c5ad8601ccaffa01d3c26001dae4af01e216fd01e9594401f0ab9401f80de701ff8051020702c6020e955b0216380e021deae20225ade5022d811702356477023d581302455bef024d701002559477025dc92802660e2b026e63860276c93b027f3f510287c5cb02905cae029903fe02a1bbc102aa83f902b35cad02bc45e102c53f9202ce49ca02d7648f02e08fe602e9cbd202f3185002fc75690305e325030f61870318f08603229036032c4099033601a3033fd36c0349b5eb0353a927035dad270367c1e60371e774037c1dc5038664ec0390bcdf039b25ac03a59f5003b029cf03bac53503c5717003d02e9a03dafcae03e5dba603f0cb9503fbcc770406de4604120112041d34de042879a50433cf69043f3634044aae08045636e90461d0d3046d7bc9047937d3048504f30490e32d049cd28104a8d2f404b4e48604c1073b04cd3b1504d9801404e5d63e04f23d9604feb61d050b3fd60517dac5052486e905314445053e12dc054af2b20557e3c90564e6230571f9c3057f1eab058c54de05999c5f05a6f52b05b45f4405c1dab105cf677605dd059505eab50e05f875d90606480606142b96
  | false, 9 => read 0x35c7700037a0ef00398588003b7550003d7067003f76e0004188d90043a6690045cfa6004804a7004a4586004c925a004eeb35005150310053c16000563eda0058c8b4005b5f00005e01d30060b14100636d5e0066363c00690bec006bee84006ede130071daab0074e45f0077fb3f007b1f5c007e50c600818f8e0084dbc400883579008b9cb5008f119100929415009624570099c25a009d6e3500a127f500a4efa700a8c55600aca91100b09ae300b49adb00b8a90500bcc57000c0f02600c5292e00c9709e00cdc67800d22acf00d69da600db1f1100dfaf1700e44dbe00e8fb1700edb72b00f2820300f75baa00fc442901013b8a010641d7010b571b01107b5f0115aea7011af0ff012042760125a30c012b12ce013091c501361ff6013bbd6e01416a330147264a014cf1c20152cc9e0158b6e2015eb09d0164b9d5016ad2900170fad6017732ac017d7a1b0183d129018a37dd0190ae3f01973454019dca2501a46fb801ab251601b1ea4101b8bf3c01bfa41601c698d501cd9d7201d4b20201dbd68501e30aff01ea4f7b01f1a3f801f9088202007d1c020801c8020f969602173b7a021ef0890226b5c6022e8b2c023670c8023e66a102466cba024e83180256a9b9025ee0a9026727ed026f7f880277e77f02805fd70288e894029181bb029a2b5002a2e55702abafd502b48ad002bd764b02c6724802cf7ec902d89bd702e1c97702eb07ae02f4567b02fdb5e0030725e90310a69a031a37e90323d9e8032d8c9c03374ff703412412034b08e40354fe73035f04c803691bdb037343bf037d7c650387c5e30392202d039c8b5203a7074f03b1942603bc31e703c6e07d03d1a00103dc707203e751c603f2441103fd475204085b7f041380a9041eb6d40429fdfd043556200440bf4c044c39820457c4c404636113046f0e6c047accda04869c5e04927cfc049e6eb604aa718e04b6858704c2aaa204cee0e404db284d04e780e104f3eaa305006593050cf1b605198f0d05263d9c0532fd64053fce69054cb0ac0559a4300566a8f90573bf080580e660058e1f04059b68f305a8c42b05b630b605c3ae9605d13dcf05dede6205ec904605fa53860608282806160e2f
  | true, 0 => read 0x3427af0035f70d0037d1690039b6df003ba784003da37a003faad10041bda80043dc150046063100483c12004a7dd0004ccb83004f253b00518b180053fd2500567b7d00590635005b9d60005e41110060f15d0063ae590066781200694ea0006c3214006f228100721ff400752a840078423f007b6737007e997c0081d91e0085262e008880ba008be8d0008f5e850092e1e0009672f8009a11d2009dbe8300a1791800a5419e00a9182100acfcaf00b0ef5500b4f01f00b8ff1c00bd1c5700c147de00c581b600c9c9f500ce209c00d285c200d6f96600db7b9d00e00c6e00e4abe000e95a0300ee16e000f2e28100f7bcf000fca63701019e5e0106a571010bbb7a0110e0820116148e011b57a90120a9e101260b39012b7bbb0130fb7301368a62013c28990141d61b014792ef014d5f2301533ab8015925b8015f202d01652a1e016b439101716c8e0177a519017ded3d01844501018aac6b019123800197aa48019e40ca01a4e70d01ab9d1901b262f601b938a001c01e2601c7139101ce18de01d52e1701dc534801e3886901eacd9201f222b401f987e90200fd240208827a021017e90217bd74021f732902273905022f0f0e0236f54d023eebc90246f281024f0978025730b9025f68480267b02902700862027870f50280e9e70289733e02920cfe029ab72a02a371c802ac3cdc02b5186b02be047a02c7010c02d00e2702d92bc802e259f702eb98bd02f4e81c02fe48160307b8aa031139e5031acbcc03246e53032e218e0337e57e0341ba1d034b9f7e03559594035f9c700369b40e0373dc74037e15a603885fa70392ba77039d262203a7a29f03b2300103bcce3703c77d5703d23d5e03dd0e4603e7f02103f2e2ec03fde6a20408fb52041420ff041f579e042a9f3d0435f7e10441618c044cdc3a045867ee046404b1046fb285047b716c0487416a04932280049f14ab04ab17f404b72c5d04c351e904cf889a04dbd07304e8297704f493a805010f08050d9b99051a395f0526e85c0533a89305407a06054d5cb7055a50a9056755dc05746c500581940d058ecd14059c176805a9730d05b6e00305c45e4b05d1ede105df8ed105ed411d05fb04c80608d9cc
  | true, 1 => read 0x34615c0036322500380df10039f4da003be6f7003de466003fed3c004201950044218800464d2c00488498004ac7e5004d172b004f72790051d9ee00544d970056cd8e005959e8005bf2b7005e981000614a07006408b00066d4190069ac5c006c9183006f83a8007282d800758f240078a89e007bcf59007f0362008244cd008593a60088effb008c59e2008fd165009356950096e97e009a8a34009e38bd00a1f52c00a5bf8e00a997f000ad7e6000b172e900b5759b00b9868100bda5a300c1d31200c60edc00ca590500ceb1a200d318b400d78e5200dc127c00e0a54200e546b100e9f6d100eeb5ab00f3834900f85fb700fd4b000102452c01074e42010c664e01118d5a0116c371011c089b01215cda0126c041012c32d20131b4980137459a013ce5e40142957701485466014e22ad015400590159ed75015fea060165f612016c119f01723cb801787763017ec1a801851b8d018b85190191fe5401988745019f1fef01a5c85801ac808b01b3488f01ba206b01c1081a01c7ffae01cf072f01d61e9401dd45f301e47d4801ebc49f01f31bf701fa835f0201fad00209825f02111a000218c1c5022079b5022841c702301a0b02380288023ffb410248043202501d68025846e9026080b90268cadb027125560279902b02820b62028a96fd02933301029bdf7302a49c5702ad69b202b6478902bf35e002c834bc02d1442102da640f02e3948a02ecd59c02f6274802ff89920308fc7403127ffe031c14360325b90e032f6e9b033934df03430bd0034cf3850356ebef0360f520036b0f14037539d2037f755a0389c1b303941edd039e8ce103a90bb703b39b7403be3c0603c8ed8103d3afe503de832a03e9676203f45c8c03ff62a0040a79af0415a1bc0420dabe042c24be04377fc20442ebcf044e68e30459f6fa0465962004714658047d07a40488da070494bd8304a0b21a04acb7c904b8ce9a04c4f68e04d12fa904dd79eb04e9d55904f641f40502bfbf050f4ebd051beeef0528a05a053562fe054236df054f1bff055c125c056919fb057632e005835d0e05909887059de54e05ab436505b8b2cf05c6338205d3c58d05e168f205ef1db505fce3d4060abb47
  | true, 2 => read 0x349b3400366d6900384aa5003a3301003c2697003e258000402fd5004245b000446728004694550048cd4d004b122a004d6302004fbfe6005228f400549e3a00571fd00059adcb005c4840005eef410061a2e40064633800673052006a0a48006cf125006fe5010072e5ee0075f3f800790f33007c37b0007f6d7f0082b0ae0086014f00895f73008ccb290090447b0093cb7f0097603d009b02c7009eb32c00a2717900a63db800aa17fa00ae004b00b1f6b900b5fb4e00ba0e1800be2f2500c25e8300c69c3500cae85100cf42da00d3abe500d8237000dca99300e13e5500e5e1b900ea93d100ef54a700f4244500f902b300fdeffc0102ec2a0107f746010d115c01123a710117728d011cb9bf012210100127757f012cea2301326df60138010d013da3650143551101491611014ee66f0154c636015ab56d0160b4140166c23a016cdfe501730d1d017949e9017f964e0185f255018c5e040192d96201996477019fff4801a6a9de01ad643801b42e6301bb086701c1f24801c8ec0601cff5b201d70f4a01de38d701e5726001ecbbe501f4157501fb7f0c0202f8b6020a827802121c500219c6500221807402294ac10231254202390ffc02410aec0249161b0251319102595d52026199620269e5c602724282027aaf9a02832d14028bbaf30294593c029d07f302a5c71e02ae96c002b776de02c0677e02c968a202d27a5102db9c8e02e4cf5402ee12b102f766ab0300cb45030a40750313c64e031d5cd5032704000330bbdd033a847503445db8034e47c00358428003624e06036c6a50037697640380d544038b23f503958377039ff3d503aa750403b5071b03bfaa0903ca5ddf03d522a003dff84203eaded703f5d6610400ded3040bf841041722ac04225e11042daa71043907d704447645044ff5bd045b8638046727c20472da5e047e9e0f048a72d7049658b804a24fb604ae57d104ba710904c69b6604d2d6e904df239504eb816c04f7f072050470a805110212051da4b0052a588805371d990543f3e80550db71055dd43c056ade4b0577f9a10585263f0592642a059fb36305ad13ee05ba85c205c808e905d59d6905e3434305f0fa7c05fec308060c9cf2
  | true, 3 => read 0x34d5370036a8d900388785003a7154003c6663003e66c60040729b004289f90044acf70046dbad00491632004b5c9e004daf0900500d830052782a0054ef0e00577243005a01e0005c9dfa005f46a40061fbf20064bdf200678cbf006a6866006d50fc0070468f00734935007658fe007975fa007ca039007fd7cc00831cc300866f2f0089cf22008d3ca20090b7c90094409c0097d732009b7b93009f2dd000a2edf600a6bc1400aa983600ae826800b27ab900b6813500ba95e900beb8e100c2ea2500c729c900cb77d000cfd44e00d43f4600d8b8cc00dd40e200e1d79700e67cf800eb310e00eff3e200f4c57e00f9a5ed00fe9537010393660108a085010dbc9e0112e7bb011821e6011d6b1f0122c37901282afb012da1a7013327910138bcb3013e6123014414e00149d7f5014faa6d01558c4c015b7d9701617e5b01678e9e016dae680173ddbf017a1cab01806b310186c959018d372a0193b4ab019a41e401a0deda01a78b9701ae482001b5147201bbf09e01c2dcac01c9d89901d0e47001d8003c01df2bf401e667b101edb36601f50f2b01fc7af30203f6d5020b82c802131eda021acb140222876c022a53f4023230b2023a1da502421ad0024a283e025245f3025a73f30262b244026b00e902735fe6027bcf3f02844efb028cdf1e02957fad029e30ac02a6f21c02afc40502b8a66b02c1995202ca9cc002d3b0b902dcd54102e60a5402ef4ffe02f8a64403020d2b030b84ab03150cd3031ea5aa03284f2703320956033bd4400345afd7034f9c32035999470363a722036dc5c20377f52c03823563038c866b0396e84603a15afd03abde8603b672f703c1184003cbce7103d6959003e16d8d03ec567f03f7506804025b39040d77050418a3d00423e197042f3058043a901f044600ee045182c8045d15aa0468b99704746e97048034ac048c0bd90497f42004a3ed8404aff80604bc13aa04c8406f04d47e5a04e0cd7004ed2db104f99f21050621c20512b597051f5aa3052c10e60538d8630545b11b05529b13055f964d056ca2cb0579c0910586efa105942ffd05a181a905aee49f05bc58e405c9de8005d7757405e51dc405f2d76c0600a26a060e7ecb
  | true, 4 => read 0x350f640036e4740038c491003aafd4003ca65c003ea83a0040b58e0042ce6f0044f2f30047233300495f44004ba741004dfb3f00505b500052c790005540120057c4e6005a5626005cf3e6005f9e3900625530006518df0067e95e006ac6b7006db1040070a8500073acb10076be370079dcf3007d08f50080424e0083890e0086dd47008a3f00008dae5200912b480094b5f100984e5a009bf495009fa8ad00a36aae00a73aa800ab18aa00af04bf00b2fef500b7075700bb1df000bf42cf00c3760400c7b79000cc078a00d065f600d4d2e500d94e5a00ddd86800e2711900e7187100ebce7f00f0934f00f566e800fa495700ff3aa301043ad7010949fe010e681f011395400118d170011e1cba0123771d0128e0ab012e59690133e15e01397896013f1f180144d4e8014a9a1601506ea201565296015c45fd016248de01685b3f016e7d240174ae98017aefa1018140480187a093018e108901949030019b1f8d01a1bea801a86d8a01af2c3901b5fabc01bcd91001c3c74701cac56601d1d36701d8f16001e01f4c01e75d3501eeab2101f6091401fd77140204f52b020c83520214219e021bd00b02238e9d022b5d6102333c5b023b2b8502432aed024b3a9902535a8d025b8acd0263cb5e026c1c4102747d7d027cef1902857118028e037f0296a653029f599802a81d5202b0f18102b9d62f02c2cb5e02cbd11502d4e75702de0e2a02e7458c02f08d8102f9e61303034f48030cc9190316538f031feeb603299a8503335704033d24420347022b0350f0d9035af04303650072036f216803795328038395b7038de91703984d4903a2c25a03ad483c03b7df0703c286ab03cd3f3803d808b303e2e30d03edce5c03f8caa20403d7d3040ef5fe041a2528042565510430b672043c189904478bca04531006045ea54e046a4b9e047603020481cb7c048da50d04998fba04a58b8404b1986d04bdb67804c9e5a804d625fe04e2777c04eeda2704fb4e020507d30e0514694e052110c4052dc971053a935905476e7f05545ae50561588e056e677c057b87b20588b9330595fc0005a3501a05b0b57e05be2c3605cbb44605d94dae05e6f87305f4b487060281fc061060d4
  | true, 5 => read 0x3549bb00372039003901c9003aee80003ce680003ee9db0040f8af004313130045391e00476ae70049a886004bf213004e47a50050a94d0053172600559145005817bb005aaa9e005d4a04005ff5fe0062aea0006573ff0068462e006b253b006e113d00710a4600741061007723a5007a4421007d71e70080ad060083f59000874b8e008aaf16008e203900919efd00952b7b0098c5ba009c6dca00a023bb00a3e79a00a7b97400ab995600af874c00b3836300b78daa00bba62e00bfccfa00c4021400c8459200cc977900d0f7d800d566b500d9e42400de702700e30acc00e7b41f00ec6c2b00f132f800f6089100faecff00ffe04c0104e2820109f3ab010f13d2011442ff01198138011ece8801242afd01299695012f116201349b68013a34b3013fdd430145952c014b5c6c0151330e0157191d015d0ea00163139801692811016f4c1401757fa6017bc2d00182159701887804018eea1c01956be7019bfd6d01a29eb101a94fb801b0108d01b6e13901bdc1bd01c4b21c01cbb26601d2c29a01d9e2be01e112de01e852f401efa31601f7033801fe736f0205f3b6020d84160215249b021cd53b02249608022c670702344837023c399d02443b43024c4d2d02546f5f025ca1df0264e4ac026d37cf02759b4d027e0f2b0286936d028f28180297cd3102a082bb02a948bb02b21f3502bb062a02c3fda202cd05a102d61e2d02df474a02e880fa02f1cb3a02fb26190304919b030e0dbc03179a81032137f7032ae6180334a4e9033e7477034854b4035245b6035c4774036659f803707d44037ab15a0384f640038f4bf70399b28203a429eb03aeb22703b94b4c03c3f54b03ceb03203d97c0a03e458c103ef466c03fa4510040554a004107529041ba6b20426e93d04323cbf043da147044916d904549d7704603524046bddd8047797a00483627e048f3e74049b2b8604a729b604b3390504bf597804cb8b0f04d7cdce04e421b704f086cc04fcfd110509848605161d300522c711052f822a053c4e8005492c1305561ae705631aff05702c5d057d4f03058a82f40597c83105a51eb605b2868d05bfffb805cd8a3b05db261805e8d34905f691d2060461bd0612430c
  | true, 6 => read 0x35843e00375c2a00393f2b003b2d59003d26d1003f2ba900413bfe004357e600457f770047b2ca0049f1f7004c3d15004e943a0050f77a005366ed0055e2a800586ac0005aff47005da05200604df4006308420065cf510068a330006b83f3006e71aa00716c6b0074744600778947007aab85007ddb0e008117f3008462410087ba0b008b1f63008e9250009212eb0095a13800993d4e009ce73800a09f0100a464bb00a8387200ac1a3400b00a0d00b4080a00b8143900bc2ea300c0575500c48e6000c8d3c900cd27a000d189ef00d5fac300da7a2100df081c00e3a4bc00e8500900ed0a0e00f1d2d600f6aa6d00fb90db0100862b01058a67010a9d97010fbfc00114f0f2011a3137011f80930124df0f012a4cbb012fc992013555ad013af10301409bac014655a6014c1efb0151f7b70157dfdf015dd7750163de890169f51f01701b40017650f1017c963b0182eb2301894fb0018fc3eb019647d9019cdb8201a37eee01aa322101b0f51d01b7c7ef01beaaa001c59d2c01cc9fa001d3b20601dad45501e206a501e948ee01f09b3f01f7fd9501ff70030206f27a020e8513021627cb021ddaa402259dac022d70e50235544b023d47ee02454bd1024d5ff90255846b025db9240265fe31026e53950276b955027f2f750287b5fb02904ce90298f44602a1ac1502aa745b02b34d1d02bc365c02c5301c02ce3a6402d7553902e080a102e9bc9e02f3092a02fc66560305d425030f52960318e1aa0322816f032c31e20335f303033fc4e30349a77303539ac8035d9edb0367b3b30371d955037c0fc1038656fd0390af0c039b17ef03a591b103b01c4603bab7c503c5641f03d0216103daef9403e5cea803f0beb103fbbfb10406d1a10411f489041d287104286d5b0433c33f043f2a28044aa21b04562b1b0461c52a046d704504792c700484f9b20490d80d049cc78404a8c81a04b4d9d004c0fca904cd30a804d975cf04e5cc2104f2339f04feac4d050b362e0517d14305247d8f05313b15053e09d7054ae9d80557db1a0564dda10571f16e057f1684058c4ce60599948c05a6ed8205b457cb05c1d36a05cf606005dcfeae05eaae4d05f86f4c060641ad06142572
  | true, 7 => read 0x35beed0037984700397cb9003b6c5f003d674e003f6da500417f7a00439ce50045c5fe0047fadc004a3b96004c8845004ee0ff005145d70053b6e40056343c0058bdf4005b541f005df6d00060a61c0063621700662ad600690064006be2de006ed24b0071cec40074d85a0077ef1c007b131b007e4467008183100084cf28008828bf008b8fe1008f04a00092870a0096172d0099b517009d60d900a11a7f00a4e21600a8b7ab00ac9b4d00b08d0900b48ce900b89afb00bcb74d00c0e1ee00c51ae000c9623800cdb7fe00d21c3f00d68f0300db105b00dfa04a00e43edf00e8ec2600eda82800f272ef00f74c8400fc34f201012c4301063280010b47b301106be801159f23011ae16d012032d40125935f012b03130130820001361024013bad9101415a4a01471657014ce1c60152bc970158a6d3015ea0860164a9b6016ac2690170eaa801772278017d69e00183c0e9018a279801909df501972406019db9d301a45f6301ab14be01b1d9e701b8aee001bf93b901c6887701cd8d1401d4a1a501dbc62801e2faa301ea3f2101f193a001f8f82d02006cc90207f179020f864a02172b34021ee0470226a589022e7af702366099023e567802465c99024e72ff025699a9025ed0a2026717ee026f6f930277d79502804ff70288d8c0029171f2029a1b9302a2d5a702aba03302b47b3c02bd66c502c662ce02cf6f5e02d88c7d02e1ba2e02eaf87702f4475102fda6c9030716e5031097a6031a29080323cb1c032d7de10337415303411584034afa680354f00f035ef67703690da40373359b037d6e5d0387b7f003921256039c7d9103a6f9ac03b1869a03bc247203c6d32703d192c403dc635203e744c403f2372903fd3a8604084ed50413741b041eaa620429f1ac043549f20440b33c044c2d900457b8f204635562046f02e4047ac17204869118049271d8049e63b504aa66b004b67acc04c2a00c04ced67304db1e0204e776bc04f3e0a405005bbc050ce806051985860526343e0532f430053fc55f054ca7cd05599b7e0566a0730573b6af0580de35058e16ff059b611605a8bc7e05b6293905c3a74b05d136b505ded76d05ec898105fa4cf5060821cb061607ff
  | true, 8 => read 0x35f9c70037d48f0039ba74003bab91003da7f9003fafcd0041c3240043e21200460cb30048431c004a8564004cd3a5004f2df3005194630054070b005686010059115a005ba928005e4d800060fe760063bc1e0066868b00695dcc006c41f8006f33200072315200753ca300785523007b7ae3007eadf30081ee6400853c46008897a6008c0095008f77260092fb5e00968d57009a2d18009ddab000a1962f00a55fa200a9371600ad1c9800b1103500b511fb00b921f600bd403200c16cb700c5a79900c9f0de00ce489400d2aec500d7238000dba6c700e038ae00e4d93f00e9888000ee467c00f3133f00f7eed200fcd9410101d2950106dad7010bf20d0111184401164d88011b91e00120e54e012647e5012bb9a801313aa00136cad8013c6a56014219200147d746014da4c7015381ad01596e04015f69d20165751d016b8fe90171ba430177f430017e3db8018496e1018affb4019178360198006f019e985f01a5401401abf79301b2bee601b9960d01c07d0c01c773f401ce7ac301d5917e01dcb83401e3eedc01eb358d01f28c3b01f9f2fe020169ca0208f0b1021087b502182ed6021fe6230227ad9d022f854102376d1f023f653b02476d99024f86370257af1f025fe858026831e402708bca0278f60d028170b20289fbbd02929732029b431802a3ff7102accc4302b5a99102be976202c795b602d0a48f02d9c3f702e2f3f202ec348602f585af02fee772030859db0311dced031b709d03251500032eca1603388fd80342665b034c4d920356458c03604e49036a67c903749217037ecd2d03891917039375d5039de36703a861db03b2f12203bd915303c8426403d3045b03ddd74503e8bb1303f3afd403feb58f0409cc3d0414f3e204202c87042b76300436d0d904423c83044db938045946fb0464e5ce047095b3047c56a7048828b104940bd604a0001704ac057804b81bfa04c443a104d07c6f04dcc66604e9218804f58dd905020b5b050e9a10051b39fb0527eb1e0534ad7c05418118054e65f3055b5c120568637505757c210582a610058fe149059d2dd105aa8baa05b7fad705c57b5b05d30d3105e0b05b05ee64e405fc2acd060a02190617eab9
  | true, 9 => read 0x3634cd003811040039f85b003beaed003de8d1003ff223004206fa0044276d0046539600488b8b004acf61004d1f34004f7b170051e31f005457620056d7f6005964f0005bfe62005ea46100615702006416580066e2710069bb67006ca146006f9427007294130075a1200078bb5f007be2e1007f17b5008259ed0085a997008906c1008c7180008fe9dc00936feb009703b4009aa54c009e54c000a2121800a5dd6700a9b6b900ad9e1c00b1939d00b5974900b9a92700bdc94900c1f7bc00c6348800ca7fbb00ced96100d3418400d7b82e00dc3d6f00e0d14d00e573d200ea250c00eee50400f3b3c500f8915800fd7dc70102791b0107835f010c9c9e0111c4df0116fc26011c4285012198050126fca3012c70760131f37b013785c5013d27520142d83401489869014e67ff01544700015a357101603354016640b7016c5da001728a180178c624017f11cb01856d15018bd808019252ac0198dd08019f772301a620ff01acdaa401b3a41c01ba7d6f01c1669b01c85fab01cf68aa01d6819101ddaa7301e4e34e01ec2c2c01f3851001faee03020267040209f02302118958021932b20220ec380228b5e502308fc5023879df0240743702487ecd025099a80258c4ce0261004602694c120271a839027a14bd028291a4028b1ef20293bcab029c6ad402a5297202adf88902b6d81f02bfc83602c8c8d502d1d9f702dafba802e42ded02ed70cb02f6c4430300285203099d0703132268031cb86703265f19033016820339de940343b768034da0f203579b3f0361a64f036bc2240375eec703802c33038a7a740394d988039f497203a9ca3e03b45bde03befe6903c9b1d403d4762703df4b6b03ea319603f528b4040030cb040b49d9041673db0421aedf042cfae7043857f20443c5fc044f4513045ad5370466766c047228b4047dec0f0489c07d0495a60504a19cac04ada47204b9bd5a04c5e76804d2229d04de6efb04eacc8704f73b400503bb2c05104c4b051ceea00529a22f053666f905433d010550244a055d1cd6056a26a8057741bd05846e190591abc2059efabb05ac5b0505b9cca405c74f9805d4e3db05e2897905f0407605fe08d4060be28b0619cda1
  | _, _ => fun _ => 0
def center : Bool → Nat → Nat → Nat
  | false, 0 => fun k => (0x156b15601555154a153f1535152a15201516150c150214f814ef14e514dc14d214c914c014b714ae14a5149c1494148b1483147a1472146a146214591452144a1442143a1432142b1423141c1415140d140613ff13f813f113ea13e313dc13d513cf13c813c213bb13b513ae13a813a1139b1395138f13891383137d13771371136b13651360135a1354134f13491343133e13381333132e13281323131e13191313130e1309130412ff12fa12f512f012eb12e612e112dd12d812d312ce12ca12c512c112bc12b712b312ae12aa12a512a1129d129812941290128b12871283127f127a12761272126e126a12661262125e125a12561252124e124a12461242123f123b12371233122f122c122812241220121d121912161212120e120b12071204120011fd11f911f611f211ef11eb11e811e511e111de11db11d711d411d111cd11ca11c711c411c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117711741171116e116c1169116611631160115d115b11581155 >>> (16*k)) % 65536
  | false, 1 => fun k => (0x156c15611557154c15411537152c15221518150e150414fa14f114e714de14d414cb14c214b914b014a7149e1496148d1485147c1474146c1464145c1454144c1444143c1435142d1426141e141714101409140113fa13f313ec13e513df13d813d113cb13c413be13b713b113aa13a4139e13981391138b1385137f13791374136e13681362135c13571351134c13461341133b13361330132b13261320131b13161311130c1307130212fd12f812f312ee12e912e412df12db12d612d112cd12c812c312bf12ba12b612b112ad12a812a4129f129b12971292128e128a12861282127d127912751271126d126912651261125d125912551251124d124912451241123e123a12361232122f122b122712231220121c121912151211120e120a12071203120011fc11f911f511f211ee11eb11e811e411e111de11da11d711d411d011cd11ca11c711c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117711741172116f116c1169116611631161115e115b1158 >>> (16*k)) % 65536
  | false, 2 => fun k => (0x156e15631558154e15431539152e1524151a1510150614fc14f314e914e014d614cd14c414bb14b214a914a11498148f1487147f1476146e1466145e1456144e1446143f143714301428142114191412140b140413fd13f613ef13e813e113da13d413cd13c713c013ba13b313ad13a713a0139a1394138e13881382137c13761370136a1365135f13591354134e13491343133e13381333132e13281323131e13191314130f1309130412ff12fa12f612f112ec12e712e212dd12d912d412cf12cb12c612c212bd12b812b412b012ab12a712a2129e129a12951291128d128912841280127c127812741270126c126812641260125c125812541250124c124812441241123d123912351232122e122a12261223121f121b121812141211120d120a1206120311ff11fc11f811f511f111ee11eb11e711e411e111dd11da11d711d311d011cd11ca11c611c311c011bd11ba11b711b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117811751172116f116c1169116711641161115e115b >>> (16*k)) % 65536
  | false, 3 => fun k => (0x15701565155a15501545153b15301526151c1512150814fe14f514eb14e214d814cf14c614bd14b414ab14a3149a1492148914811479147014681460145814501449144114391432142a1423141c1414140d140613ff13f813f113ea13e413dd13d613d013c913c213bc13b613af13a913a3139d13971390138a1384137f13791373136d13671362135c13561351134b13461340133b13361330132b13261321131b13161311130c1307130212fd12f812f312ef12ea12e512e012dc12d712d212ce12c912c412c012bb12b712b212ae12aa12a512a1129c129812941290128b12871283127f127b12771273126f126b12671263125f125b12571253124f124b124712441240123c123812341231122d122912261222121e121b121712141210120d12091206120211ff11fb11f811f411f111ee11ea11e711e411e011dd11da11d611d311d011cd11c911c611c311c011bd11ba11b711b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117e117b117811751172116f116c116a116711641161115f >>> (16*k)) % 65536
  | false, 4 => fun k => (0x15721567155c15511547153c15321528151e1514150a150014f714ed14e414db14d114c814bf14b614ae14a5149c1494148b1483147b1473146b1463145b1453144b1443143c1434142d1425141e141714101409140213fb13f413ed13e613df13d913d213cb13c513bf13b813b213ac13a5139f13991393138d13871381137b13751370136a1364135f13591353134e13481343133e13381333132e13291323131e13191314130f130a1305130012fb12f612f112ed12e812e312de12da12d512d012cc12c712c312be12ba12b512b112ac12a812a4129f129b12971293128e128a12861282127e127a12761272126d126912651262125e125a12561252124e124a12461243123f123b123712341230122c122912251221121e121a121712131210120c12091205120211fe11fb11f711f411f111ed11ea11e711e311e011dd11d911d611d311d011cd11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611841181117e117b1178117511721170116d116a116711641162 >>> (16*k)) % 65536
  | false, 5 => fun k => (0x15741569155e15531549153e1534152a15201516150c150214f914ef14e614dd14d314ca14c114b814b014a7149e1496148e1485147d1475146d1465145d1455144d1446143e1437142f1428142014191412140b140413fd13f613ef13e813e213db13d413ce13c713c113bb13b413ae13a813a2139c13961390138a1384137e13781372136d13671361135c13561351134b13461340133b13361330132b13261321131c13171312130d1308130312fe12f912f412ef12eb12e612e112dc12d812d312cf12ca12c512c112bc12b812b412af12ab12a612a2129e129a12951291128d128912851281127d127812741270126c126812641261125d125912551251124d124912461242123e123a12371233122f122c122812241221121d121a12161213120f120c12081205120111fe11fa11f711f411f011ed11ea11e611e311e011dd11d911d611d311d011cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b119811951192118f118c118a118711841181117e117b1178117611731170116d116a11681165 >>> (16*k)) % 65536
  | false, 6 => fun k => (0x1576156b15601555154b15401536152c15221518150e150414fb14f114e814df14d514cc14c314bb14b214a914a1149814901487147f1477146f1467145f145714501448144014391431142a1423141c1414140d140613ff13f813f213eb13e413de13d713d013ca13c413bd13b713b113aa13a4139e13981392138c13861380137b1375136f13691364135e13591353134e13481343133e13381333132e13291324131e13191314130f130a1305130112fc12f712f212ed12e912e412df12db12d612d112cd12c812c412bf12bb12b612b212ae12a912a512a1129c129812941290128c12881283127f127b12771273126f126b126712631260125c125812541250124c124912451241123d123a12361232122f122b122712241220121d121912161212120f120b12081204120111fd11fa11f711f311f011ed11e911e611e311e011dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b1198119511931190118d118a118711841181117e117b1179117611731170116d116b1168 >>> (16*k)) % 65536
  | false, 7 => fun k => (0x1577156c15621557154d15421538152e1524151a1510150614fd14f314ea14e114d814cf14c614bd14b414ab14a3149a1492148a14811479147114691461145a1452144a1443143b1434142c1425141e141714101409140213fb13f413ed13e713e013d913d313cc13c613c013b913b313ad13a713a1139b1395138f13891383137d13771372136c13661361135b13561350134b13461340133b13361331132b13261321131c13171312130d1308130312fe12fa12f512f012eb12e712e212dd12d912d412d012cb12c712c212be12b912b512b112ac12a812a4129f129b12971293128f128a12861282127e127a12761272126e126a12661262125f125b12571253124f124b124812441240123d123912351232122e122a122712231220121c121912151212120e120b12071204120011fd11fa11f611f311f011ec11e911e611e311df11dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b1199119611931190118d118a118711841181117f117c1179117611731171116e116b >>> (16*k)) % 65536
  | false, 8 => fun k => (0x1579156e15641559154e1544153a15301526151c1512150814ff14f514ec14e314da14d114c814bf14b614ad14a5149c1494148c1484147c1474146c1464145c1454144d1445143e1436142f1428142014191412140b140413fd13f713f013e913e213dc13d513cf13c913c213bc13b613af13a913a3139d13971391138b13861380137a1374136f13691364135e13591353134e13481343133e13381333132e13291324131f131a13151310130b1306130112fc12f812f312ee12e912e512e012db12d712d212ce12c912c512c012bc12b812b312af12ab12a612a2129e129a12961291128d128912851281127d127912751271126d126912651261125e125a12561252124e124b124712431240123c123812351231122d122a12261223121f121c121812151211120e120a12071203120011fd11f911f611f311ef11ec11e911e611e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a2119f119c1199119611931190118d118a118711851182117f117c1179117711741171116e >>> (16*k)) % 65536
  | false, 9 => fun k => (0x157b15701565155b15501546153c15321528151e1514150a150114f714ee14e514dc14d314ca14c114b814b014a7149f1496148e1486147e1476146e1466145e1457144f1447144014381431142a1423141c1415140e1407140013f913f213ec13e513de13d813d113cb13c513be13b813b213ac13a613a0139a1394138e13881382137d13771371136c13661361135b13561350134b13461340133b13361331132c13271322131d13181313130e1309130412ff12fa12f612f112ec12e812e312de12da12d512d112cc12c812c312bf12bb12b612b212ae12a912a512a1129d129812941290128c128812841280127c127812741270126c126812641261125d125912551251124e124a12461242123f123b123812341230122d122912261222121f121b121812141211120d120a12061203120011fc11f911f611f211ef11ec11e911e511e211df11dc11d911d511d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118b118811851182117f117c117a117711741171 >>> (16*k)) % 65536
  | true, 0 => fun k => (0x156e15631558154e15431538152e1524151a1510150614fc14f214e914e014d614cd14c414bb14b214a914a01498148f1487147e1476146e1466145e1456144e1446143f1437142f1428142114191412140b140413fd13f613ef13e813e113da13d413cd13c613c013b913b313ad13a613a0139a1394138e13881382137c13761370136a1365135f13591354134e13491343133e13381333132e13281323131e13191314130e1309130412ff12fa12f612f112ec12e712e212dd12d912d412cf12cb12c612c212bd12b912b412b012ab12a712a2129e129a12951291128d128912841280127c127812741270126c126812641260125c125812541250124c124812441241123d123912351232122e122a12271223121f121c121812141211120d120a1206120311ff11fc11f811f511f211ee11eb11e711e411e111dd11da11d711d411d011cd11ca11c711c311c011bd11ba11b711b411b111ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117e117b117811751172116f116c116a116711641161115e115c >>> (16*k)) % 65536
  | true, 1 => fun k => (0x15701565155a154f1545153a15301526151c1512150814fe14f514eb14e214d814cf14c614bd14b414ab14a3149a1491148914811478147014681460145814501449144114391432142a1423141c1414140d140613ff13f813f113ea13e313dd13d613cf13c913c213bc13b613af13a913a3139d13961390138a1384137e13791373136d13671362135c13561351134b13461340133b13361330132b13261321131b13161311130c1307130212fd12f812f312ef12ea12e512e012dc12d712d212ce12c912c412c012bb12b712b212ae12aa12a512a1129d129812941290128b12871283127f127b12771273126f126b12671263125f125b12571253124f124b124712441240123c123812351231122d122912261222121f121b121712141210120d12091206120211ff11fb11f811f511f111ee11ea11e711e411e011dd11da11d711d311d011cd11ca11c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611841181117e117b1178117511721170116d116a116711641162115f >>> (16*k)) % 65536
  | true, 2 => fun k => (0x15721567155c15511547153c15321528151e1514150a150014f714ed14e414da14d114c814bf14b614ad14a5149c1494148b1483147b1472146a1462145a1453144b1443143c1434142d1425141e141714101408140113fa13f413ed13e613df13d913d213cb13c513be13b813b213ab13a5139f13991393138d13871381137b13751370136a1364135f13591353134e13481343133e13381333132e13281323131e13191314130f130a1305130012fb12f612f112ed12e812e312de12da12d512d012cc12c712c312be12ba12b512b112ac12a812a4129f129b12971293128e128a12861282127e127a12761272126e126a12661262125e125a12561252124e124a12471243123f123b123812341230122c122912251222121e121a121712131210120c12091205120211fe11fb11f811f411f111ed11ea11e711e311e011dd11da11d611d311d011cd11ca11c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c118a118711841181117e117b1178117511731170116d116a116711651162 >>> (16*k)) % 65536
  | true, 3 => fun k => (0x15741569155e15531549153e1534152a15201516150c150214f914ef14e614dc14d314ca14c114b814b014a7149e1496148d1485147d1475146d1465145d1455144d1446143e1436142f1428142014191412140b140413fd13f613ef13e813e213db13d413ce13c713c113bb13b413ae13a813a2139c1395138f138a1384137e13781372136c13671361135c13561351134b13461340133b13361330132b13261321131c13171312130d1308130312fe12f912f412ef12eb12e612e112dc12d812d312cf12ca12c512c112bc12b812b412af12ab12a712a2129e129a12951291128d128912851281127d127812741270126c126812651261125d125912551251124d124912461242123e123a12371233122f122c122812251221121d121a12161213120f120c12081205120111fe11fb11f711f411f011ed11ea11e711e311e011dd11d911d611d311d011cd11c911c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b1198119511931190118d118a118711841181117e117b1179117611731170116d116b11681165 >>> (16*k)) % 65536
  | true, 4 => fun k => (0x1575156a15601555154a15401536152c15221518150e150414fb14f114e814de14d514cc14c314ba14b214a914a0149814901487147f1477146f1467145f1457144f1448144014391431142a1423141b1414140d140613ff13f813f213eb13e413dd13d713d013ca13c313bd13b713b113aa13a4139e13981392138c13861380137b1375136f13691364135e13591353134e13481343133e13381333132e13291324131e13191314130f130a1305130112fc12f712f212ed12e912e412df12db12d612d112cd12c812c412bf12bb12b612b212ae12a912a512a1129d129812941290128c12881284127f127b12771273126f126b126712641260125c125812541250124c124912451241123d123a12361232122f122b122712241220121d121912161212120f120b12081204120111fe11fa11f711f311f011ed11ea11e611e311e011dc11d911d611d311d011cc11c911c611c311c011bd11ba11b711b411b111ad11aa11a711a411a1119e119c1199119611931190118d118a118711841181117f117c1179117611731171116e116b1168 >>> (16*k)) % 65536
  | true, 5 => fun k => (0x1577156c15621557154c15421538152e1524151a1510150614fd14f314ea14e114d714ce14c514bd14b414ab14a3149a149214891481147914711469146114591452144a1443143b1434142c1425141e141714101409140213fb13f413ed13e713e013d913d313cc13c613c013b913b313ad13a713a1139b1395138f13891383137d13771372136c13661361135b13561350134b13461340133b13361331132b13261321131c13171312130d1308130312fe12fa12f512f012eb12e712e212dd12d912d412d012cb12c712c212be12b912b512b112ac12a812a4129f129b12971293128f128b12861282127e127a12761272126e126a12661263125f125b12571253124f124c124812441240123d123912351232122e122a122712231220121c121912151212120e120b12071204120111fd11fa11f711f311f011ed11e911e611e311e011dc11d911d611d311d011cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118a118711851182117f117c1179117611741171116e116b >>> (16*k)) % 65536
  | true, 6 => fun k => (0x1579156e15631559154e1544153a15301526151c1512150814ff14f514ec14e314d914d014c814bf14b614ad14a5149c1494148c1483147b1473146b1464145c1454144c1445143d1436142f1427142014191412140b140413fd13f613f013e913e213dc13d513cf13c813c213bc13b613af13a913a3139d13971391138b13861380137a1374136f13691363135e13581353134e13481343133e13381333132e13291324131f131a13151310130b1306130112fc12f812f312ee12e912e512e012db12d712d212ce12c912c512c012bc12b812b312af12ab12a612a2129e129a12961292128d128912851281127d127912751271126d126912651262125e125a12561252124f124b124712431240123c123812351231122d122a12261223121f121c121812151211120e120a12071204120011fd11fa11f611f311f011ec11e911e611e311df11dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118a118811851182117f117c117a117711741171116e >>> (16*k)) % 65536
  | true, 7 => fun k => (0x157b15701565155b15501546153c15311527151e1514150a150114f714ee14e514dc14d314ca14c114b814af14a7149f1496148e1486147e1476146e1466145e1456144f1447144014381431142a1423141b1414140d1406140013f913f213eb13e513de13d813d113cb13c513be13b813b213ac13a613a0139a1394138e13881382137d13771371136c13661361135b13561350134b13461340133b13361331132c13271321131c13171313130e1309130412ff12fa12f612f112ec12e812e312de12da12d512d112cc12c812c312bf12bb12b612b212ae12a912a512a1129d129912941290128c128812841280127c127812741270126c126812641261125d125912551251124e124a12461243123f123b123812341230122d122912261222121f121b121812141211120d120a12071203120011fd11f911f611f311ef11ec11e911e611e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118e118b118811851182117f117d117a117711741172 >>> (16*k)) % 65536
  | true, 8 => fun k => (0x157d15721567155d15521548153e1533152915201516150c150314f914f014e714de14d514cc14c314ba14b214a914a11498149014881480147814701468146014591451144a1442143b1433142c1425141e141714101409140213fb13f513ee13e713e113da13d413cd13c713c113bb13b413ae13a813a2139c13961391138b1385137f137a1374136e13691363135e13581353134e13481343133e13391333132e13291324131f131a13151310130b1307130212fd12f812f412ef12ea12e612e112dd12d812d312cf12cb12c612c212bd12b912b512b012ac12a812a412a0129b12971293128f128b12871283127f127b12771273126f126b126712641260125c125812541251124d124912461242123e123b123712331230122c122912251222121e121b121712141210120d120a12061203120011fc11f911f611f211ef11ec11e911e511e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611941191118e118b1188118511831180117d117a11781175 >>> (16*k)) % 65536
  | true, 9 => fun k => (0x157e15741569155e1554154a153f1535152b15221518150e150514fb14f214e914e014d714ce14c514bc14b414ab14a3149b1492148a1482147a1472146a1463145b1453144c1444143d1436142e1427142014191412140b140413fe13f713f013ea13e313dd13d613d013ca13c313bd13b713b113ab13a5139f13991393138d13881382137c13771371136b13661360135b13561350134b13461340133b13361331132c13271322131d13181313130e13091305130012fb12f612f212ed12e812e412df12db12d612d212cd12c912c512c012bc12b812b312af12ab12a712a2129e129a12961292128e128a12861282127e127a12761272126e126a12661263125f125b125712541250124c124812451241123e123a12361233122f122c122812251221121e121a121712131210120d12091206120311ff11fc11f911f511f211ef11ec11e811e511e211df11dc11d911d511d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c119a119711941191118e118b1189118611831180117d117b1178 >>> (16*k)) % 65536
  | _, _ => fun _ => 0

def rises (p : Nat → Nat) (v k : Nat) :=
  decide (9882500 + 5000*k + p k ≤ 200*v + p (k+1))
def peak (p : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if rises p v k then k+1 else peak p v k

def lowRaw (t p h v : Nat) :=
  Nat.mul (Nat.div (Nat.mul t p)
    (Nat.add p (Nat.div (Nat.add (Nat.mul 63541143410104 t) 9999999999) 10000000000)))
    (Nat.pow (Nat.sub v h) 2)
def lowItem (i : Bool) (n b j : Nat) :=
  let code := cachedLow i b j
  let d := dist (38001+2*(b*250+j)) (44490+n)
  lowRaw (cachedNormal d) (packedP code) (packedM code) (100000*(44490+n))
def lowSum (i : Bool) (n : Nat) :=
  fold (fun b => fold (lowItem i n b) 250) 30
def lowDen : Nat := 10^21*500*100000
def lowCheck (i : Bool) (n : Nat) :=
  let k := peak (left i) (44490+n) 40
  decide ((left i k+3725)*lowDen ≤ 4*dist (44490+n) (49400+25*k)^2*lowDen + 99992*lowSum i n)

def ratio (t p l : Nat) := Nat.div (Nat.mul t p) (Nat.add p (Nat.mul l t))
def samples (T P l v : Nat) :=
  fold (fun j => ratio (bellAt T (Nat.sub v j)) (highAt P j) l) 600
def countLo (i : Bool) (m n : Nat) :=
  samples (loRow ((n+2495)%10)) (pLo i) (weight m) ((n+2495)/10)
def countHi (i : Bool) (m n : Nat) :=
  samples (hiRow ((n+2495)%10)) (pHi i) (weight m) ((n+2495)/10) + 600
def E := S * 10^12
def payout (i : Bool) (k n U : Nat) :=
  4*dist (49500+n) (49400+25*k)^2*E + 99987*99930*(495000+10*n-meanG i)^2*U
def priceLo (i : Bool) (m k n : Nat) := payout i k n (countLo i m n)
def priceHi (i : Bool) (m k n : Nat) := payout i k n (countHi i m n)
def highCheck (i : Bool) (m k : Nat) :=
  let s := center i m k
  let u := priceHi i m k s
  decide ((goal i m k+6825)*E ≤ priceLo i m k s ∧
    u ≤ priceLo i m k (s-1) ∧ u ≤ priceLo i m k (s+1))

def Ready := Span bellOK 0 8200 ∧ ∀ i, Span (highOK i) 0 600 ∧ Span (lowOK i) 0 7500
def Paid := ∀ i, Span (lowCheck i) 311 480 ∧ ∀ m ≤ 9, Span (highCheck i m) 0 201
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

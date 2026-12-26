/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayFastData

@[expose] public section

/-! ### V14RayFastBase0 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem base0_0 : chunk (highOK false) 0 100 = true := by decide +kernel
theorem base0_100 : chunk (highOK false) 100 100 = true := by decide +kernel
theorem base0_200 : chunk (highOK false) 200 100 = true := by decide +kernel
theorem base0_300 : chunk (highOK false) 300 100 = true := by decide +kernel
theorem base0_400 : chunk (highOK false) 400 100 = true := by decide +kernel
theorem base0_500 : chunk (highOK false) 500 100 = true := by decide +kernel
theorem base0 : Span (highOK false) 0 600 :=
  (join (join (paid base0_0) (join (paid base0_100) (paid base0_200))) (join (paid base0_300) (join (paid base0_400) (paid base0_500))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBase1 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem base1_0 : chunk (highOK true) 0 100 = true := by decide +kernel
theorem base1_100 : chunk (highOK true) 100 100 = true := by decide +kernel
theorem base1_200 : chunk (highOK true) 200 100 = true := by decide +kernel
theorem base1_300 : chunk (highOK true) 300 100 = true := by decide +kernel
theorem base1_400 : chunk (highOK true) 400 100 = true := by decide +kernel
theorem base1_500 : chunk (highOK true) 500 100 = true := by decide +kernel
theorem base1 : Span (highOK true) 0 600 :=
  (join (join (paid base1_0) (join (paid base1_100) (paid base1_200))) (join (paid base1_300) (join (paid base1_400) (paid base1_500))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell00 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell00_0 : chunk (bellOK) 0 100 = true := by decide +kernel
theorem bell00_100 : chunk (bellOK) 100 100 = true := by decide +kernel
theorem bell00_200 : chunk (bellOK) 200 100 = true := by decide +kernel
theorem bell00_300 : chunk (bellOK) 300 100 = true := by decide +kernel
theorem bell00_400 : chunk (bellOK) 400 100 = true := by decide +kernel
theorem bell00_500 : chunk (bellOK) 500 100 = true := by decide +kernel
theorem bell00_600 : chunk (bellOK) 600 100 = true := by decide +kernel
theorem bell00_700 : chunk (bellOK) 700 100 = true := by decide +kernel
theorem bell00_800 : chunk (bellOK) 800 100 = true := by decide +kernel
theorem bell00_900 : chunk (bellOK) 900 100 = true := by decide +kernel
theorem bell00 : Span (bellOK) 0 1000 :=
  (join (join (join (paid bell00_0) (paid bell00_100)) (join (paid bell00_200) (join (paid bell00_300) (paid bell00_400)))) (join (join (paid bell00_500) (paid bell00_600)) (join (paid bell00_700) (join (paid bell00_800) (paid bell00_900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell01 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell01_1000 : chunk (bellOK) 1000 100 = true := by decide +kernel
theorem bell01_1100 : chunk (bellOK) 1100 100 = true := by decide +kernel
theorem bell01_1200 : chunk (bellOK) 1200 100 = true := by decide +kernel
theorem bell01_1300 : chunk (bellOK) 1300 100 = true := by decide +kernel
theorem bell01_1400 : chunk (bellOK) 1400 100 = true := by decide +kernel
theorem bell01_1500 : chunk (bellOK) 1500 100 = true := by decide +kernel
theorem bell01_1600 : chunk (bellOK) 1600 100 = true := by decide +kernel
theorem bell01_1700 : chunk (bellOK) 1700 100 = true := by decide +kernel
theorem bell01_1800 : chunk (bellOK) 1800 100 = true := by decide +kernel
theorem bell01_1900 : chunk (bellOK) 1900 100 = true := by decide +kernel
theorem bell01 : Span (bellOK) 1000 2000 :=
  (join (join (join (paid bell01_1000) (paid bell01_1100)) (join (paid bell01_1200) (join (paid bell01_1300) (paid bell01_1400)))) (join (join (paid bell01_1500) (paid bell01_1600)) (join (paid bell01_1700) (join (paid bell01_1800) (paid bell01_1900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell02 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell02_2000 : chunk (bellOK) 2000 100 = true := by decide +kernel
theorem bell02_2100 : chunk (bellOK) 2100 100 = true := by decide +kernel
theorem bell02_2200 : chunk (bellOK) 2200 100 = true := by decide +kernel
theorem bell02_2300 : chunk (bellOK) 2300 100 = true := by decide +kernel
theorem bell02_2400 : chunk (bellOK) 2400 100 = true := by decide +kernel
theorem bell02_2500 : chunk (bellOK) 2500 100 = true := by decide +kernel
theorem bell02_2600 : chunk (bellOK) 2600 100 = true := by decide +kernel
theorem bell02_2700 : chunk (bellOK) 2700 100 = true := by decide +kernel
theorem bell02_2800 : chunk (bellOK) 2800 100 = true := by decide +kernel
theorem bell02_2900 : chunk (bellOK) 2900 100 = true := by decide +kernel
theorem bell02 : Span (bellOK) 2000 3000 :=
  (join (join (join (paid bell02_2000) (paid bell02_2100)) (join (paid bell02_2200) (join (paid bell02_2300) (paid bell02_2400)))) (join (join (paid bell02_2500) (paid bell02_2600)) (join (paid bell02_2700) (join (paid bell02_2800) (paid bell02_2900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell03 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell03_3000 : chunk (bellOK) 3000 100 = true := by decide +kernel
theorem bell03_3100 : chunk (bellOK) 3100 100 = true := by decide +kernel
theorem bell03_3200 : chunk (bellOK) 3200 100 = true := by decide +kernel
theorem bell03_3300 : chunk (bellOK) 3300 100 = true := by decide +kernel
theorem bell03_3400 : chunk (bellOK) 3400 100 = true := by decide +kernel
theorem bell03_3500 : chunk (bellOK) 3500 100 = true := by decide +kernel
theorem bell03_3600 : chunk (bellOK) 3600 100 = true := by decide +kernel
theorem bell03_3700 : chunk (bellOK) 3700 100 = true := by decide +kernel
theorem bell03_3800 : chunk (bellOK) 3800 100 = true := by decide +kernel
theorem bell03_3900 : chunk (bellOK) 3900 100 = true := by decide +kernel
theorem bell03 : Span (bellOK) 3000 4000 :=
  (join (join (join (paid bell03_3000) (paid bell03_3100)) (join (paid bell03_3200) (join (paid bell03_3300) (paid bell03_3400)))) (join (join (paid bell03_3500) (paid bell03_3600)) (join (paid bell03_3700) (join (paid bell03_3800) (paid bell03_3900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell04 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell04_4000 : chunk (bellOK) 4000 100 = true := by decide +kernel
theorem bell04_4100 : chunk (bellOK) 4100 100 = true := by decide +kernel
theorem bell04_4200 : chunk (bellOK) 4200 100 = true := by decide +kernel
theorem bell04_4300 : chunk (bellOK) 4300 100 = true := by decide +kernel
theorem bell04_4400 : chunk (bellOK) 4400 100 = true := by decide +kernel
theorem bell04_4500 : chunk (bellOK) 4500 100 = true := by decide +kernel
theorem bell04_4600 : chunk (bellOK) 4600 100 = true := by decide +kernel
theorem bell04_4700 : chunk (bellOK) 4700 100 = true := by decide +kernel
theorem bell04_4800 : chunk (bellOK) 4800 100 = true := by decide +kernel
theorem bell04_4900 : chunk (bellOK) 4900 100 = true := by decide +kernel
theorem bell04 : Span (bellOK) 4000 5000 :=
  (join (join (join (paid bell04_4000) (paid bell04_4100)) (join (paid bell04_4200) (join (paid bell04_4300) (paid bell04_4400)))) (join (join (paid bell04_4500) (paid bell04_4600)) (join (paid bell04_4700) (join (paid bell04_4800) (paid bell04_4900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell05 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell05_5000 : chunk (bellOK) 5000 100 = true := by decide +kernel
theorem bell05_5100 : chunk (bellOK) 5100 100 = true := by decide +kernel
theorem bell05_5200 : chunk (bellOK) 5200 100 = true := by decide +kernel
theorem bell05_5300 : chunk (bellOK) 5300 100 = true := by decide +kernel
theorem bell05_5400 : chunk (bellOK) 5400 100 = true := by decide +kernel
theorem bell05_5500 : chunk (bellOK) 5500 100 = true := by decide +kernel
theorem bell05_5600 : chunk (bellOK) 5600 100 = true := by decide +kernel
theorem bell05_5700 : chunk (bellOK) 5700 100 = true := by decide +kernel
theorem bell05_5800 : chunk (bellOK) 5800 100 = true := by decide +kernel
theorem bell05_5900 : chunk (bellOK) 5900 100 = true := by decide +kernel
theorem bell05 : Span (bellOK) 5000 6000 :=
  (join (join (join (paid bell05_5000) (paid bell05_5100)) (join (paid bell05_5200) (join (paid bell05_5300) (paid bell05_5400)))) (join (join (paid bell05_5500) (paid bell05_5600)) (join (paid bell05_5700) (join (paid bell05_5800) (paid bell05_5900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell06 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell06_6000 : chunk (bellOK) 6000 100 = true := by decide +kernel
theorem bell06_6100 : chunk (bellOK) 6100 100 = true := by decide +kernel
theorem bell06_6200 : chunk (bellOK) 6200 100 = true := by decide +kernel
theorem bell06_6300 : chunk (bellOK) 6300 100 = true := by decide +kernel
theorem bell06_6400 : chunk (bellOK) 6400 100 = true := by decide +kernel
theorem bell06_6500 : chunk (bellOK) 6500 100 = true := by decide +kernel
theorem bell06_6600 : chunk (bellOK) 6600 100 = true := by decide +kernel
theorem bell06_6700 : chunk (bellOK) 6700 100 = true := by decide +kernel
theorem bell06_6800 : chunk (bellOK) 6800 100 = true := by decide +kernel
theorem bell06_6900 : chunk (bellOK) 6900 100 = true := by decide +kernel
theorem bell06 : Span (bellOK) 6000 7000 :=
  (join (join (join (paid bell06_6000) (paid bell06_6100)) (join (paid bell06_6200) (join (paid bell06_6300) (paid bell06_6400)))) (join (join (paid bell06_6500) (paid bell06_6600)) (join (paid bell06_6700) (join (paid bell06_6800) (paid bell06_6900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell07 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell07_7000 : chunk (bellOK) 7000 100 = true := by decide +kernel
theorem bell07_7100 : chunk (bellOK) 7100 100 = true := by decide +kernel
theorem bell07_7200 : chunk (bellOK) 7200 100 = true := by decide +kernel
theorem bell07_7300 : chunk (bellOK) 7300 100 = true := by decide +kernel
theorem bell07_7400 : chunk (bellOK) 7400 100 = true := by decide +kernel
theorem bell07_7500 : chunk (bellOK) 7500 100 = true := by decide +kernel
theorem bell07_7600 : chunk (bellOK) 7600 100 = true := by decide +kernel
theorem bell07_7700 : chunk (bellOK) 7700 100 = true := by decide +kernel
theorem bell07_7800 : chunk (bellOK) 7800 100 = true := by decide +kernel
theorem bell07_7900 : chunk (bellOK) 7900 100 = true := by decide +kernel
theorem bell07 : Span (bellOK) 7000 8000 :=
  (join (join (join (paid bell07_7000) (paid bell07_7100)) (join (paid bell07_7200) (join (paid bell07_7300) (paid bell07_7400)))) (join (join (paid bell07_7500) (paid bell07_7600)) (join (paid bell07_7700) (join (paid bell07_7800) (paid bell07_7900)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastBell08 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem bell08_8000 : chunk (bellOK) 8000 100 = true := by decide +kernel
theorem bell08_8100 : chunk (bellOK) 8100 100 = true := by decide +kernel
theorem bell08 : Span (bellOK) 8000 8200 :=
  (join (paid bell08_8000) (paid bell08_8100))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs000 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs000_0 : chunk (lowOK false) 0 50 = true := by decide +kernel
theorem obs000_50 : chunk (lowOK false) 50 50 = true := by decide +kernel
theorem obs000_100 : chunk (lowOK false) 100 50 = true := by decide +kernel
theorem obs000_150 : chunk (lowOK false) 150 50 = true := by decide +kernel
theorem obs000_200 : chunk (lowOK false) 200 50 = true := by decide +kernel
theorem obs000_250 : chunk (lowOK false) 250 50 = true := by decide +kernel
theorem obs000_300 : chunk (lowOK false) 300 50 = true := by decide +kernel
theorem obs000_350 : chunk (lowOK false) 350 50 = true := by decide +kernel
theorem obs000_400 : chunk (lowOK false) 400 50 = true := by decide +kernel
theorem obs000_450 : chunk (lowOK false) 450 50 = true := by decide +kernel
theorem obs000_500 : chunk (lowOK false) 500 50 = true := by decide +kernel
theorem obs000_550 : chunk (lowOK false) 550 50 = true := by decide +kernel
theorem obs000_600 : chunk (lowOK false) 600 50 = true := by decide +kernel
theorem obs000_650 : chunk (lowOK false) 650 50 = true := by decide +kernel
theorem obs000_700 : chunk (lowOK false) 700 50 = true := by decide +kernel
theorem obs000 : Span (lowOK false) 0 750 :=
  (join (join (join (paid obs000_0) (join (paid obs000_50) (paid obs000_100))) (join (join (paid obs000_150) (paid obs000_200)) (join (paid obs000_250) (paid obs000_300)))) (join (join (join (paid obs000_350) (paid obs000_400)) (join (paid obs000_450) (paid obs000_500))) (join (join (paid obs000_550) (paid obs000_600)) (join (paid obs000_650) (paid obs000_700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs001 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs001_750 : chunk (lowOK false) 750 50 = true := by decide +kernel
theorem obs001_800 : chunk (lowOK false) 800 50 = true := by decide +kernel
theorem obs001_850 : chunk (lowOK false) 850 50 = true := by decide +kernel
theorem obs001_900 : chunk (lowOK false) 900 50 = true := by decide +kernel
theorem obs001_950 : chunk (lowOK false) 950 50 = true := by decide +kernel
theorem obs001_1000 : chunk (lowOK false) 1000 50 = true := by decide +kernel
theorem obs001_1050 : chunk (lowOK false) 1050 50 = true := by decide +kernel
theorem obs001_1100 : chunk (lowOK false) 1100 50 = true := by decide +kernel
theorem obs001_1150 : chunk (lowOK false) 1150 50 = true := by decide +kernel
theorem obs001_1200 : chunk (lowOK false) 1200 50 = true := by decide +kernel
theorem obs001_1250 : chunk (lowOK false) 1250 50 = true := by decide +kernel
theorem obs001_1300 : chunk (lowOK false) 1300 50 = true := by decide +kernel
theorem obs001_1350 : chunk (lowOK false) 1350 50 = true := by decide +kernel
theorem obs001_1400 : chunk (lowOK false) 1400 50 = true := by decide +kernel
theorem obs001_1450 : chunk (lowOK false) 1450 50 = true := by decide +kernel
theorem obs001 : Span (lowOK false) 750 1500 :=
  (join (join (join (paid obs001_750) (join (paid obs001_800) (paid obs001_850))) (join (join (paid obs001_900) (paid obs001_950)) (join (paid obs001_1000) (paid obs001_1050)))) (join (join (join (paid obs001_1100) (paid obs001_1150)) (join (paid obs001_1200) (paid obs001_1250))) (join (join (paid obs001_1300) (paid obs001_1350)) (join (paid obs001_1400) (paid obs001_1450)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs002 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs002_1500 : chunk (lowOK false) 1500 50 = true := by decide +kernel
theorem obs002_1550 : chunk (lowOK false) 1550 50 = true := by decide +kernel
theorem obs002_1600 : chunk (lowOK false) 1600 50 = true := by decide +kernel
theorem obs002_1650 : chunk (lowOK false) 1650 50 = true := by decide +kernel
theorem obs002_1700 : chunk (lowOK false) 1700 50 = true := by decide +kernel
theorem obs002_1750 : chunk (lowOK false) 1750 50 = true := by decide +kernel
theorem obs002_1800 : chunk (lowOK false) 1800 50 = true := by decide +kernel
theorem obs002_1850 : chunk (lowOK false) 1850 50 = true := by decide +kernel
theorem obs002_1900 : chunk (lowOK false) 1900 50 = true := by decide +kernel
theorem obs002_1950 : chunk (lowOK false) 1950 50 = true := by decide +kernel
theorem obs002_2000 : chunk (lowOK false) 2000 50 = true := by decide +kernel
theorem obs002_2050 : chunk (lowOK false) 2050 50 = true := by decide +kernel
theorem obs002_2100 : chunk (lowOK false) 2100 50 = true := by decide +kernel
theorem obs002_2150 : chunk (lowOK false) 2150 50 = true := by decide +kernel
theorem obs002_2200 : chunk (lowOK false) 2200 50 = true := by decide +kernel
theorem obs002 : Span (lowOK false) 1500 2250 :=
  (join (join (join (paid obs002_1500) (join (paid obs002_1550) (paid obs002_1600))) (join (join (paid obs002_1650) (paid obs002_1700)) (join (paid obs002_1750) (paid obs002_1800)))) (join (join (join (paid obs002_1850) (paid obs002_1900)) (join (paid obs002_1950) (paid obs002_2000))) (join (join (paid obs002_2050) (paid obs002_2100)) (join (paid obs002_2150) (paid obs002_2200)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs003 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs003_2250 : chunk (lowOK false) 2250 50 = true := by decide +kernel
theorem obs003_2300 : chunk (lowOK false) 2300 50 = true := by decide +kernel
theorem obs003_2350 : chunk (lowOK false) 2350 50 = true := by decide +kernel
theorem obs003_2400 : chunk (lowOK false) 2400 50 = true := by decide +kernel
theorem obs003_2450 : chunk (lowOK false) 2450 50 = true := by decide +kernel
theorem obs003_2500 : chunk (lowOK false) 2500 50 = true := by decide +kernel
theorem obs003_2550 : chunk (lowOK false) 2550 50 = true := by decide +kernel
theorem obs003_2600 : chunk (lowOK false) 2600 50 = true := by decide +kernel
theorem obs003_2650 : chunk (lowOK false) 2650 50 = true := by decide +kernel
theorem obs003_2700 : chunk (lowOK false) 2700 50 = true := by decide +kernel
theorem obs003_2750 : chunk (lowOK false) 2750 50 = true := by decide +kernel
theorem obs003_2800 : chunk (lowOK false) 2800 50 = true := by decide +kernel
theorem obs003_2850 : chunk (lowOK false) 2850 50 = true := by decide +kernel
theorem obs003_2900 : chunk (lowOK false) 2900 50 = true := by decide +kernel
theorem obs003_2950 : chunk (lowOK false) 2950 50 = true := by decide +kernel
theorem obs003 : Span (lowOK false) 2250 3000 :=
  (join (join (join (paid obs003_2250) (join (paid obs003_2300) (paid obs003_2350))) (join (join (paid obs003_2400) (paid obs003_2450)) (join (paid obs003_2500) (paid obs003_2550)))) (join (join (join (paid obs003_2600) (paid obs003_2650)) (join (paid obs003_2700) (paid obs003_2750))) (join (join (paid obs003_2800) (paid obs003_2850)) (join (paid obs003_2900) (paid obs003_2950)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastObs004 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem obs004_3000 : chunk (lowOK false) 3000 50 = true := by decide +kernel
theorem obs004_3050 : chunk (lowOK false) 3050 50 = true := by decide +kernel
theorem obs004_3100 : chunk (lowOK false) 3100 50 = true := by decide +kernel
theorem obs004_3150 : chunk (lowOK false) 3150 50 = true := by decide +kernel
theorem obs004_3200 : chunk (lowOK false) 3200 50 = true := by decide +kernel
theorem obs004_3250 : chunk (lowOK false) 3250 50 = true := by decide +kernel
theorem obs004_3300 : chunk (lowOK false) 3300 50 = true := by decide +kernel
theorem obs004_3350 : chunk (lowOK false) 3350 50 = true := by decide +kernel
theorem obs004_3400 : chunk (lowOK false) 3400 50 = true := by decide +kernel
theorem obs004_3450 : chunk (lowOK false) 3450 50 = true := by decide +kernel
theorem obs004_3500 : chunk (lowOK false) 3500 50 = true := by decide +kernel
theorem obs004_3550 : chunk (lowOK false) 3550 50 = true := by decide +kernel
theorem obs004_3600 : chunk (lowOK false) 3600 50 = true := by decide +kernel
theorem obs004_3650 : chunk (lowOK false) 3650 50 = true := by decide +kernel
theorem obs004_3700 : chunk (lowOK false) 3700 50 = true := by decide +kernel
theorem obs004 : Span (lowOK false) 3000 3750 :=
  (join (join (join (paid obs004_3000) (join (paid obs004_3050) (paid obs004_3100))) (join (join (paid obs004_3150) (paid obs004_3200)) (join (paid obs004_3250) (paid obs004_3300)))) (join (join (join (paid obs004_3350) (paid obs004_3400)) (join (paid obs004_3450) (paid obs004_3500))) (join (join (paid obs004_3550) (paid obs004_3600)) (join (paid obs004_3650) (paid obs004_3700)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

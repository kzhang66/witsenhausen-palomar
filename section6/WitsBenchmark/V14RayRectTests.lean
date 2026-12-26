/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayBulk

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem head00 : headOK 0 1500 200 100 1 = true := by decide +kernel
theorem head01 : headOK 1500 2500 240 60 2 = true := by decide +kernel
theorem head02 : headOK 2500 2900 240 60 3 = true := by decide +kernel
theorem head03 : headOK 2900 3200 240 40 4 = true := by decide +kernel
theorem head04 : headOK 3200 3400 270 30 5 = true := by decide +kernel
theorem head05 : headOK 3400 3550 225 25 8 = true := by decide +kernel
theorem head06 : headOK 3550 3650 260 20 8 = true := by decide +kernel
theorem head07 : headOK 3650 3730 285 15 9 = true := by decide +kernel
theorem head08 : headOK 3730 3800 225 15 16 = true := by decide +kernel
theorem head09 : headOK 3800 3850 264 12 14 = true := by decide +kernel
theorem head10 : headOK 3850 3900 260 10 18 = true := by decide +kernel
theorem head11 : headOK 3900 3930 250 10 20 = true := by decide +kernel
theorem head12 : headOK 3930 3960 272 8 22 = true := by decide +kernel
theorem head13 : headOK 3960 3990 282 6 26 = true := by decide +kernel
theorem head14 : headOK 3990 4010 282 6 27 = true := by decide +kernel
theorem head15 : headOK 4010 4030 258 6 33 = true := by decide +kernel
theorem head16 : headOK 4030 4050 265 5 38 = true := by decide +kernel
theorem head17 : headOK 4050 4070 272 4 45 = true := by decide +kernel
theorem head18 : headOK 4070 4090 232 4 61 = true := by decide +kernel
theorem head19 : headOK 4090 4100 252 4 53 = true := by decide +kernel
theorem head20 : headOK 4100 4110 156 4 92 = true := by decide +kernel
theorem head21 : headOK 4110 4120 264 3 65 = true := by decide +kernel
theorem head22 : headOK 4120 4130 243 3 76 = true := by decide +kernel
theorem head23 : headOK 4130 4140 272 2 91 = true := by decide +kernel
theorem head24 : headOK 4140 4150 262 2 100 = true := by decide +kernel
theorem head25 : headOK 4150 4160 236 2 120 = true := by decide +kernel
theorem head26 : headOK 4160 4170 273 1 183 = true := by decide +kernel
theorem head27 : headOK 4170 4180 261 1 202 = true := by decide +kernel
theorem head28 : headOK 4180 4190 236 1 243 = true := by decide +kernel
theorem head29 : headOK 4190 4195 253 1 216 = true := by decide +kernel
theorem head30 : headOK 4195 4200 238 1 240 = true := by decide +kernel

theorem head_range : span highGoal 0 4200 :=
  (join (join (join (join (head_span head00) (join (head_span head01) (head_span head02))) (join (join (head_span head03) (head_span head04)) (join (head_span head05) (head_span head06)))) (join (join (join (head_span head07) (head_span head08)) (join (head_span head09) (head_span head10))) (join (join (head_span head11) (head_span head12)) (join (head_span head13) (head_span head14))))) (join (join (join (join (head_span head15) (head_span head16)) (join (head_span head17) (head_span head18))) (join (join (head_span head19) (head_span head20)) (join (head_span head21) (head_span head22)))) (join (join (join (head_span head23) (head_span head24)) (join (head_span head25) (head_span head26))) (join (join (head_span head27) (head_span head28)) (join (head_span head29) (head_span head30))))))

theorem tail00 : tailOK 5640 5643 305 1 222 = true := by decide +kernel
theorem tail01 : tailOK 5643 5647 323 1 192 = true := by decide +kernel
theorem tail02 : tailOK 5647 5653 332 1 177 = true := by decide +kernel
theorem tail03 : tailOK 5653 5660 349 1 151 = true := by decide +kernel
theorem tail04 : tailOK 5660 5670 316 2 102 = true := by decide +kernel
theorem tail05 : tailOK 5670 5680 321 3 65 = true := by decide +kernel
theorem tail06 : tailOK 5680 5700 336 3 58 = true := by decide +kernel
theorem tail07 : tailOK 5700 5740 324 4 49 = true := by decide +kernel
theorem tail08 : tailOK 5740 5800 330 10 19 = true := by decide +kernel
theorem tail09 : tailOK 5800 5844 390 30 3 = true := by decide +kernel

theorem tail_range : span highGoal 5640 5844 :=
  (join (join (join (tail_span tail00) (tail_span tail01)) (join (tail_span tail02) (join (tail_span tail03) (tail_span tail04)))) (join (join (tail_span tail05) (tail_span tail06)) (join (tail_span tail07) (join (tail_span tail08) (tail_span tail09)))))

theorem low00 : lowOK 630 635 2100 25 116 = true := by decide +kernel
theorem low01 : lowOK 635 640 2080 40 75 = true := by decide +kernel
theorem low02 : lowOK 640 650 2080 40 75 = true := by decide +kernel
theorem low03 : lowOK 650 670 2080 40 74 = true := by decide +kernel
theorem low04 : lowOK 670 700 2280 60 43 = true := by decide +kernel
theorem low05 : lowOK 700 750 2475 75 30 = true := by decide +kernel
theorem low06 : lowOK 750 820 2550 150 15 = true := by decide +kernel
theorem low07 : lowOK 820 920 2250 250 11 = true := by decide +kernel
theorem low08 : lowOK 920 1050 2700 300 6 = true := by decide +kernel
theorem low09 : lowOK 1050 1250 3000 375 4 = true := by decide +kernel
theorem low10 : lowOK 1250 1550 3000 500 4 = true := by decide +kernel
theorem low11 : lowOK 1550 2100 3500 500 3 = true := by decide +kernel
theorem low12 : lowOK 2100 2800 4000 500 2 = true := by decide +kernel
theorem low13 : lowOK 2800 3900 4500 750 1 = true := by decide +kernel
theorem low14 : lowOK 3900 5010 4500 375 3 = true := by decide +kernel

theorem low_range : span lowGoal 630 5010 :=
  (join (join (join (low_span low00) (join (low_span low01) (low_span low02))) (join (join (low_span low03) (low_span low04)) (join (low_span low05) (low_span low06)))) (join (join (join (low_span low07) (low_span low08)) (join (low_span low09) (low_span low10))) (join (join (low_span low11) (low_span low12)) (join (low_span low13) (low_span low14)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayMeanRect

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem before00 : beforeOK 81 150 1350 150 3 = true := by decide +kernel
theorem before01 : beforeOK 150 185 1100 100 9 = true := by decide +kernel
theorem before02 : beforeOK 185 210 1140 60 28 = true := by decide +kernel
theorem before03 : beforeOK 210 230 900 50 72 = true := by decide +kernel
theorem before04 : beforeOK 230 245 1190 35 82 = true := by decide +kernel
theorem before05 : beforeOK 245 257 990 30 117 = true := by decide +kernel
theorem before06 : beforeOK 257 267 1200 20 146 = true := by decide +kernel
theorem before07 : beforeOK 267 275 960 20 183 = true := by decide +kernel
theorem before08 : beforeOK 275 282 1040 16 217 = true := by decide +kernel
theorem before09 : beforeOK 282 288 686 14 319 = true := by decide +kernel
theorem before10 : beforeOK 288 293 900 12 326 = true := by decide +kernel
theorem before11 : beforeOK 293 298 1026 9 399 = true := by decide +kernel
theorem before12 : beforeOK 298 302 1024 8 452 = true := by decide +kernel
theorem before13 : beforeOK 302 306 1044 6 593 = true := by decide +kernel
theorem before14 : beforeOK 306 310 1076 4 871 = true := by decide +kernel

theorem before_range : span lowGoal 81 310 :=
  (join (join (join (before_span before00) (join (before_span before01) (before_span before02))) (join (join (before_span before03) (before_span before04)) (join (before_span before05) (before_span before06)))) (join (join (join (before_span before07) (before_span before08)) (join (before_span before09) (before_span before10))) (join (join (before_span before11) (before_span before12)) (join (before_span before13) (before_span before14)))))

theorem after00 : afterOK 480 484 1014 6 690 = true := by decide +kernel
theorem after01 : afterOK 484 489 1116 6 650 = true := by decide +kernel
theorem after02 : afterOK 489 495 1134 7 553 = true := by decide +kernel
theorem after03 : afterOK 495 501 1220 10 366 = true := by decide +kernel
theorem after04 : afterOK 501 508 812 14 333 = true := by decide +kernel
theorem after05 : afterOK 508 517 1218 14 264 = true := by decide +kernel
theorem after06 : afterOK 517 528 1206 18 209 = true := by decide +kernel
theorem after07 : afterOK 528 542 1320 20 175 = true := by decide +kernel
theorem after08 : afterOK 542 560 1050 30 139 = true := by decide +kernel
theorem after09 : afterOK 560 582 1320 40 88 = true := by decide +kernel
theorem after10 : afterOK 582 609 1320 60 59 = true := by decide +kernel
theorem after11 : afterOK 609 630 1500 100 31 = true := by decide +kernel

theorem after_range : span lowGoal 480 630 :=
  (join (join (join (after_span after00) (join (after_span after01) (after_span after02))) (join (after_span after03) (join (after_span after04) (after_span after05)))) (join (join (after_span after06) (join (after_span after07) (after_span after08))) (join (after_span after09) (join (after_span after10) (after_span after11)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box

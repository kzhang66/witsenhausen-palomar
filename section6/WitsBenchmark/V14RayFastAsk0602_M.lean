/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayFastObs005_M

@[expose] public section

/-! ### V14RayFastAsk0602 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask0602_96 : chunk (highCheck false 6) 96 4 = true := by decide +kernel
theorem ask0602_100 : chunk (highCheck false 6) 100 4 = true := by decide +kernel
theorem ask0602_104 : chunk (highCheck false 6) 104 4 = true := by decide +kernel
theorem ask0602_108 : chunk (highCheck false 6) 108 4 = true := by decide +kernel
theorem ask0602_112 : chunk (highCheck false 6) 112 4 = true := by decide +kernel
theorem ask0602_116 : chunk (highCheck false 6) 116 4 = true := by decide +kernel
theorem ask0602_120 : chunk (highCheck false 6) 120 4 = true := by decide +kernel
theorem ask0602_124 : chunk (highCheck false 6) 124 4 = true := by decide +kernel
theorem ask0602_128 : chunk (highCheck false 6) 128 4 = true := by decide +kernel
theorem ask0602_132 : chunk (highCheck false 6) 132 4 = true := by decide +kernel
theorem ask0602_136 : chunk (highCheck false 6) 136 4 = true := by decide +kernel
theorem ask0602_140 : chunk (highCheck false 6) 140 4 = true := by decide +kernel
theorem ask0602 : Span (highCheck false 6) 96 144 :=
  (join (join (join (paid ask0602_96) (join (paid ask0602_100) (paid ask0602_104))) (join (paid ask0602_108) (join (paid ask0602_112) (paid ask0602_116)))) (join (join (paid ask0602_120) (join (paid ask0602_124) (paid ask0602_128))) (join (paid ask0602_132) (join (paid ask0602_136) (paid ask0602_140)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastAsk0603 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask0603_144 : chunk (highCheck false 6) 144 4 = true := by decide +kernel
theorem ask0603_148 : chunk (highCheck false 6) 148 4 = true := by decide +kernel
theorem ask0603_152 : chunk (highCheck false 6) 152 4 = true := by decide +kernel
theorem ask0603_156 : chunk (highCheck false 6) 156 4 = true := by decide +kernel
theorem ask0603_160 : chunk (highCheck false 6) 160 4 = true := by decide +kernel
theorem ask0603_164 : chunk (highCheck false 6) 164 4 = true := by decide +kernel
theorem ask0603_168 : chunk (highCheck false 6) 168 4 = true := by decide +kernel
theorem ask0603_172 : chunk (highCheck false 6) 172 4 = true := by decide +kernel
theorem ask0603_176 : chunk (highCheck false 6) 176 4 = true := by decide +kernel
theorem ask0603_180 : chunk (highCheck false 6) 180 4 = true := by decide +kernel
theorem ask0603_184 : chunk (highCheck false 6) 184 4 = true := by decide +kernel
theorem ask0603_188 : chunk (highCheck false 6) 188 4 = true := by decide +kernel
theorem ask0603 : Span (highCheck false 6) 144 192 :=
  (join (join (join (paid ask0603_144) (join (paid ask0603_148) (paid ask0603_152))) (join (paid ask0603_156) (join (paid ask0603_160) (paid ask0603_164)))) (join (join (paid ask0603_168) (join (paid ask0603_172) (paid ask0603_176))) (join (paid ask0603_180) (join (paid ask0603_184) (paid ask0603_188)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastAsk0604 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask0604_192 : chunk (highCheck false 6) 192 4 = true := by decide +kernel
theorem ask0604_196 : chunk (highCheck false 6) 196 4 = true := by decide +kernel
theorem ask0604_200 : chunk (highCheck false 6) 200 1 = true := by decide +kernel
theorem ask0604 : Span (highCheck false 6) 192 201 :=
  (join (paid ask0604_192) (join (paid ask0604_196) (paid ask0604_200)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastAsk0700 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask0700_0 : chunk (highCheck false 7) 0 4 = true := by decide +kernel
theorem ask0700_4 : chunk (highCheck false 7) 4 4 = true := by decide +kernel
theorem ask0700_8 : chunk (highCheck false 7) 8 4 = true := by decide +kernel
theorem ask0700_12 : chunk (highCheck false 7) 12 4 = true := by decide +kernel
theorem ask0700_16 : chunk (highCheck false 7) 16 4 = true := by decide +kernel
theorem ask0700_20 : chunk (highCheck false 7) 20 4 = true := by decide +kernel
theorem ask0700_24 : chunk (highCheck false 7) 24 4 = true := by decide +kernel
theorem ask0700_28 : chunk (highCheck false 7) 28 4 = true := by decide +kernel
theorem ask0700_32 : chunk (highCheck false 7) 32 4 = true := by decide +kernel
theorem ask0700_36 : chunk (highCheck false 7) 36 4 = true := by decide +kernel
theorem ask0700_40 : chunk (highCheck false 7) 40 4 = true := by decide +kernel
theorem ask0700_44 : chunk (highCheck false 7) 44 4 = true := by decide +kernel
theorem ask0700 : Span (highCheck false 7) 0 48 :=
  (join (join (join (paid ask0700_0) (join (paid ask0700_4) (paid ask0700_8))) (join (paid ask0700_12) (join (paid ask0700_16) (paid ask0700_20)))) (join (join (paid ask0700_24) (join (paid ask0700_28) (paid ask0700_32))) (join (paid ask0700_36) (join (paid ask0700_40) (paid ask0700_44)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue010 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due010_471 : chunk (lowCheck false) 471 1 = true := by decide +kernel
theorem due010_472 : chunk (lowCheck false) 472 1 = true := by decide +kernel
theorem due010_473 : chunk (lowCheck false) 473 1 = true := by decide +kernel
theorem due010_474 : chunk (lowCheck false) 474 1 = true := by decide +kernel
theorem due010_475 : chunk (lowCheck false) 475 1 = true := by decide +kernel
theorem due010_476 : chunk (lowCheck false) 476 1 = true := by decide +kernel
theorem due010_477 : chunk (lowCheck false) 477 1 = true := by decide +kernel
theorem due010_478 : chunk (lowCheck false) 478 1 = true := by decide +kernel
theorem due010_479 : chunk (lowCheck false) 479 1 = true := by decide +kernel
theorem due010 : Span (lowCheck false) 471 480 :=
  (join (join (join (paid due010_471) (paid due010_472)) (join (paid due010_473) (paid due010_474))) (join (join (paid due010_475) (paid due010_476)) (join (paid due010_477) (join (paid due010_478) (paid due010_479)))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.BWVerify
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA0_7_101 : ∀ u : Fin 5, Verify 7 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 7 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 7 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 7 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_7_106 : ∀ u : Fin 2, Verify 7 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 7 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 7 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 7 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_8_101 : ∀ u : Fin 5, Verify 8 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 8 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 8 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 8 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_8_106 : ∀ u : Fin 2, Verify 8 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 8 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 8 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 8 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_9_101 : ∀ u : Fin 5, Verify 9 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 9 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 9 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 9 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_9_106 : ∀ u : Fin 2, Verify 9 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 9 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 9 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 9 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_10_101 : ∀ u : Fin 5, Verify 10 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 10 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 10 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 10 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_10_106 : ∀ u : Fin 2, Verify 10 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 10 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 10 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 10 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_11_101 : ∀ u : Fin 5, Verify 11 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 11 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 11 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 11 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_11_106 : ∀ u : Fin 2, Verify 11 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 11 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 11 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 11 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_12_101 : ∀ u : Fin 5, Verify 12 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 12 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 12 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 12 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_12_106 : ∀ u : Fin 2, Verify 12 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 12 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 12 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 12 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_13_101 : ∀ u : Fin 5, Verify 13 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 13 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 13 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 13 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_13_106 : ∀ u : Fin 2, Verify 13 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 13 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 13 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 13 5 106 2 4817 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA0_14_101 : ∀ u : Fin 5, Verify 14 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 14 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 14 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 14 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_14_106 : ∀ u : Fin 2, Verify 14 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 14 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 14 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 14 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA0_15_101 : ∀ u : Fin 5, Verify 15 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 15 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 15 (101+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 15 5 101 5 4817 (by decide +kernel)
theorem checkBackBandA0_15_106 : ∀ u : Fin 2, Verify 15 5 (106+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 15 (106+u.val)) ((fun s j => 162+(15*s+7*j)/10) 15 (106+u.val)) 4817 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 15 5 106 2 4817 (by decide +kernel)
theorem checkBackBandA1_7_108 : ∀ u : Fin 5, Verify 7 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_7_113 : ∀ u : Fin 2, Verify 7 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_8_108 : ∀ u : Fin 5, Verify 8 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_8_113 : ∀ u : Fin 2, Verify 8 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_9_108 : ∀ u : Fin 5, Verify 9 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_9_113 : ∀ u : Fin 2, Verify 9 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_10_108 : ∀ u : Fin 5, Verify 10 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_10_113 : ∀ u : Fin 2, Verify 10 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_11_108 : ∀ u : Fin 5, Verify 11 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_11_113 : ∀ u : Fin 2, Verify 11 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 113 2 4826 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA1_12_108 : ∀ u : Fin 5, Verify 12 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_12_113 : ∀ u : Fin 2, Verify 12 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_13_108 : ∀ u : Fin 5, Verify 13 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_13_113 : ∀ u : Fin 2, Verify 13 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_14_108 : ∀ u : Fin 5, Verify 14 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_14_113 : ∀ u : Fin 2, Verify 14 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA1_15_108 : ∀ u : Fin 5, Verify 15 5 (108+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (108+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (108+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 108 5 4826 (by decide +kernel)
theorem checkBackBandA1_15_113 : ∀ u : Fin 2, Verify 15 5 (113+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (113+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (113+u.val)) 4826 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 113 2 4826 (by decide +kernel)
theorem checkBackBandA2_7_115 : ∀ u : Fin 5, Verify 7 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_8_115 : ∀ u : Fin 5, Verify 8 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_9_115 : ∀ u : Fin 5, Verify 9 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_10_115 : ∀ u : Fin 5, Verify 10 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_11_115 : ∀ u : Fin 5, Verify 11 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_12_115 : ∀ u : Fin 5, Verify 12 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 115 5 4775 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA2_13_115 : ∀ u : Fin 5, Verify 13 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_14_115 : ∀ u : Fin 5, Verify 14 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA2_15_115 : ∀ u : Fin 5, Verify 15 5 (115+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (115+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (115+u.val)) 4775 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 115 5 4775 (by decide +kernel)
theorem checkBackBandA3_7_120 : ∀ u : Fin 5, Verify 7 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_7_125 : ∀ u : Fin 2, Verify 7 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_8_120 : ∀ u : Fin 5, Verify 8 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_8_125 : ∀ u : Fin 2, Verify 8 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_9_120 : ∀ u : Fin 5, Verify 9 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_9_125 : ∀ u : Fin 2, Verify 9 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_10_120 : ∀ u : Fin 5, Verify 10 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_10_125 : ∀ u : Fin 2, Verify 10 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_11_120 : ∀ u : Fin 5, Verify 11 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_11_125 : ∀ u : Fin 2, Verify 11 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_12_120 : ∀ u : Fin 5, Verify 12 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 120 5 4743 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA3_12_125 : ∀ u : Fin 2, Verify 12 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_13_120 : ∀ u : Fin 5, Verify 13 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_13_125 : ∀ u : Fin 2, Verify 13 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_14_120 : ∀ u : Fin 5, Verify 14 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_14_125 : ∀ u : Fin 2, Verify 14 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA3_15_120 : ∀ u : Fin 5, Verify 15 5 (120+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (120+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (120+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 120 5 4743 (by decide +kernel)
theorem checkBackBandA3_15_125 : ∀ u : Fin 2, Verify 15 5 (125+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (125+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (125+u.val)) 4743 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 125 2 4743 (by decide +kernel)
theorem checkBackBandA4_7_127 : ∀ u : Fin 5, Verify 7 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_7_132 : ∀ u : Fin 5, Verify 7 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_7_137 : ∀ u : Fin 5, Verify 7 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_8_127 : ∀ u : Fin 5, Verify 8 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_8_132 : ∀ u : Fin 5, Verify 8 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_8_137 : ∀ u : Fin 5, Verify 8 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_9_127 : ∀ u : Fin 5, Verify 9 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 127 5 4704 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA4_9_132 : ∀ u : Fin 5, Verify 9 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_9_137 : ∀ u : Fin 5, Verify 9 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_10_127 : ∀ u : Fin 5, Verify 10 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_10_132 : ∀ u : Fin 5, Verify 10 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_10_137 : ∀ u : Fin 5, Verify 10 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_11_127 : ∀ u : Fin 5, Verify 11 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_11_132 : ∀ u : Fin 5, Verify 11 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_11_137 : ∀ u : Fin 5, Verify 11 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_12_127 : ∀ u : Fin 5, Verify 12 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_12_132 : ∀ u : Fin 5, Verify 12 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_12_137 : ∀ u : Fin 5, Verify 12 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_13_127 : ∀ u : Fin 5, Verify 13 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_13_132 : ∀ u : Fin 5, Verify 13 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_13_137 : ∀ u : Fin 5, Verify 13 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 137 5 4704 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA4_14_127 : ∀ u : Fin 5, Verify 14 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_14_132 : ∀ u : Fin 5, Verify 14 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_14_137 : ∀ u : Fin 5, Verify 14 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA4_15_127 : ∀ u : Fin 5, Verify 15 5 (127+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (127+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (127+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 127 5 4704 (by decide +kernel)
theorem checkBackBandA4_15_132 : ∀ u : Fin 5, Verify 15 5 (132+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (132+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (132+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 132 5 4704 (by decide +kernel)
theorem checkBackBandA4_15_137 : ∀ u : Fin 5, Verify 15 5 (137+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (137+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (137+u.val)) 4704 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 137 5 4704 (by decide +kernel)
theorem checkBackBandA5_7_142 : ∀ u : Fin 5, Verify 7 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_7_147 : ∀ u : Fin 5, Verify 7 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_7_152 : ∀ u : Fin 5, Verify 7 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_7_157 : ∀ u : Fin 5, Verify 7 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_7_162 : ∀ u : Fin 5, Verify 7 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_8_142 : ∀ u : Fin 5, Verify 8 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_8_147 : ∀ u : Fin 5, Verify 8 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_8_152 : ∀ u : Fin 5, Verify 8 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 152 5 4636 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA5_8_157 : ∀ u : Fin 5, Verify 8 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_8_162 : ∀ u : Fin 5, Verify 8 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_9_142 : ∀ u : Fin 5, Verify 9 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_9_147 : ∀ u : Fin 5, Verify 9 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_9_152 : ∀ u : Fin 5, Verify 9 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_9_157 : ∀ u : Fin 5, Verify 9 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_9_162 : ∀ u : Fin 5, Verify 9 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_10_142 : ∀ u : Fin 5, Verify 10 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_10_147 : ∀ u : Fin 5, Verify 10 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_10_152 : ∀ u : Fin 5, Verify 10 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_10_157 : ∀ u : Fin 5, Verify 10 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_10_162 : ∀ u : Fin 5, Verify 10 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_11_142 : ∀ u : Fin 5, Verify 11 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_11_147 : ∀ u : Fin 5, Verify 11 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 147 5 4636 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA5_11_152 : ∀ u : Fin 5, Verify 11 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_11_157 : ∀ u : Fin 5, Verify 11 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_11_162 : ∀ u : Fin 5, Verify 11 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_12_142 : ∀ u : Fin 5, Verify 12 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_12_147 : ∀ u : Fin 5, Verify 12 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_12_152 : ∀ u : Fin 5, Verify 12 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_12_157 : ∀ u : Fin 5, Verify 12 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_12_162 : ∀ u : Fin 5, Verify 12 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_13_142 : ∀ u : Fin 5, Verify 13 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_13_147 : ∀ u : Fin 5, Verify 13 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_13_152 : ∀ u : Fin 5, Verify 13 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_13_157 : ∀ u : Fin 5, Verify 13 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_13_162 : ∀ u : Fin 5, Verify 13 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_14_142 : ∀ u : Fin 5, Verify 14 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 142 5 4636 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA5_14_147 : ∀ u : Fin 5, Verify 14 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_14_152 : ∀ u : Fin 5, Verify 14 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_14_157 : ∀ u : Fin 5, Verify 14 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_14_162 : ∀ u : Fin 5, Verify 14 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA5_15_142 : ∀ u : Fin 5, Verify 15 5 (142+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (142+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (142+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 142 5 4636 (by decide +kernel)
theorem checkBackBandA5_15_147 : ∀ u : Fin 5, Verify 15 5 (147+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (147+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 147 5 4636 (by decide +kernel)
theorem checkBackBandA5_15_152 : ∀ u : Fin 5, Verify 15 5 (152+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (152+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (152+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 152 5 4636 (by decide +kernel)
theorem checkBackBandA5_15_157 : ∀ u : Fin 5, Verify 15 5 (157+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (157+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 157 5 4636 (by decide +kernel)
theorem checkBackBandA5_15_162 : ∀ u : Fin 5, Verify 15 5 (162+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (162+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (162+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 162 5 4636 (by decide +kernel)
theorem checkBackBandA6_7_167 : ∀ u : Fin 5, Verify 7 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_7_172 : ∀ u : Fin 5, Verify 7 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_7_177 : ∀ u : Fin 2, Verify 7 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 7 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_8_167 : ∀ u : Fin 5, Verify 8 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_8_172 : ∀ u : Fin 5, Verify 8 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 172 5 4460 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA6_8_177 : ∀ u : Fin 2, Verify 8 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 8 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_9_167 : ∀ u : Fin 5, Verify 9 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_9_172 : ∀ u : Fin 5, Verify 9 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_9_177 : ∀ u : Fin 2, Verify 9 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 9 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_10_167 : ∀ u : Fin 5, Verify 10 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_10_172 : ∀ u : Fin 5, Verify 10 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_10_177 : ∀ u : Fin 2, Verify 10 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 10 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_11_167 : ∀ u : Fin 5, Verify 11 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_11_172 : ∀ u : Fin 5, Verify 11 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_11_177 : ∀ u : Fin 2, Verify 11 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 11 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_12_167 : ∀ u : Fin 5, Verify 12 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_12_172 : ∀ u : Fin 5, Verify 12 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_12_177 : ∀ u : Fin 2, Verify 12 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 12 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_13_167 : ∀ u : Fin 5, Verify 13 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 167 5 4460 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandA6_13_172 : ∀ u : Fin 5, Verify 13 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_13_177 : ∀ u : Fin 2, Verify 13 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 13 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_14_167 : ∀ u : Fin 5, Verify 14 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_14_172 : ∀ u : Fin 5, Verify 14 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_14_177 : ∀ u : Fin 2, Verify 14 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 14 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 177 2 4460 (by decide +kernel)
theorem checkBackBandA6_15_167 : ∀ u : Fin 5, Verify 15 5 (167+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (167+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 167 5 4460 (by decide +kernel)
theorem checkBackBandA6_15_172 : ∀ u : Fin 5, Verify 15 5 (172+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (172+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 172 5 4460 (by decide +kernel)
theorem checkBackBandA6_15_177 : ∀ u : Fin 2, Verify 15 5 (177+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 15 (177+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (177+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 177 2 4460 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackBandA0_7_101 : Window 7 7 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_7_101
private theorem winBackBandA0_7_106 : Window 7 7 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_7_106
private theorem winBackBandA0_8_101 : Window 8 8 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_8_101
private theorem winBackBandA0_8_106 : Window 8 8 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_8_106
private theorem winBackBandA0_9_101 : Window 9 9 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_9_101
private theorem winBackBandA0_9_106 : Window 9 9 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_9_106
private theorem winBackBandA0_10_101 : Window 10 10 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_10_101
private theorem winBackBandA0_10_106 : Window 10 10 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_10_106
private theorem winBackBandA0_11_101 : Window 11 11 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_11_101
private theorem winBackBandA0_11_106 : Window 11 11 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_11_106
private theorem winBackBandA0_12_101 : Window 12 12 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_12_101
private theorem winBackBandA0_12_106 : Window 12 12 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_12_106
private theorem winBackBandA0_13_101 : Window 13 13 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_13_101
private theorem winBackBandA0_13_106 : Window 13 13 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_13_106
private theorem winBackBandA0_14_101 : Window 14 14 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_14_101
private theorem winBackBandA0_14_106 : Window 14 14 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_14_106
private theorem winBackBandA0_15_101 : Window 15 15 5 101 105 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_15_101
private theorem winBackBandA0_15_106 : Window 15 15 5 106 107 4817 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackBandA0_15_106
private theorem wBackBandA0 : Window 7 15 5 101 107 4817 :=
  (windowS (windowS (windowS (windowJ winBackBandA0_7_101 winBackBandA0_7_106) (windowJ winBackBandA0_8_101 winBackBandA0_8_106)) (windowS (windowJ winBackBandA0_9_101 winBackBandA0_9_106) (windowJ winBackBandA0_10_101 winBackBandA0_10_106))) (windowS (windowS (windowJ winBackBandA0_11_101 winBackBandA0_11_106) (windowJ winBackBandA0_12_101 winBackBandA0_12_106)) (windowS (windowJ winBackBandA0_13_101 winBackBandA0_13_106) (windowS (windowJ winBackBandA0_14_101 winBackBandA0_14_106) (windowJ winBackBandA0_15_101 winBackBandA0_15_106)))))
private theorem leafBackBandA0_101 : Branch 7 101 5 4817 107 101 101 :=
  leaf (z:=10348) (d:=50) (g:=4072) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA0_102 : Branch 7 101 5 4817 107 102 103 :=
  leaf (z:=10348) (d:=40) (g:=4122) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA0_104 : Branch 7 101 5 4817 107 104 106 :=
  leaf (z:=10348) (d:=20) (g:=4222) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA0_107 : Branch 7 101 5 4817 107 107 107 :=
  leaf (z:=10348) (d:=0) (g:=4362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA0 : Cover 7 15 5 101 107 0 := cover wBackBandA0 (join (join leafBackBandA0_101 leafBackBandA0_102) (join leafBackBandA0_104 leafBackBandA0_107))
private theorem winBackBandA1_7_108 : Window 7 7 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_7_108
private theorem winBackBandA1_7_113 : Window 7 7 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_7_113
private theorem winBackBandA1_8_108 : Window 8 8 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_8_108
private theorem winBackBandA1_8_113 : Window 8 8 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_8_113
private theorem winBackBandA1_9_108 : Window 9 9 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_9_108
private theorem winBackBandA1_9_113 : Window 9 9 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_9_113
private theorem winBackBandA1_10_108 : Window 10 10 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_10_108
private theorem winBackBandA1_10_113 : Window 10 10 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_10_113
private theorem winBackBandA1_11_108 : Window 11 11 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_11_108
private theorem winBackBandA1_11_113 : Window 11 11 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_11_113
private theorem winBackBandA1_12_108 : Window 12 12 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_12_108
private theorem winBackBandA1_12_113 : Window 12 12 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_12_113
private theorem winBackBandA1_13_108 : Window 13 13 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_13_108
private theorem winBackBandA1_13_113 : Window 13 13 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_13_113
private theorem winBackBandA1_14_108 : Window 14 14 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_14_108
private theorem winBackBandA1_14_113 : Window 14 14 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_14_113
private theorem winBackBandA1_15_108 : Window 15 15 5 108 112 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_15_108
private theorem winBackBandA1_15_113 : Window 15 15 5 113 114 4826 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA1_15_113
private theorem wBackBandA1 : Window 7 15 5 108 114 4826 :=
  (windowS (windowS (windowS (windowJ winBackBandA1_7_108 winBackBandA1_7_113) (windowJ winBackBandA1_8_108 winBackBandA1_8_113)) (windowS (windowJ winBackBandA1_9_108 winBackBandA1_9_113) (windowJ winBackBandA1_10_108 winBackBandA1_10_113))) (windowS (windowS (windowJ winBackBandA1_11_108 winBackBandA1_11_113) (windowJ winBackBandA1_12_108 winBackBandA1_12_113)) (windowS (windowJ winBackBandA1_13_108 winBackBandA1_13_113) (windowS (windowJ winBackBandA1_14_108 winBackBandA1_14_113) (windowJ winBackBandA1_15_108 winBackBandA1_15_113)))))
private theorem leafBackBandA1_101 : Branch 7 108 5 4826 114 101 101 :=
  leaf (z:=11677) (d:=120) (g:=4002) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA1_102 : Branch 7 108 5 4826 114 102 103 :=
  leaf (z:=11677) (d:=110) (g:=4052) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA1_104 : Branch 7 108 5 4826 114 104 107 :=
  leaf (z:=11677) (d:=90) (g:=4152) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA1_108 : Branch 7 108 5 4826 114 108 113 :=
  leaf (z:=11677) (d:=50) (g:=4352) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA1_114 : Branch 7 108 5 4826 114 114 114 :=
  leaf (z:=11677) (d:=0) (g:=4642) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA1 : Cover 7 15 5 108 114 0 := cover wBackBandA1 (join (join leafBackBandA1_101 leafBackBandA1_102) (join leafBackBandA1_104 (join leafBackBandA1_108 leafBackBandA1_114)))
private theorem winBackBandA2_7_115 : Window 7 7 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_7_115
private theorem winBackBandA2_8_115 : Window 8 8 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_8_115
private theorem winBackBandA2_9_115 : Window 9 9 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_9_115
private theorem winBackBandA2_10_115 : Window 10 10 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_10_115
private theorem winBackBandA2_11_115 : Window 11 11 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_11_115
private theorem winBackBandA2_12_115 : Window 12 12 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_12_115
private theorem winBackBandA2_13_115 : Window 13 13 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_13_115
private theorem winBackBandA2_14_115 : Window 14 14 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_14_115
private theorem winBackBandA2_15_115 : Window 15 15 5 115 119 4775 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA2_15_115
private theorem wBackBandA2 : Window 7 15 5 115 119 4775 :=
  (windowS (windowS (windowS winBackBandA2_7_115 winBackBandA2_8_115) (windowS winBackBandA2_9_115 winBackBandA2_10_115)) (windowS (windowS winBackBandA2_11_115 winBackBandA2_12_115) (windowS winBackBandA2_13_115 (windowS winBackBandA2_14_115 winBackBandA2_15_115))))
private theorem leafBackBandA2_101 : Branch 7 115 5 4775 119 101 103 :=
  leaf (z:=13178) (d:=170) (g:=3952) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA2_104 : Branch 7 115 5 4775 119 104 109 :=
  leaf (z:=13178) (d:=140) (g:=4102) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA2_110 : Branch 7 115 5 4775 119 110 118 :=
  leaf (z:=13178) (d:=80) (g:=4402) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA2_119 : Branch 7 115 5 4775 119 119 119 :=
  leaf (z:=13178) (d:=0) (g:=4842) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA2 : Cover 7 15 5 115 119 0 := cover wBackBandA2 (join (join leafBackBandA2_101 leafBackBandA2_104) (join leafBackBandA2_110 leafBackBandA2_119))
private theorem winBackBandA3_7_120 : Window 7 7 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_7_120
private theorem winBackBandA3_7_125 : Window 7 7 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_7_125
private theorem winBackBandA3_8_120 : Window 8 8 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_8_120
private theorem winBackBandA3_8_125 : Window 8 8 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_8_125
private theorem winBackBandA3_9_120 : Window 9 9 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_9_120
private theorem winBackBandA3_9_125 : Window 9 9 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_9_125
private theorem winBackBandA3_10_120 : Window 10 10 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_10_120
private theorem winBackBandA3_10_125 : Window 10 10 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_10_125
private theorem winBackBandA3_11_120 : Window 11 11 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_11_120
private theorem winBackBandA3_11_125 : Window 11 11 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_11_125
private theorem winBackBandA3_12_120 : Window 12 12 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_12_120
private theorem winBackBandA3_12_125 : Window 12 12 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_12_125
private theorem winBackBandA3_13_120 : Window 13 13 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_13_120
private theorem winBackBandA3_13_125 : Window 13 13 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_13_125
private theorem winBackBandA3_14_120 : Window 14 14 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_14_120
private theorem winBackBandA3_14_125 : Window 14 14 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_14_125
private theorem winBackBandA3_15_120 : Window 15 15 5 120 124 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_15_120
private theorem winBackBandA3_15_125 : Window 15 15 5 125 126 4743 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA3_15_125
private theorem wBackBandA3 : Window 7 15 5 120 126 4743 :=
  (windowS (windowS (windowS (windowJ winBackBandA3_7_120 winBackBandA3_7_125) (windowJ winBackBandA3_8_120 winBackBandA3_8_125)) (windowS (windowJ winBackBandA3_9_120 winBackBandA3_9_125) (windowJ winBackBandA3_10_120 winBackBandA3_10_125))) (windowS (windowS (windowJ winBackBandA3_11_120 winBackBandA3_11_125) (windowJ winBackBandA3_12_120 winBackBandA3_12_125)) (windowS (windowJ winBackBandA3_13_120 winBackBandA3_13_125) (windowS (windowJ winBackBandA3_14_120 winBackBandA3_14_125) (windowJ winBackBandA3_15_120 winBackBandA3_15_125)))))
private theorem leafBackBandA3_101 : Branch 7 120 5 4743 126 101 101 :=
  leaf (z:=14368) (d:=240) (g:=3780) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA3_102 : Branch 7 120 5 4743 126 102 103 :=
  leaf (z:=14368) (d:=230) (g:=3830) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA3_104 : Branch 7 120 5 4743 126 104 107 :=
  leaf (z:=14368) (d:=210) (g:=3930) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA3_108 : Branch 7 120 5 4743 126 108 114 :=
  leaf (z:=14368) (d:=170) (g:=4130) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA3_115 : Branch 7 120 5 4743 126 115 124 :=
  leaf (z:=14368) (d:=100) (g:=4480) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA3_125 : Branch 7 120 5 4743 126 125 126 :=
  leaf (z:=14368) (d:=0) (g:=4980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA3 : Cover 7 15 5 120 126 0 := cover wBackBandA3 (join (join leafBackBandA3_101 (join leafBackBandA3_102 leafBackBandA3_104)) (join leafBackBandA3_108 (join leafBackBandA3_115 leafBackBandA3_125)))
private theorem winBackBandA4_7_127 : Window 7 7 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_7_127
private theorem winBackBandA4_7_132 : Window 7 7 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_7_132
private theorem winBackBandA4_7_137 : Window 7 7 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_7_137
private theorem winBackBandA4_8_127 : Window 8 8 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_8_127
private theorem winBackBandA4_8_132 : Window 8 8 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_8_132
private theorem winBackBandA4_8_137 : Window 8 8 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_8_137
private theorem winBackBandA4_9_127 : Window 9 9 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_9_127
private theorem winBackBandA4_9_132 : Window 9 9 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_9_132
private theorem winBackBandA4_9_137 : Window 9 9 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_9_137
private theorem winBackBandA4_10_127 : Window 10 10 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_10_127
private theorem winBackBandA4_10_132 : Window 10 10 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_10_132
private theorem winBackBandA4_10_137 : Window 10 10 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_10_137
private theorem winBackBandA4_11_127 : Window 11 11 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_11_127
private theorem winBackBandA4_11_132 : Window 11 11 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_11_132
private theorem winBackBandA4_11_137 : Window 11 11 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_11_137
private theorem winBackBandA4_12_127 : Window 12 12 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_12_127
private theorem winBackBandA4_12_132 : Window 12 12 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_12_132
private theorem winBackBandA4_12_137 : Window 12 12 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_12_137
private theorem winBackBandA4_13_127 : Window 13 13 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_13_127
private theorem winBackBandA4_13_132 : Window 13 13 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_13_132
private theorem winBackBandA4_13_137 : Window 13 13 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_13_137
private theorem winBackBandA4_14_127 : Window 14 14 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_14_127
private theorem winBackBandA4_14_132 : Window 14 14 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_14_132
private theorem winBackBandA4_14_137 : Window 14 14 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_14_137
private theorem winBackBandA4_15_127 : Window 15 15 5 127 131 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_15_127
private theorem winBackBandA4_15_132 : Window 15 15 5 132 136 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_15_132
private theorem winBackBandA4_15_137 : Window 15 15 5 137 141 4704 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA4_15_137
private theorem wBackBandA4 : Window 7 15 5 127 141 4704 :=
  (windowS (windowS (windowS (windowJ winBackBandA4_7_127 (windowJ winBackBandA4_7_132 winBackBandA4_7_137)) (windowJ winBackBandA4_8_127 (windowJ winBackBandA4_8_132 winBackBandA4_8_137))) (windowS (windowJ winBackBandA4_9_127 (windowJ winBackBandA4_9_132 winBackBandA4_9_137)) (windowJ winBackBandA4_10_127 (windowJ winBackBandA4_10_132 winBackBandA4_10_137)))) (windowS (windowS (windowJ winBackBandA4_11_127 (windowJ winBackBandA4_11_132 winBackBandA4_11_137)) (windowJ winBackBandA4_12_127 (windowJ winBackBandA4_12_132 winBackBandA4_12_137))) (windowS (windowJ winBackBandA4_13_127 (windowJ winBackBandA4_13_132 winBackBandA4_13_137)) (windowS (windowJ winBackBandA4_14_127 (windowJ winBackBandA4_14_132 winBackBandA4_14_137)) (windowJ winBackBandA4_15_127 (windowJ winBackBandA4_15_132 winBackBandA4_15_137))))))
private theorem leafBackBandA4_101 : Branch 7 127 5 4704 141 101 101 :=
  leaf (z:=16222) (d:=390) (g:=3630) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA4_102 : Branch 7 127 5 4704 141 102 104 :=
  leaf (z:=16222) (d:=380) (g:=3680) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA4_105 : Branch 7 127 5 4704 141 105 109 :=
  leaf (z:=16222) (d:=350) (g:=3830) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA4_110 : Branch 7 127 5 4704 141 110 118 :=
  leaf (z:=16222) (d:=300) (g:=4080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA4_119 : Branch 7 127 5 4704 141 119 129 :=
  leaf (z:=16222) (d:=210) (g:=4530) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA4_130 : Branch 7 127 5 4704 141 130 141 :=
  leaf (z:=16222) (d:=100) (g:=5080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA4 : Cover 7 15 5 127 141 0 := cover wBackBandA4 (join (join leafBackBandA4_101 (join leafBackBandA4_102 leafBackBandA4_105)) (join leafBackBandA4_110 (join leafBackBandA4_119 leafBackBandA4_130)))
private theorem winBackBandA5_7_142 : Window 7 7 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_7_142
private theorem winBackBandA5_7_147 : Window 7 7 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_7_147
private theorem winBackBandA5_7_152 : Window 7 7 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_7_152
private theorem winBackBandA5_7_157 : Window 7 7 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_7_157
private theorem winBackBandA5_7_162 : Window 7 7 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_7_162
private theorem winBackBandA5_8_142 : Window 8 8 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_8_142
private theorem winBackBandA5_8_147 : Window 8 8 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_8_147
private theorem winBackBandA5_8_152 : Window 8 8 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_8_152
private theorem winBackBandA5_8_157 : Window 8 8 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_8_157
private theorem winBackBandA5_8_162 : Window 8 8 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_8_162
private theorem winBackBandA5_9_142 : Window 9 9 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_9_142
private theorem winBackBandA5_9_147 : Window 9 9 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_9_147
private theorem winBackBandA5_9_152 : Window 9 9 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_9_152
private theorem winBackBandA5_9_157 : Window 9 9 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_9_157
private theorem winBackBandA5_9_162 : Window 9 9 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_9_162
private theorem winBackBandA5_10_142 : Window 10 10 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_10_142
private theorem winBackBandA5_10_147 : Window 10 10 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_10_147
private theorem winBackBandA5_10_152 : Window 10 10 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_10_152
private theorem winBackBandA5_10_157 : Window 10 10 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_10_157
private theorem winBackBandA5_10_162 : Window 10 10 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_10_162
private theorem winBackBandA5_11_142 : Window 11 11 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_11_142
private theorem winBackBandA5_11_147 : Window 11 11 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_11_147
private theorem winBackBandA5_11_152 : Window 11 11 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_11_152
private theorem winBackBandA5_11_157 : Window 11 11 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_11_157
private theorem winBackBandA5_11_162 : Window 11 11 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_11_162
private theorem winBackBandA5_12_142 : Window 12 12 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_12_142
private theorem winBackBandA5_12_147 : Window 12 12 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_12_147
private theorem winBackBandA5_12_152 : Window 12 12 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_12_152
private theorem winBackBandA5_12_157 : Window 12 12 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_12_157
private theorem winBackBandA5_12_162 : Window 12 12 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_12_162
private theorem winBackBandA5_13_142 : Window 13 13 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_13_142
private theorem winBackBandA5_13_147 : Window 13 13 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_13_147
private theorem winBackBandA5_13_152 : Window 13 13 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_13_152
private theorem winBackBandA5_13_157 : Window 13 13 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_13_157
private theorem winBackBandA5_13_162 : Window 13 13 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_13_162
private theorem winBackBandA5_14_142 : Window 14 14 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_14_142
private theorem winBackBandA5_14_147 : Window 14 14 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_14_147
private theorem winBackBandA5_14_152 : Window 14 14 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_14_152
private theorem winBackBandA5_14_157 : Window 14 14 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_14_157
private theorem winBackBandA5_14_162 : Window 14 14 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_14_162
private theorem winBackBandA5_15_142 : Window 15 15 5 142 146 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_15_142
private theorem winBackBandA5_15_147 : Window 15 15 5 147 151 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_15_147
private theorem winBackBandA5_15_152 : Window 15 15 5 152 156 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_15_152
private theorem winBackBandA5_15_157 : Window 15 15 5 157 161 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_15_157
private theorem winBackBandA5_15_162 : Window 15 15 5 162 166 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA5_15_162
private theorem wBackBandA5 : Window 7 15 5 142 166 4636 :=
  (windowS (windowS (windowS (windowJ (windowJ winBackBandA5_7_142 winBackBandA5_7_147) (windowJ winBackBandA5_7_152 (windowJ winBackBandA5_7_157 winBackBandA5_7_162))) (windowJ (windowJ winBackBandA5_8_142 winBackBandA5_8_147) (windowJ winBackBandA5_8_152 (windowJ winBackBandA5_8_157 winBackBandA5_8_162)))) (windowS (windowJ (windowJ winBackBandA5_9_142 winBackBandA5_9_147) (windowJ winBackBandA5_9_152 (windowJ winBackBandA5_9_157 winBackBandA5_9_162))) (windowJ (windowJ winBackBandA5_10_142 winBackBandA5_10_147) (windowJ winBackBandA5_10_152 (windowJ winBackBandA5_10_157 winBackBandA5_10_162))))) (windowS (windowS (windowJ (windowJ winBackBandA5_11_142 winBackBandA5_11_147) (windowJ winBackBandA5_11_152 (windowJ winBackBandA5_11_157 winBackBandA5_11_162))) (windowJ (windowJ winBackBandA5_12_142 winBackBandA5_12_147) (windowJ winBackBandA5_12_152 (windowJ winBackBandA5_12_157 winBackBandA5_12_162)))) (windowS (windowJ (windowJ winBackBandA5_13_142 winBackBandA5_13_147) (windowJ winBackBandA5_13_152 (windowJ winBackBandA5_13_157 winBackBandA5_13_162))) (windowS (windowJ (windowJ winBackBandA5_14_142 winBackBandA5_14_147) (windowJ winBackBandA5_14_152 (windowJ winBackBandA5_14_157 winBackBandA5_14_162))) (windowJ (windowJ winBackBandA5_15_142 winBackBandA5_15_147) (windowJ winBackBandA5_15_152 (windowJ winBackBandA5_15_157 winBackBandA5_15_162)))))))
private theorem leafBackBandA5_101 : Branch 7 142 5 4636 166 101 104 :=
  leaf (z:=21065) (d:=640) (g:=3380) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_105 : Branch 7 142 5 4636 166 105 112 :=
  leaf (z:=21065) (d:=600) (g:=3580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_113 : Branch 7 142 5 4636 166 113 124 :=
  leaf (z:=21065) (d:=520) (g:=3980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_125 : Branch 7 142 5 4636 166 125 138 :=
  leaf (z:=21065) (d:=400) (g:=4580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_139 : Branch 7 142 5 4636 166 139 151 :=
  leaf (z:=21065) (d:=260) (g:=5280) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_152 : Branch 7 142 5 4636 166 152 160 :=
  leaf (z:=21065) (d:=130) (g:=5930) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_161 : Branch 7 142 5 4636 166 161 165 :=
  leaf (z:=21065) (d:=40) (g:=6380) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA5_166 : Branch 7 142 5 4636 166 166 166 :=
  leaf (z:=21065) (d:=0) (g:=6620) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA5 : Cover 7 15 5 142 166 0 := cover wBackBandA5 (join (join (join leafBackBandA5_101 leafBackBandA5_105) (join leafBackBandA5_113 leafBackBandA5_125)) (join (join leafBackBandA5_139 leafBackBandA5_152) (join leafBackBandA5_161 leafBackBandA5_166)))
private theorem winBackBandA6_7_167 : Window 7 7 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_7_167
private theorem winBackBandA6_7_172 : Window 7 7 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_7_172
private theorem winBackBandA6_7_177 : Window 7 7 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_7_177
private theorem winBackBandA6_8_167 : Window 8 8 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_8_167
private theorem winBackBandA6_8_172 : Window 8 8 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_8_172
private theorem winBackBandA6_8_177 : Window 8 8 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_8_177
private theorem winBackBandA6_9_167 : Window 9 9 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_9_167
private theorem winBackBandA6_9_172 : Window 9 9 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_9_172
private theorem winBackBandA6_9_177 : Window 9 9 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_9_177
private theorem winBackBandA6_10_167 : Window 10 10 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_10_167
private theorem winBackBandA6_10_172 : Window 10 10 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_10_172
private theorem winBackBandA6_10_177 : Window 10 10 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_10_177
private theorem winBackBandA6_11_167 : Window 11 11 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_11_167
private theorem winBackBandA6_11_172 : Window 11 11 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_11_172
private theorem winBackBandA6_11_177 : Window 11 11 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_11_177
private theorem winBackBandA6_12_167 : Window 12 12 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_12_167
private theorem winBackBandA6_12_172 : Window 12 12 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_12_172
private theorem winBackBandA6_12_177 : Window 12 12 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_12_177
private theorem winBackBandA6_13_167 : Window 13 13 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_13_167
private theorem winBackBandA6_13_172 : Window 13 13 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_13_172
private theorem winBackBandA6_13_177 : Window 13 13 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_13_177
private theorem winBackBandA6_14_167 : Window 14 14 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_14_167
private theorem winBackBandA6_14_172 : Window 14 14 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_14_172
private theorem winBackBandA6_14_177 : Window 14 14 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_14_177
private theorem winBackBandA6_15_167 : Window 15 15 5 167 171 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_15_167
private theorem winBackBandA6_15_172 : Window 15 15 5 172 176 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_15_172
private theorem winBackBandA6_15_177 : Window 15 15 5 177 178 4460 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandA6_15_177
private theorem wBackBandA6 : Window 7 15 5 167 178 4460 :=
  (windowS (windowS (windowS (windowJ winBackBandA6_7_167 (windowJ winBackBandA6_7_172 winBackBandA6_7_177)) (windowJ winBackBandA6_8_167 (windowJ winBackBandA6_8_172 winBackBandA6_8_177))) (windowS (windowJ winBackBandA6_9_167 (windowJ winBackBandA6_9_172 winBackBandA6_9_177)) (windowJ winBackBandA6_10_167 (windowJ winBackBandA6_10_172 winBackBandA6_10_177)))) (windowS (windowS (windowJ winBackBandA6_11_167 (windowJ winBackBandA6_11_172 winBackBandA6_11_177)) (windowJ winBackBandA6_12_167 (windowJ winBackBandA6_12_172 winBackBandA6_12_177))) (windowS (windowJ winBackBandA6_13_167 (windowJ winBackBandA6_13_172 winBackBandA6_13_177)) (windowS (windowJ winBackBandA6_14_167 (windowJ winBackBandA6_14_172 winBackBandA6_14_177)) (windowJ winBackBandA6_15_167 (windowJ winBackBandA6_15_172 winBackBandA6_15_177))))))
private theorem leafBackBandA6_101 : Branch 7 167 5 4460 178 101 115 :=
  leaf (z:=32738) (d:=760) (g:=3260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA6_116 : Branch 7 167 5 4460 178 116 137 :=
  leaf (z:=32738) (d:=610) (g:=4010) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA6_138 : Branch 7 167 5 4460 178 138 158 :=
  leaf (z:=32738) (d:=390) (g:=5110) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA6_159 : Branch 7 167 5 4460 178 159 171 :=
  leaf (z:=32738) (d:=180) (g:=6160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandA6_172 : Branch 7 167 5 4460 178 172 178 :=
  leaf (z:=32738) (d:=50) (g:=6810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandA6 : Cover 7 15 5 167 178 0 := cover wBackBandA6 (join (join leafBackBandA6_101 leafBackBandA6_116) (join leafBackBandA6_138 (join leafBackBandA6_159 leafBackBandA6_172)))
theorem certifiedBackBandA : Cover 7 15 5 101 178 0 := (merge (merge cBackBandA0 (merge cBackBandA1 cBackBandA2)) (merge (merge cBackBandA3 cBackBandA4) (merge cBackBandA5 cBackBandA6)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

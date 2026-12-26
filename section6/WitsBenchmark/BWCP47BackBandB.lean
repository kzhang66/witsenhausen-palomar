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
theorem checkBackBandB0_16_101 : ∀ u : Fin 5, Verify 16 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_16_106 : ∀ u : Fin 5, Verify 16 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_16_111 : ∀ u : Fin 5, Verify 16 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_17_101 : ∀ u : Fin 5, Verify 17 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_17_106 : ∀ u : Fin 5, Verify 17 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_17_111 : ∀ u : Fin 5, Verify 17 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_18_101 : ∀ u : Fin 5, Verify 18 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_18_106 : ∀ u : Fin 5, Verify 18 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_18_111 : ∀ u : Fin 5, Verify 18 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_19_101 : ∀ u : Fin 5, Verify 19 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_19_106 : ∀ u : Fin 5, Verify 19 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_19_111 : ∀ u : Fin 5, Verify 19 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_20_101 : ∀ u : Fin 5, Verify 20 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_20_106 : ∀ u : Fin 5, Verify 20 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 106 5 5025 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB0_20_111 : ∀ u : Fin 5, Verify 20 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_21_101 : ∀ u : Fin 5, Verify 21 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_21_106 : ∀ u : Fin 5, Verify 21 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_21_111 : ∀ u : Fin 5, Verify 21 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_22_101 : ∀ u : Fin 5, Verify 22 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_22_106 : ∀ u : Fin 5, Verify 22 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_22_111 : ∀ u : Fin 5, Verify 22 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_23_101 : ∀ u : Fin 5, Verify 23 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_23_106 : ∀ u : Fin 5, Verify 23 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_23_111 : ∀ u : Fin 5, Verify 23 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_24_101 : ∀ u : Fin 5, Verify 24 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_24_106 : ∀ u : Fin 5, Verify 24 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_24_111 : ∀ u : Fin 5, Verify 24 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_25_101 : ∀ u : Fin 5, Verify 25 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 101 5 5025 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB0_25_106 : ∀ u : Fin 5, Verify 25 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_25_111 : ∀ u : Fin 5, Verify 25 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_26_101 : ∀ u : Fin 5, Verify 26 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_26_106 : ∀ u : Fin 5, Verify 26 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_26_111 : ∀ u : Fin 5, Verify 26 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_27_101 : ∀ u : Fin 5, Verify 27 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_27_106 : ∀ u : Fin 5, Verify 27 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_27_111 : ∀ u : Fin 5, Verify 27 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_28_101 : ∀ u : Fin 5, Verify 28 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_28_106 : ∀ u : Fin 5, Verify 28 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_28_111 : ∀ u : Fin 5, Verify 28 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_29_101 : ∀ u : Fin 5, Verify 29 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_29_106 : ∀ u : Fin 5, Verify 29 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_29_111 : ∀ u : Fin 5, Verify 29 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 111 5 5025 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB0_30_101 : ∀ u : Fin 5, Verify 30 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_30_106 : ∀ u : Fin 5, Verify 30 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_30_111 : ∀ u : Fin 5, Verify 30 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_31_101 : ∀ u : Fin 5, Verify 31 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_31_106 : ∀ u : Fin 5, Verify 31 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_31_111 : ∀ u : Fin 5, Verify 31 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_32_101 : ∀ u : Fin 5, Verify 32 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_32_106 : ∀ u : Fin 5, Verify 32 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_32_111 : ∀ u : Fin 5, Verify 32 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_33_101 : ∀ u : Fin 5, Verify 33 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_33_106 : ∀ u : Fin 5, Verify 33 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_33_111 : ∀ u : Fin 5, Verify 33 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_34_101 : ∀ u : Fin 5, Verify 34 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_34_106 : ∀ u : Fin 5, Verify 34 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 106 5 5025 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB0_34_111 : ∀ u : Fin 5, Verify 34 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_35_101 : ∀ u : Fin 5, Verify 35 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_35_106 : ∀ u : Fin 5, Verify 35 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_35_111 : ∀ u : Fin 5, Verify 35 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_36_101 : ∀ u : Fin 5, Verify 36 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_36_106 : ∀ u : Fin 5, Verify 36 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_36_111 : ∀ u : Fin 5, Verify 36 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_37_101 : ∀ u : Fin 5, Verify 37 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_37_106 : ∀ u : Fin 5, Verify 37 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_37_111 : ∀ u : Fin 5, Verify 37 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_38_101 : ∀ u : Fin 5, Verify 38 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 101 5 5025 (by decide +kernel)
theorem checkBackBandB0_38_106 : ∀ u : Fin 5, Verify 38 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_38_111 : ∀ u : Fin 5, Verify 38 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB0_39_101 : ∀ u : Fin 5, Verify 39 5 (101+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (101+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (101+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 101 5 5025 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB0_39_106 : ∀ u : Fin 5, Verify 39 5 (106+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (106+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (106+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 106 5 5025 (by decide +kernel)
theorem checkBackBandB0_39_111 : ∀ u : Fin 5, Verify 39 5 (111+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (111+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (111+u.val)) 5025 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 111 5 5025 (by decide +kernel)
theorem checkBackBandB1_16_116 : ∀ u : Fin 5, Verify 16 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_16_121 : ∀ u : Fin 5, Verify 16 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_16_126 : ∀ u : Fin 5, Verify 16 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_16_131 : ∀ u : Fin 5, Verify 16 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_16_136 : ∀ u : Fin 5, Verify 16 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_17_116 : ∀ u : Fin 5, Verify 17 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_17_121 : ∀ u : Fin 5, Verify 17 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_17_126 : ∀ u : Fin 5, Verify 17 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_17_131 : ∀ u : Fin 5, Verify 17 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_17_136 : ∀ u : Fin 5, Verify 17 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_18_116 : ∀ u : Fin 5, Verify 18 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_18_121 : ∀ u : Fin 5, Verify 18 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 121 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_18_126 : ∀ u : Fin 5, Verify 18 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_18_131 : ∀ u : Fin 5, Verify 18 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_18_136 : ∀ u : Fin 5, Verify 18 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_19_116 : ∀ u : Fin 5, Verify 19 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_19_121 : ∀ u : Fin 5, Verify 19 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_19_126 : ∀ u : Fin 5, Verify 19 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_19_131 : ∀ u : Fin 5, Verify 19 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_19_136 : ∀ u : Fin 5, Verify 19 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_20_116 : ∀ u : Fin 5, Verify 20 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_20_121 : ∀ u : Fin 5, Verify 20 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_20_126 : ∀ u : Fin 5, Verify 20 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_20_131 : ∀ u : Fin 5, Verify 20 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_20_136 : ∀ u : Fin 5, Verify 20 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_21_116 : ∀ u : Fin 5, Verify 21 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 116 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_21_121 : ∀ u : Fin 5, Verify 21 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_21_126 : ∀ u : Fin 5, Verify 21 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_21_131 : ∀ u : Fin 5, Verify 21 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_21_136 : ∀ u : Fin 5, Verify 21 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_22_116 : ∀ u : Fin 5, Verify 22 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_22_121 : ∀ u : Fin 5, Verify 22 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_22_126 : ∀ u : Fin 5, Verify 22 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_22_131 : ∀ u : Fin 5, Verify 22 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_22_136 : ∀ u : Fin 5, Verify 22 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_23_116 : ∀ u : Fin 5, Verify 23 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_23_121 : ∀ u : Fin 5, Verify 23 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_23_126 : ∀ u : Fin 5, Verify 23 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_23_131 : ∀ u : Fin 5, Verify 23 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_23_136 : ∀ u : Fin 5, Verify 23 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 136 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_24_116 : ∀ u : Fin 5, Verify 24 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_24_121 : ∀ u : Fin 5, Verify 24 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_24_126 : ∀ u : Fin 5, Verify 24 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_24_131 : ∀ u : Fin 5, Verify 24 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_24_136 : ∀ u : Fin 5, Verify 24 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_25_116 : ∀ u : Fin 5, Verify 25 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_25_121 : ∀ u : Fin 5, Verify 25 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_25_126 : ∀ u : Fin 5, Verify 25 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_25_131 : ∀ u : Fin 5, Verify 25 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_25_136 : ∀ u : Fin 5, Verify 25 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_26_116 : ∀ u : Fin 5, Verify 26 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_26_121 : ∀ u : Fin 5, Verify 26 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_26_126 : ∀ u : Fin 5, Verify 26 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_26_131 : ∀ u : Fin 5, Verify 26 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 131 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_26_136 : ∀ u : Fin 5, Verify 26 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_27_116 : ∀ u : Fin 5, Verify 27 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_27_121 : ∀ u : Fin 5, Verify 27 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_27_126 : ∀ u : Fin 5, Verify 27 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_27_131 : ∀ u : Fin 5, Verify 27 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_27_136 : ∀ u : Fin 5, Verify 27 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_28_116 : ∀ u : Fin 5, Verify 28 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_28_121 : ∀ u : Fin 5, Verify 28 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_28_126 : ∀ u : Fin 5, Verify 28 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_28_131 : ∀ u : Fin 5, Verify 28 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_28_136 : ∀ u : Fin 5, Verify 28 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_29_116 : ∀ u : Fin 5, Verify 29 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_29_121 : ∀ u : Fin 5, Verify 29 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_29_126 : ∀ u : Fin 5, Verify 29 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 126 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_29_131 : ∀ u : Fin 5, Verify 29 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_29_136 : ∀ u : Fin 5, Verify 29 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_30_116 : ∀ u : Fin 5, Verify 30 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_30_121 : ∀ u : Fin 5, Verify 30 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_30_126 : ∀ u : Fin 5, Verify 30 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_30_131 : ∀ u : Fin 5, Verify 30 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_30_136 : ∀ u : Fin 5, Verify 30 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_31_116 : ∀ u : Fin 5, Verify 31 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_31_121 : ∀ u : Fin 5, Verify 31 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_31_126 : ∀ u : Fin 5, Verify 31 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_31_131 : ∀ u : Fin 5, Verify 31 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_31_136 : ∀ u : Fin 5, Verify 31 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_32_116 : ∀ u : Fin 5, Verify 32 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_32_121 : ∀ u : Fin 5, Verify 32 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 121 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_32_126 : ∀ u : Fin 5, Verify 32 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_32_131 : ∀ u : Fin 5, Verify 32 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_32_136 : ∀ u : Fin 5, Verify 32 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_33_116 : ∀ u : Fin 5, Verify 33 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_33_121 : ∀ u : Fin 5, Verify 33 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_33_126 : ∀ u : Fin 5, Verify 33 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_33_131 : ∀ u : Fin 5, Verify 33 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_33_136 : ∀ u : Fin 5, Verify 33 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_34_116 : ∀ u : Fin 5, Verify 34 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_34_121 : ∀ u : Fin 5, Verify 34 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_34_126 : ∀ u : Fin 5, Verify 34 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_34_131 : ∀ u : Fin 5, Verify 34 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_34_136 : ∀ u : Fin 5, Verify 34 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_35_116 : ∀ u : Fin 5, Verify 35 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 116 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_35_121 : ∀ u : Fin 5, Verify 35 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_35_126 : ∀ u : Fin 5, Verify 35 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_35_131 : ∀ u : Fin 5, Verify 35 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_35_136 : ∀ u : Fin 5, Verify 35 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_36_116 : ∀ u : Fin 5, Verify 36 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_36_121 : ∀ u : Fin 5, Verify 36 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_36_126 : ∀ u : Fin 5, Verify 36 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_36_131 : ∀ u : Fin 5, Verify 36 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_36_136 : ∀ u : Fin 5, Verify 36 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_37_116 : ∀ u : Fin 5, Verify 37 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_37_121 : ∀ u : Fin 5, Verify 37 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_37_126 : ∀ u : Fin 5, Verify 37 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_37_131 : ∀ u : Fin 5, Verify 37 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_37_136 : ∀ u : Fin 5, Verify 37 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 136 5 4883 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB1_38_116 : ∀ u : Fin 5, Verify 38 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_38_121 : ∀ u : Fin 5, Verify 38 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_38_126 : ∀ u : Fin 5, Verify 38 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_38_131 : ∀ u : Fin 5, Verify 38 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_38_136 : ∀ u : Fin 5, Verify 38 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB1_39_116 : ∀ u : Fin 5, Verify 39 5 (116+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (116+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (116+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 116 5 4883 (by decide +kernel)
theorem checkBackBandB1_39_121 : ∀ u : Fin 5, Verify 39 5 (121+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (121+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (121+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 121 5 4883 (by decide +kernel)
theorem checkBackBandB1_39_126 : ∀ u : Fin 5, Verify 39 5 (126+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (126+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (126+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 126 5 4883 (by decide +kernel)
theorem checkBackBandB1_39_131 : ∀ u : Fin 5, Verify 39 5 (131+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (131+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (131+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 131 5 4883 (by decide +kernel)
theorem checkBackBandB1_39_136 : ∀ u : Fin 5, Verify 39 5 (136+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (136+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (136+u.val)) 4883 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 136 5 4883 (by decide +kernel)
theorem checkBackBandB2_16_141 : ∀ u : Fin 5, Verify 16 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_16_146 : ∀ u : Fin 5, Verify 16 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_16_151 : ∀ u : Fin 5, Verify 16 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_16_156 : ∀ u : Fin 5, Verify 16 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 156 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_16_161 : ∀ u : Fin 5, Verify 16 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_16_166 : ∀ u : Fin 5, Verify 16 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_141 : ∀ u : Fin 5, Verify 17 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_146 : ∀ u : Fin 5, Verify 17 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_151 : ∀ u : Fin 5, Verify 17 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_156 : ∀ u : Fin 5, Verify 17 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_161 : ∀ u : Fin 5, Verify 17 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_17_166 : ∀ u : Fin 5, Verify 17 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_141 : ∀ u : Fin 5, Verify 18 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_146 : ∀ u : Fin 5, Verify 18 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_151 : ∀ u : Fin 5, Verify 18 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_156 : ∀ u : Fin 5, Verify 18 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_161 : ∀ u : Fin 5, Verify 18 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_18_166 : ∀ u : Fin 5, Verify 18 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 166 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_19_141 : ∀ u : Fin 5, Verify 19 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_19_146 : ∀ u : Fin 5, Verify 19 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_19_151 : ∀ u : Fin 5, Verify 19 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_19_156 : ∀ u : Fin 5, Verify 19 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_19_161 : ∀ u : Fin 5, Verify 19 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_19_166 : ∀ u : Fin 5, Verify 19 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_141 : ∀ u : Fin 5, Verify 20 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_146 : ∀ u : Fin 5, Verify 20 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_151 : ∀ u : Fin 5, Verify 20 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_156 : ∀ u : Fin 5, Verify 20 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_161 : ∀ u : Fin 5, Verify 20 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_20_166 : ∀ u : Fin 5, Verify 20 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_21_141 : ∀ u : Fin 5, Verify 21 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_21_146 : ∀ u : Fin 5, Verify 21 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 146 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_21_151 : ∀ u : Fin 5, Verify 21 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_21_156 : ∀ u : Fin 5, Verify 21 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_21_161 : ∀ u : Fin 5, Verify 21 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_21_166 : ∀ u : Fin 5, Verify 21 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_141 : ∀ u : Fin 5, Verify 22 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_146 : ∀ u : Fin 5, Verify 22 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_151 : ∀ u : Fin 5, Verify 22 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_156 : ∀ u : Fin 5, Verify 22 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_161 : ∀ u : Fin 5, Verify 22 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_22_166 : ∀ u : Fin 5, Verify 22 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_23_141 : ∀ u : Fin 5, Verify 23 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_23_146 : ∀ u : Fin 5, Verify 23 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_23_151 : ∀ u : Fin 5, Verify 23 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_23_156 : ∀ u : Fin 5, Verify 23 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 156 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_23_161 : ∀ u : Fin 5, Verify 23 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_23_166 : ∀ u : Fin 5, Verify 23 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_141 : ∀ u : Fin 5, Verify 24 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_146 : ∀ u : Fin 5, Verify 24 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_151 : ∀ u : Fin 5, Verify 24 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_156 : ∀ u : Fin 5, Verify 24 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_161 : ∀ u : Fin 5, Verify 24 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_24_166 : ∀ u : Fin 5, Verify 24 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_141 : ∀ u : Fin 5, Verify 25 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_146 : ∀ u : Fin 5, Verify 25 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_151 : ∀ u : Fin 5, Verify 25 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_156 : ∀ u : Fin 5, Verify 25 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_161 : ∀ u : Fin 5, Verify 25 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_25_166 : ∀ u : Fin 5, Verify 25 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 166 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_26_141 : ∀ u : Fin 5, Verify 26 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_26_146 : ∀ u : Fin 5, Verify 26 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_26_151 : ∀ u : Fin 5, Verify 26 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_26_156 : ∀ u : Fin 5, Verify 26 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_26_161 : ∀ u : Fin 5, Verify 26 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_26_166 : ∀ u : Fin 5, Verify 26 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_141 : ∀ u : Fin 5, Verify 27 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_146 : ∀ u : Fin 5, Verify 27 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_151 : ∀ u : Fin 5, Verify 27 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_156 : ∀ u : Fin 5, Verify 27 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_161 : ∀ u : Fin 5, Verify 27 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_27_166 : ∀ u : Fin 5, Verify 27 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_28_141 : ∀ u : Fin 5, Verify 28 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_28_146 : ∀ u : Fin 5, Verify 28 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 146 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_28_151 : ∀ u : Fin 5, Verify 28 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_28_156 : ∀ u : Fin 5, Verify 28 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_28_161 : ∀ u : Fin 5, Verify 28 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_28_166 : ∀ u : Fin 5, Verify 28 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_141 : ∀ u : Fin 5, Verify 29 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_146 : ∀ u : Fin 5, Verify 29 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_151 : ∀ u : Fin 5, Verify 29 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_156 : ∀ u : Fin 5, Verify 29 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_161 : ∀ u : Fin 5, Verify 29 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_29_166 : ∀ u : Fin 5, Verify 29 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_30_141 : ∀ u : Fin 5, Verify 30 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_30_146 : ∀ u : Fin 5, Verify 30 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_30_151 : ∀ u : Fin 5, Verify 30 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_30_156 : ∀ u : Fin 5, Verify 30 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 156 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_30_161 : ∀ u : Fin 5, Verify 30 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_30_166 : ∀ u : Fin 5, Verify 30 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_141 : ∀ u : Fin 5, Verify 31 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_146 : ∀ u : Fin 5, Verify 31 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_151 : ∀ u : Fin 5, Verify 31 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_156 : ∀ u : Fin 5, Verify 31 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_161 : ∀ u : Fin 5, Verify 31 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_31_166 : ∀ u : Fin 5, Verify 31 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_141 : ∀ u : Fin 5, Verify 32 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_146 : ∀ u : Fin 5, Verify 32 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_151 : ∀ u : Fin 5, Verify 32 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_156 : ∀ u : Fin 5, Verify 32 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_161 : ∀ u : Fin 5, Verify 32 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_32_166 : ∀ u : Fin 5, Verify 32 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 166 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_33_141 : ∀ u : Fin 5, Verify 33 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_33_146 : ∀ u : Fin 5, Verify 33 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_33_151 : ∀ u : Fin 5, Verify 33 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_33_156 : ∀ u : Fin 5, Verify 33 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_33_161 : ∀ u : Fin 5, Verify 33 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_33_166 : ∀ u : Fin 5, Verify 33 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_141 : ∀ u : Fin 5, Verify 34 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_146 : ∀ u : Fin 5, Verify 34 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_151 : ∀ u : Fin 5, Verify 34 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_156 : ∀ u : Fin 5, Verify 34 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_161 : ∀ u : Fin 5, Verify 34 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_34_166 : ∀ u : Fin 5, Verify 34 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_35_141 : ∀ u : Fin 5, Verify 35 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_35_146 : ∀ u : Fin 5, Verify 35 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 146 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_35_151 : ∀ u : Fin 5, Verify 35 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_35_156 : ∀ u : Fin 5, Verify 35 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_35_161 : ∀ u : Fin 5, Verify 35 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_35_166 : ∀ u : Fin 5, Verify 35 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_141 : ∀ u : Fin 5, Verify 36 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_146 : ∀ u : Fin 5, Verify 36 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_151 : ∀ u : Fin 5, Verify 36 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_156 : ∀ u : Fin 5, Verify 36 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_161 : ∀ u : Fin 5, Verify 36 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_36_166 : ∀ u : Fin 5, Verify 36 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_37_141 : ∀ u : Fin 5, Verify 37 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_37_146 : ∀ u : Fin 5, Verify 37 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_37_151 : ∀ u : Fin 5, Verify 37 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_37_156 : ∀ u : Fin 5, Verify 37 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 156 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB2_37_161 : ∀ u : Fin 5, Verify 37 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_37_166 : ∀ u : Fin 5, Verify 37 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_141 : ∀ u : Fin 5, Verify 38 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_146 : ∀ u : Fin 5, Verify 38 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_151 : ∀ u : Fin 5, Verify 38 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_156 : ∀ u : Fin 5, Verify 38 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_161 : ∀ u : Fin 5, Verify 38 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_38_166 : ∀ u : Fin 5, Verify 38 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 166 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_141 : ∀ u : Fin 5, Verify 39 5 (141+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (141+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (141+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 141 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_146 : ∀ u : Fin 5, Verify 39 5 (146+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (146+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (146+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 146 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_151 : ∀ u : Fin 5, Verify 39 5 (151+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (151+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 151 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_156 : ∀ u : Fin 5, Verify 39 5 (156+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (156+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 156 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_161 : ∀ u : Fin 5, Verify 39 5 (161+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (161+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 161 5 4683 (by decide +kernel)
theorem checkBackBandB2_39_166 : ∀ u : Fin 5, Verify 39 5 (166+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (166+u.val)) 4683 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 166 5 4683 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB3_16_171 : ∀ u : Fin 5, Verify 16 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_16_176 : ∀ u : Fin 5, Verify 16 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_17_171 : ∀ u : Fin 5, Verify 17 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_17_176 : ∀ u : Fin 5, Verify 17 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_18_171 : ∀ u : Fin 5, Verify 18 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_18_176 : ∀ u : Fin 5, Verify 18 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_19_171 : ∀ u : Fin 5, Verify 19 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_19_176 : ∀ u : Fin 5, Verify 19 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_20_171 : ∀ u : Fin 5, Verify 20 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_20_176 : ∀ u : Fin 5, Verify 20 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_21_171 : ∀ u : Fin 5, Verify 21 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_21_176 : ∀ u : Fin 5, Verify 21 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_22_171 : ∀ u : Fin 5, Verify 22 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_22_176 : ∀ u : Fin 5, Verify 22 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 176 5 4368 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB3_23_171 : ∀ u : Fin 5, Verify 23 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_23_176 : ∀ u : Fin 5, Verify 23 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_24_171 : ∀ u : Fin 5, Verify 24 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_24_176 : ∀ u : Fin 5, Verify 24 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_25_171 : ∀ u : Fin 5, Verify 25 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_25_176 : ∀ u : Fin 5, Verify 25 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_26_171 : ∀ u : Fin 5, Verify 26 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_26_176 : ∀ u : Fin 5, Verify 26 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_27_171 : ∀ u : Fin 5, Verify 27 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_27_176 : ∀ u : Fin 5, Verify 27 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_28_171 : ∀ u : Fin 5, Verify 28 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_28_176 : ∀ u : Fin 5, Verify 28 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_29_171 : ∀ u : Fin 5, Verify 29 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_29_176 : ∀ u : Fin 5, Verify 29 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 176 5 4368 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB3_30_171 : ∀ u : Fin 5, Verify 30 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_30_176 : ∀ u : Fin 5, Verify 30 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_31_171 : ∀ u : Fin 5, Verify 31 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_31_176 : ∀ u : Fin 5, Verify 31 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_32_171 : ∀ u : Fin 5, Verify 32 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_32_176 : ∀ u : Fin 5, Verify 32 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_33_171 : ∀ u : Fin 5, Verify 33 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_33_176 : ∀ u : Fin 5, Verify 33 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_34_171 : ∀ u : Fin 5, Verify 34 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_34_176 : ∀ u : Fin 5, Verify 34 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_35_171 : ∀ u : Fin 5, Verify 35 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_35_176 : ∀ u : Fin 5, Verify 35 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_36_171 : ∀ u : Fin 5, Verify 36 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_36_176 : ∀ u : Fin 5, Verify 36 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 176 5 4368 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB3_37_171 : ∀ u : Fin 5, Verify 37 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_37_176 : ∀ u : Fin 5, Verify 37 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_38_171 : ∀ u : Fin 5, Verify 38 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_38_176 : ∀ u : Fin 5, Verify 38 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB3_39_171 : ∀ u : Fin 5, Verify 39 5 (171+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (171+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (171+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 171 5 4368 (by decide +kernel)
theorem checkBackBandB3_39_176 : ∀ u : Fin 5, Verify 39 5 (176+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (176+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 176 5 4368 (by decide +kernel)
theorem checkBackBandB4_16_181 : ∀ u : Fin 1, Verify 16 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 16 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_17_181 : ∀ u : Fin 1, Verify 17 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 17 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_18_181 : ∀ u : Fin 1, Verify 18 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 18 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_19_181 : ∀ u : Fin 1, Verify 19 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 19 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_20_181 : ∀ u : Fin 1, Verify 20 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 20 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_21_181 : ∀ u : Fin 1, Verify 21 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 21 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_22_181 : ∀ u : Fin 1, Verify 22 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 22 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_23_181 : ∀ u : Fin 1, Verify 23 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 23 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 181 1 4233 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB4_24_181 : ∀ u : Fin 1, Verify 24 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 24 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_25_181 : ∀ u : Fin 1, Verify 25 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 25 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_26_181 : ∀ u : Fin 1, Verify 26 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 26 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_27_181 : ∀ u : Fin 1, Verify 27 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 27 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_28_181 : ∀ u : Fin 1, Verify 28 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 28 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_29_181 : ∀ u : Fin 1, Verify 29 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 29 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_30_181 : ∀ u : Fin 1, Verify 30 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 30 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_31_181 : ∀ u : Fin 1, Verify 31 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 31 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_32_181 : ∀ u : Fin 1, Verify 32 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 32 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 32 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 32 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_33_181 : ∀ u : Fin 1, Verify 33 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 33 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 33 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 33 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_34_181 : ∀ u : Fin 1, Verify 34 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 34 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 34 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 34 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_35_181 : ∀ u : Fin 1, Verify 35 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 35 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 35 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 35 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_36_181 : ∀ u : Fin 1, Verify 36 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 36 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 36 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 36 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_37_181 : ∀ u : Fin 1, Verify 37 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 37 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 37 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 37 5 181 1 4233 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBandB4_38_181 : ∀ u : Fin 1, Verify 38 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 38 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 38 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 38 5 181 1 4233 (by decide +kernel)
theorem checkBackBandB4_39_181 : ∀ u : Fin 1, Verify 39 5 (181+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 39 (181+u.val)) ((fun s j => 158+(15*s+7*j)/10) 39 (181+u.val)) 4233 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 39 5 181 1 4233 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackBandB0_16_101 : Window 16 16 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_16_101
private theorem winBackBandB0_16_106 : Window 16 16 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_16_106
private theorem winBackBandB0_16_111 : Window 16 16 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_16_111
private theorem winBackBandB0_17_101 : Window 17 17 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_17_101
private theorem winBackBandB0_17_106 : Window 17 17 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_17_106
private theorem winBackBandB0_17_111 : Window 17 17 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_17_111
private theorem winBackBandB0_18_101 : Window 18 18 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_18_101
private theorem winBackBandB0_18_106 : Window 18 18 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_18_106
private theorem winBackBandB0_18_111 : Window 18 18 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_18_111
private theorem winBackBandB0_19_101 : Window 19 19 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_19_101
private theorem winBackBandB0_19_106 : Window 19 19 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_19_106
private theorem winBackBandB0_19_111 : Window 19 19 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_19_111
private theorem winBackBandB0_20_101 : Window 20 20 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_20_101
private theorem winBackBandB0_20_106 : Window 20 20 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_20_106
private theorem winBackBandB0_20_111 : Window 20 20 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_20_111
private theorem winBackBandB0_21_101 : Window 21 21 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_21_101
private theorem winBackBandB0_21_106 : Window 21 21 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_21_106
private theorem winBackBandB0_21_111 : Window 21 21 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_21_111
private theorem winBackBandB0_22_101 : Window 22 22 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_22_101
private theorem winBackBandB0_22_106 : Window 22 22 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_22_106
private theorem winBackBandB0_22_111 : Window 22 22 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_22_111
private theorem winBackBandB0_23_101 : Window 23 23 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_23_101
private theorem winBackBandB0_23_106 : Window 23 23 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_23_106
private theorem winBackBandB0_23_111 : Window 23 23 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_23_111
private theorem winBackBandB0_24_101 : Window 24 24 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_24_101
private theorem winBackBandB0_24_106 : Window 24 24 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_24_106
private theorem winBackBandB0_24_111 : Window 24 24 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_24_111
private theorem winBackBandB0_25_101 : Window 25 25 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_25_101
private theorem winBackBandB0_25_106 : Window 25 25 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_25_106
private theorem winBackBandB0_25_111 : Window 25 25 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_25_111
private theorem winBackBandB0_26_101 : Window 26 26 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_26_101
private theorem winBackBandB0_26_106 : Window 26 26 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_26_106
private theorem winBackBandB0_26_111 : Window 26 26 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_26_111
private theorem winBackBandB0_27_101 : Window 27 27 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_27_101
private theorem winBackBandB0_27_106 : Window 27 27 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_27_106
private theorem winBackBandB0_27_111 : Window 27 27 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_27_111
private theorem winBackBandB0_28_101 : Window 28 28 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_28_101
private theorem winBackBandB0_28_106 : Window 28 28 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_28_106
private theorem winBackBandB0_28_111 : Window 28 28 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_28_111
private theorem winBackBandB0_29_101 : Window 29 29 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_29_101
private theorem winBackBandB0_29_106 : Window 29 29 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_29_106
private theorem winBackBandB0_29_111 : Window 29 29 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_29_111
private theorem winBackBandB0_30_101 : Window 30 30 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_30_101
private theorem winBackBandB0_30_106 : Window 30 30 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_30_106
private theorem winBackBandB0_30_111 : Window 30 30 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_30_111
private theorem winBackBandB0_31_101 : Window 31 31 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_31_101
private theorem winBackBandB0_31_106 : Window 31 31 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_31_106
private theorem winBackBandB0_31_111 : Window 31 31 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_31_111
private theorem winBackBandB0_32_101 : Window 32 32 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_32_101
private theorem winBackBandB0_32_106 : Window 32 32 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_32_106
private theorem winBackBandB0_32_111 : Window 32 32 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_32_111
private theorem winBackBandB0_33_101 : Window 33 33 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_33_101
private theorem winBackBandB0_33_106 : Window 33 33 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_33_106
private theorem winBackBandB0_33_111 : Window 33 33 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_33_111
private theorem winBackBandB0_34_101 : Window 34 34 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_34_101
private theorem winBackBandB0_34_106 : Window 34 34 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_34_106
private theorem winBackBandB0_34_111 : Window 34 34 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_34_111
private theorem winBackBandB0_35_101 : Window 35 35 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_35_101
private theorem winBackBandB0_35_106 : Window 35 35 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_35_106
private theorem winBackBandB0_35_111 : Window 35 35 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_35_111
private theorem winBackBandB0_36_101 : Window 36 36 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_36_101
private theorem winBackBandB0_36_106 : Window 36 36 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_36_106
private theorem winBackBandB0_36_111 : Window 36 36 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_36_111
private theorem winBackBandB0_37_101 : Window 37 37 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_37_101
private theorem winBackBandB0_37_106 : Window 37 37 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_37_106
private theorem winBackBandB0_37_111 : Window 37 37 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_37_111
private theorem winBackBandB0_38_101 : Window 38 38 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_38_101
private theorem winBackBandB0_38_106 : Window 38 38 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_38_106
private theorem winBackBandB0_38_111 : Window 38 38 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_38_111
private theorem winBackBandB0_39_101 : Window 39 39 5 101 105 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_39_101
private theorem winBackBandB0_39_106 : Window 39 39 5 106 110 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_39_106
private theorem winBackBandB0_39_111 : Window 39 39 5 111 115 5025 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB0_39_111
private theorem wBackBandB0 : Window 16 39 5 101 115 5025 :=
  (windowS (windowS (windowS (windowS (windowJ winBackBandB0_16_101 (windowJ winBackBandB0_16_106 winBackBandB0_16_111)) (windowS (windowJ winBackBandB0_17_101 (windowJ winBackBandB0_17_106 winBackBandB0_17_111)) (windowJ winBackBandB0_18_101 (windowJ winBackBandB0_18_106 winBackBandB0_18_111)))) (windowS (windowJ winBackBandB0_19_101 (windowJ winBackBandB0_19_106 winBackBandB0_19_111)) (windowS (windowJ winBackBandB0_20_101 (windowJ winBackBandB0_20_106 winBackBandB0_20_111)) (windowJ winBackBandB0_21_101 (windowJ winBackBandB0_21_106 winBackBandB0_21_111))))) (windowS (windowS (windowJ winBackBandB0_22_101 (windowJ winBackBandB0_22_106 winBackBandB0_22_111)) (windowS (windowJ winBackBandB0_23_101 (windowJ winBackBandB0_23_106 winBackBandB0_23_111)) (windowJ winBackBandB0_24_101 (windowJ winBackBandB0_24_106 winBackBandB0_24_111)))) (windowS (windowJ winBackBandB0_25_101 (windowJ winBackBandB0_25_106 winBackBandB0_25_111)) (windowS (windowJ winBackBandB0_26_101 (windowJ winBackBandB0_26_106 winBackBandB0_26_111)) (windowJ winBackBandB0_27_101 (windowJ winBackBandB0_27_106 winBackBandB0_27_111)))))) (windowS (windowS (windowS (windowJ winBackBandB0_28_101 (windowJ winBackBandB0_28_106 winBackBandB0_28_111)) (windowS (windowJ winBackBandB0_29_101 (windowJ winBackBandB0_29_106 winBackBandB0_29_111)) (windowJ winBackBandB0_30_101 (windowJ winBackBandB0_30_106 winBackBandB0_30_111)))) (windowS (windowJ winBackBandB0_31_101 (windowJ winBackBandB0_31_106 winBackBandB0_31_111)) (windowS (windowJ winBackBandB0_32_101 (windowJ winBackBandB0_32_106 winBackBandB0_32_111)) (windowJ winBackBandB0_33_101 (windowJ winBackBandB0_33_106 winBackBandB0_33_111))))) (windowS (windowS (windowJ winBackBandB0_34_101 (windowJ winBackBandB0_34_106 winBackBandB0_34_111)) (windowS (windowJ winBackBandB0_35_101 (windowJ winBackBandB0_35_106 winBackBandB0_35_111)) (windowJ winBackBandB0_36_101 (windowJ winBackBandB0_36_106 winBackBandB0_36_111)))) (windowS (windowJ winBackBandB0_37_101 (windowJ winBackBandB0_37_106 winBackBandB0_37_111)) (windowS (windowJ winBackBandB0_38_101 (windowJ winBackBandB0_38_106 winBackBandB0_38_111)) (windowJ winBackBandB0_39_101 (windowJ winBackBandB0_39_106 winBackBandB0_39_111)))))))
private theorem leafBackBandB0_101 : Branch 16 101 5 5025 115 101 101 :=
  leaf (z:=15341) (d:=130) (g:=3992) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB0_102 : Branch 16 101 5 5025 115 102 104 :=
  leaf (z:=15341) (d:=120) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB0_105 : Branch 16 101 5 5025 115 105 109 :=
  leaf (z:=15341) (d:=90) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB0_110 : Branch 16 101 5 5025 115 110 115 :=
  leaf (z:=15341) (d:=40) (g:=4442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandB0 : Cover 16 39 5 101 115 0 := cover wBackBandB0 (join (join leafBackBandB0_101 leafBackBandB0_102) (join leafBackBandB0_105 leafBackBandB0_110))
private theorem winBackBandB1_16_116 : Window 16 16 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_16_116
private theorem winBackBandB1_16_121 : Window 16 16 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_16_121
private theorem winBackBandB1_16_126 : Window 16 16 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_16_126
private theorem winBackBandB1_16_131 : Window 16 16 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_16_131
private theorem winBackBandB1_16_136 : Window 16 16 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_16_136
private theorem winBackBandB1_17_116 : Window 17 17 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_17_116
private theorem winBackBandB1_17_121 : Window 17 17 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_17_121
private theorem winBackBandB1_17_126 : Window 17 17 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_17_126
private theorem winBackBandB1_17_131 : Window 17 17 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_17_131
private theorem winBackBandB1_17_136 : Window 17 17 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_17_136
private theorem winBackBandB1_18_116 : Window 18 18 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_18_116
private theorem winBackBandB1_18_121 : Window 18 18 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_18_121
private theorem winBackBandB1_18_126 : Window 18 18 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_18_126
private theorem winBackBandB1_18_131 : Window 18 18 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_18_131
private theorem winBackBandB1_18_136 : Window 18 18 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_18_136
private theorem winBackBandB1_19_116 : Window 19 19 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_19_116
private theorem winBackBandB1_19_121 : Window 19 19 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_19_121
private theorem winBackBandB1_19_126 : Window 19 19 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_19_126
private theorem winBackBandB1_19_131 : Window 19 19 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_19_131
private theorem winBackBandB1_19_136 : Window 19 19 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_19_136
private theorem winBackBandB1_20_116 : Window 20 20 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_20_116
private theorem winBackBandB1_20_121 : Window 20 20 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_20_121
private theorem winBackBandB1_20_126 : Window 20 20 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_20_126
private theorem winBackBandB1_20_131 : Window 20 20 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_20_131
private theorem winBackBandB1_20_136 : Window 20 20 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_20_136
private theorem winBackBandB1_21_116 : Window 21 21 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_21_116
private theorem winBackBandB1_21_121 : Window 21 21 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_21_121
private theorem winBackBandB1_21_126 : Window 21 21 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_21_126
private theorem winBackBandB1_21_131 : Window 21 21 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_21_131
private theorem winBackBandB1_21_136 : Window 21 21 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_21_136
private theorem winBackBandB1_22_116 : Window 22 22 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_22_116
private theorem winBackBandB1_22_121 : Window 22 22 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_22_121
private theorem winBackBandB1_22_126 : Window 22 22 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_22_126
private theorem winBackBandB1_22_131 : Window 22 22 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_22_131
private theorem winBackBandB1_22_136 : Window 22 22 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_22_136
private theorem winBackBandB1_23_116 : Window 23 23 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_23_116
private theorem winBackBandB1_23_121 : Window 23 23 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_23_121
private theorem winBackBandB1_23_126 : Window 23 23 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_23_126
private theorem winBackBandB1_23_131 : Window 23 23 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_23_131
private theorem winBackBandB1_23_136 : Window 23 23 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_23_136
private theorem winBackBandB1_24_116 : Window 24 24 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_24_116
private theorem winBackBandB1_24_121 : Window 24 24 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_24_121
private theorem winBackBandB1_24_126 : Window 24 24 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_24_126
private theorem winBackBandB1_24_131 : Window 24 24 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_24_131
private theorem winBackBandB1_24_136 : Window 24 24 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_24_136
private theorem winBackBandB1_25_116 : Window 25 25 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_25_116
private theorem winBackBandB1_25_121 : Window 25 25 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_25_121
private theorem winBackBandB1_25_126 : Window 25 25 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_25_126
private theorem winBackBandB1_25_131 : Window 25 25 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_25_131
private theorem winBackBandB1_25_136 : Window 25 25 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_25_136
private theorem winBackBandB1_26_116 : Window 26 26 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_26_116
private theorem winBackBandB1_26_121 : Window 26 26 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_26_121
private theorem winBackBandB1_26_126 : Window 26 26 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_26_126
private theorem winBackBandB1_26_131 : Window 26 26 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_26_131
private theorem winBackBandB1_26_136 : Window 26 26 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_26_136
private theorem winBackBandB1_27_116 : Window 27 27 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_27_116
private theorem winBackBandB1_27_121 : Window 27 27 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_27_121
private theorem winBackBandB1_27_126 : Window 27 27 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_27_126
private theorem winBackBandB1_27_131 : Window 27 27 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_27_131
private theorem winBackBandB1_27_136 : Window 27 27 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_27_136
private theorem winBackBandB1_28_116 : Window 28 28 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_28_116
private theorem winBackBandB1_28_121 : Window 28 28 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_28_121
private theorem winBackBandB1_28_126 : Window 28 28 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_28_126
private theorem winBackBandB1_28_131 : Window 28 28 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_28_131
private theorem winBackBandB1_28_136 : Window 28 28 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_28_136
private theorem winBackBandB1_29_116 : Window 29 29 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_29_116
private theorem winBackBandB1_29_121 : Window 29 29 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_29_121
private theorem winBackBandB1_29_126 : Window 29 29 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_29_126
private theorem winBackBandB1_29_131 : Window 29 29 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_29_131
private theorem winBackBandB1_29_136 : Window 29 29 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_29_136
private theorem winBackBandB1_30_116 : Window 30 30 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_30_116
private theorem winBackBandB1_30_121 : Window 30 30 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_30_121
private theorem winBackBandB1_30_126 : Window 30 30 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_30_126
private theorem winBackBandB1_30_131 : Window 30 30 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_30_131
private theorem winBackBandB1_30_136 : Window 30 30 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_30_136
private theorem winBackBandB1_31_116 : Window 31 31 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_31_116
private theorem winBackBandB1_31_121 : Window 31 31 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_31_121
private theorem winBackBandB1_31_126 : Window 31 31 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_31_126
private theorem winBackBandB1_31_131 : Window 31 31 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_31_131
private theorem winBackBandB1_31_136 : Window 31 31 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_31_136
private theorem winBackBandB1_32_116 : Window 32 32 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_32_116
private theorem winBackBandB1_32_121 : Window 32 32 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_32_121
private theorem winBackBandB1_32_126 : Window 32 32 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_32_126
private theorem winBackBandB1_32_131 : Window 32 32 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_32_131
private theorem winBackBandB1_32_136 : Window 32 32 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_32_136
private theorem winBackBandB1_33_116 : Window 33 33 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_33_116
private theorem winBackBandB1_33_121 : Window 33 33 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_33_121
private theorem winBackBandB1_33_126 : Window 33 33 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_33_126
private theorem winBackBandB1_33_131 : Window 33 33 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_33_131
private theorem winBackBandB1_33_136 : Window 33 33 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_33_136
private theorem winBackBandB1_34_116 : Window 34 34 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_34_116
private theorem winBackBandB1_34_121 : Window 34 34 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_34_121
private theorem winBackBandB1_34_126 : Window 34 34 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_34_126
private theorem winBackBandB1_34_131 : Window 34 34 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_34_131
private theorem winBackBandB1_34_136 : Window 34 34 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_34_136
private theorem winBackBandB1_35_116 : Window 35 35 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_35_116
private theorem winBackBandB1_35_121 : Window 35 35 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_35_121
private theorem winBackBandB1_35_126 : Window 35 35 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_35_126
private theorem winBackBandB1_35_131 : Window 35 35 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_35_131
private theorem winBackBandB1_35_136 : Window 35 35 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_35_136
private theorem winBackBandB1_36_116 : Window 36 36 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_36_116
private theorem winBackBandB1_36_121 : Window 36 36 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_36_121
private theorem winBackBandB1_36_126 : Window 36 36 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_36_126
private theorem winBackBandB1_36_131 : Window 36 36 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_36_131
private theorem winBackBandB1_36_136 : Window 36 36 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_36_136
private theorem winBackBandB1_37_116 : Window 37 37 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_37_116
private theorem winBackBandB1_37_121 : Window 37 37 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_37_121
private theorem winBackBandB1_37_126 : Window 37 37 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_37_126
private theorem winBackBandB1_37_131 : Window 37 37 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_37_131
private theorem winBackBandB1_37_136 : Window 37 37 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_37_136
private theorem winBackBandB1_38_116 : Window 38 38 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_38_116
private theorem winBackBandB1_38_121 : Window 38 38 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_38_121
private theorem winBackBandB1_38_126 : Window 38 38 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_38_126
private theorem winBackBandB1_38_131 : Window 38 38 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_38_131
private theorem winBackBandB1_38_136 : Window 38 38 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_38_136
private theorem winBackBandB1_39_116 : Window 39 39 5 116 120 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_39_116
private theorem winBackBandB1_39_121 : Window 39 39 5 121 125 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_39_121
private theorem winBackBandB1_39_126 : Window 39 39 5 126 130 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_39_126
private theorem winBackBandB1_39_131 : Window 39 39 5 131 135 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_39_131
private theorem winBackBandB1_39_136 : Window 39 39 5 136 140 4883 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB1_39_136
private theorem wBackBandB1 : Window 16 39 5 116 140 4883 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ winBackBandB1_16_116 winBackBandB1_16_121) (windowJ winBackBandB1_16_126 (windowJ winBackBandB1_16_131 winBackBandB1_16_136))) (windowS (windowJ (windowJ winBackBandB1_17_116 winBackBandB1_17_121) (windowJ winBackBandB1_17_126 (windowJ winBackBandB1_17_131 winBackBandB1_17_136))) (windowJ (windowJ winBackBandB1_18_116 winBackBandB1_18_121) (windowJ winBackBandB1_18_126 (windowJ winBackBandB1_18_131 winBackBandB1_18_136))))) (windowS (windowJ (windowJ winBackBandB1_19_116 winBackBandB1_19_121) (windowJ winBackBandB1_19_126 (windowJ winBackBandB1_19_131 winBackBandB1_19_136))) (windowS (windowJ (windowJ winBackBandB1_20_116 winBackBandB1_20_121) (windowJ winBackBandB1_20_126 (windowJ winBackBandB1_20_131 winBackBandB1_20_136))) (windowJ (windowJ winBackBandB1_21_116 winBackBandB1_21_121) (windowJ winBackBandB1_21_126 (windowJ winBackBandB1_21_131 winBackBandB1_21_136)))))) (windowS (windowS (windowJ (windowJ winBackBandB1_22_116 winBackBandB1_22_121) (windowJ winBackBandB1_22_126 (windowJ winBackBandB1_22_131 winBackBandB1_22_136))) (windowS (windowJ (windowJ winBackBandB1_23_116 winBackBandB1_23_121) (windowJ winBackBandB1_23_126 (windowJ winBackBandB1_23_131 winBackBandB1_23_136))) (windowJ (windowJ winBackBandB1_24_116 winBackBandB1_24_121) (windowJ winBackBandB1_24_126 (windowJ winBackBandB1_24_131 winBackBandB1_24_136))))) (windowS (windowJ (windowJ winBackBandB1_25_116 winBackBandB1_25_121) (windowJ winBackBandB1_25_126 (windowJ winBackBandB1_25_131 winBackBandB1_25_136))) (windowS (windowJ (windowJ winBackBandB1_26_116 winBackBandB1_26_121) (windowJ winBackBandB1_26_126 (windowJ winBackBandB1_26_131 winBackBandB1_26_136))) (windowJ (windowJ winBackBandB1_27_116 winBackBandB1_27_121) (windowJ winBackBandB1_27_126 (windowJ winBackBandB1_27_131 winBackBandB1_27_136))))))) (windowS (windowS (windowS (windowJ (windowJ winBackBandB1_28_116 winBackBandB1_28_121) (windowJ winBackBandB1_28_126 (windowJ winBackBandB1_28_131 winBackBandB1_28_136))) (windowS (windowJ (windowJ winBackBandB1_29_116 winBackBandB1_29_121) (windowJ winBackBandB1_29_126 (windowJ winBackBandB1_29_131 winBackBandB1_29_136))) (windowJ (windowJ winBackBandB1_30_116 winBackBandB1_30_121) (windowJ winBackBandB1_30_126 (windowJ winBackBandB1_30_131 winBackBandB1_30_136))))) (windowS (windowJ (windowJ winBackBandB1_31_116 winBackBandB1_31_121) (windowJ winBackBandB1_31_126 (windowJ winBackBandB1_31_131 winBackBandB1_31_136))) (windowS (windowJ (windowJ winBackBandB1_32_116 winBackBandB1_32_121) (windowJ winBackBandB1_32_126 (windowJ winBackBandB1_32_131 winBackBandB1_32_136))) (windowJ (windowJ winBackBandB1_33_116 winBackBandB1_33_121) (windowJ winBackBandB1_33_126 (windowJ winBackBandB1_33_131 winBackBandB1_33_136)))))) (windowS (windowS (windowJ (windowJ winBackBandB1_34_116 winBackBandB1_34_121) (windowJ winBackBandB1_34_126 (windowJ winBackBandB1_34_131 winBackBandB1_34_136))) (windowS (windowJ (windowJ winBackBandB1_35_116 winBackBandB1_35_121) (windowJ winBackBandB1_35_126 (windowJ winBackBandB1_35_131 winBackBandB1_35_136))) (windowJ (windowJ winBackBandB1_36_116 winBackBandB1_36_121) (windowJ winBackBandB1_36_126 (windowJ winBackBandB1_36_131 winBackBandB1_36_136))))) (windowS (windowJ (windowJ winBackBandB1_37_116 winBackBandB1_37_121) (windowJ winBackBandB1_37_126 (windowJ winBackBandB1_37_131 winBackBandB1_37_136))) (windowS (windowJ (windowJ winBackBandB1_38_116 winBackBandB1_38_121) (windowJ winBackBandB1_38_126 (windowJ winBackBandB1_38_131 winBackBandB1_38_136))) (windowJ (windowJ winBackBandB1_39_116 winBackBandB1_39_121) (windowJ winBackBandB1_39_126 (windowJ winBackBandB1_39_131 winBackBandB1_39_136))))))))
private theorem leafBackBandB1_101 : Branch 16 116 5 4883 140 101 101 :=
  leaf (z:=20411) (d:=380) (g:=3640) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB1_102 : Branch 16 116 5 4883 140 102 103 :=
  leaf (z:=20411) (d:=370) (g:=3690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB1_104 : Branch 16 116 5 4883 140 104 108 :=
  leaf (z:=20411) (d:=350) (g:=3790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB1_109 : Branch 16 116 5 4883 140 109 116 :=
  leaf (z:=20411) (d:=300) (g:=4040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB1_117 : Branch 16 116 5 4883 140 117 128 :=
  leaf (z:=20411) (d:=220) (g:=4440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB1_129 : Branch 16 116 5 4883 140 129 140 :=
  leaf (z:=20411) (d:=100) (g:=5040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandB1 : Cover 16 39 5 116 140 0 := cover wBackBandB1 (join (join leafBackBandB1_101 (join leafBackBandB1_102 leafBackBandB1_104)) (join leafBackBandB1_109 (join leafBackBandB1_117 leafBackBandB1_129)))
private theorem winBackBandB2_16_141 : Window 16 16 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_141
private theorem winBackBandB2_16_146 : Window 16 16 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_146
private theorem winBackBandB2_16_151 : Window 16 16 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_151
private theorem winBackBandB2_16_156 : Window 16 16 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_156
private theorem winBackBandB2_16_161 : Window 16 16 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_161
private theorem winBackBandB2_16_166 : Window 16 16 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_16_166
private theorem winBackBandB2_17_141 : Window 17 17 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_141
private theorem winBackBandB2_17_146 : Window 17 17 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_146
private theorem winBackBandB2_17_151 : Window 17 17 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_151
private theorem winBackBandB2_17_156 : Window 17 17 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_156
private theorem winBackBandB2_17_161 : Window 17 17 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_161
private theorem winBackBandB2_17_166 : Window 17 17 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_17_166
private theorem winBackBandB2_18_141 : Window 18 18 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_141
private theorem winBackBandB2_18_146 : Window 18 18 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_146
private theorem winBackBandB2_18_151 : Window 18 18 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_151
private theorem winBackBandB2_18_156 : Window 18 18 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_156
private theorem winBackBandB2_18_161 : Window 18 18 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_161
private theorem winBackBandB2_18_166 : Window 18 18 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_18_166
private theorem winBackBandB2_19_141 : Window 19 19 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_141
private theorem winBackBandB2_19_146 : Window 19 19 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_146
private theorem winBackBandB2_19_151 : Window 19 19 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_151
private theorem winBackBandB2_19_156 : Window 19 19 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_156
private theorem winBackBandB2_19_161 : Window 19 19 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_161
private theorem winBackBandB2_19_166 : Window 19 19 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_19_166
private theorem winBackBandB2_20_141 : Window 20 20 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_141
private theorem winBackBandB2_20_146 : Window 20 20 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_146
private theorem winBackBandB2_20_151 : Window 20 20 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_151
private theorem winBackBandB2_20_156 : Window 20 20 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_156
private theorem winBackBandB2_20_161 : Window 20 20 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_161
private theorem winBackBandB2_20_166 : Window 20 20 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_20_166
private theorem winBackBandB2_21_141 : Window 21 21 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_141
private theorem winBackBandB2_21_146 : Window 21 21 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_146
private theorem winBackBandB2_21_151 : Window 21 21 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_151
private theorem winBackBandB2_21_156 : Window 21 21 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_156
private theorem winBackBandB2_21_161 : Window 21 21 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_161
private theorem winBackBandB2_21_166 : Window 21 21 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_21_166
private theorem winBackBandB2_22_141 : Window 22 22 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_141
private theorem winBackBandB2_22_146 : Window 22 22 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_146
private theorem winBackBandB2_22_151 : Window 22 22 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_151
private theorem winBackBandB2_22_156 : Window 22 22 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_156
private theorem winBackBandB2_22_161 : Window 22 22 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_161
private theorem winBackBandB2_22_166 : Window 22 22 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_22_166
private theorem winBackBandB2_23_141 : Window 23 23 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_141
private theorem winBackBandB2_23_146 : Window 23 23 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_146
private theorem winBackBandB2_23_151 : Window 23 23 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_151
private theorem winBackBandB2_23_156 : Window 23 23 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_156
private theorem winBackBandB2_23_161 : Window 23 23 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_161
private theorem winBackBandB2_23_166 : Window 23 23 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_23_166
private theorem winBackBandB2_24_141 : Window 24 24 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_141
private theorem winBackBandB2_24_146 : Window 24 24 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_146
private theorem winBackBandB2_24_151 : Window 24 24 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_151
private theorem winBackBandB2_24_156 : Window 24 24 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_156
private theorem winBackBandB2_24_161 : Window 24 24 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_161
private theorem winBackBandB2_24_166 : Window 24 24 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_24_166
private theorem winBackBandB2_25_141 : Window 25 25 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_141
private theorem winBackBandB2_25_146 : Window 25 25 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_146
private theorem winBackBandB2_25_151 : Window 25 25 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_151
private theorem winBackBandB2_25_156 : Window 25 25 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_156
private theorem winBackBandB2_25_161 : Window 25 25 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_161
private theorem winBackBandB2_25_166 : Window 25 25 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_25_166
private theorem winBackBandB2_26_141 : Window 26 26 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_141
private theorem winBackBandB2_26_146 : Window 26 26 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_146
private theorem winBackBandB2_26_151 : Window 26 26 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_151
private theorem winBackBandB2_26_156 : Window 26 26 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_156
private theorem winBackBandB2_26_161 : Window 26 26 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_161
private theorem winBackBandB2_26_166 : Window 26 26 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_26_166
private theorem winBackBandB2_27_141 : Window 27 27 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_141
private theorem winBackBandB2_27_146 : Window 27 27 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_146
private theorem winBackBandB2_27_151 : Window 27 27 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_151
private theorem winBackBandB2_27_156 : Window 27 27 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_156
private theorem winBackBandB2_27_161 : Window 27 27 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_161
private theorem winBackBandB2_27_166 : Window 27 27 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_27_166
private theorem winBackBandB2_28_141 : Window 28 28 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_141
private theorem winBackBandB2_28_146 : Window 28 28 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_146
private theorem winBackBandB2_28_151 : Window 28 28 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_151
private theorem winBackBandB2_28_156 : Window 28 28 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_156
private theorem winBackBandB2_28_161 : Window 28 28 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_161
private theorem winBackBandB2_28_166 : Window 28 28 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_28_166
private theorem winBackBandB2_29_141 : Window 29 29 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_141
private theorem winBackBandB2_29_146 : Window 29 29 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_146
private theorem winBackBandB2_29_151 : Window 29 29 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_151
private theorem winBackBandB2_29_156 : Window 29 29 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_156
private theorem winBackBandB2_29_161 : Window 29 29 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_161
private theorem winBackBandB2_29_166 : Window 29 29 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_29_166
private theorem winBackBandB2_30_141 : Window 30 30 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_141
private theorem winBackBandB2_30_146 : Window 30 30 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_146
private theorem winBackBandB2_30_151 : Window 30 30 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_151
private theorem winBackBandB2_30_156 : Window 30 30 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_156
private theorem winBackBandB2_30_161 : Window 30 30 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_161
private theorem winBackBandB2_30_166 : Window 30 30 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_30_166
private theorem winBackBandB2_31_141 : Window 31 31 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_141
private theorem winBackBandB2_31_146 : Window 31 31 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_146
private theorem winBackBandB2_31_151 : Window 31 31 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_151
private theorem winBackBandB2_31_156 : Window 31 31 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_156
private theorem winBackBandB2_31_161 : Window 31 31 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_161
private theorem winBackBandB2_31_166 : Window 31 31 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_31_166
private theorem winBackBandB2_32_141 : Window 32 32 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_141
private theorem winBackBandB2_32_146 : Window 32 32 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_146
private theorem winBackBandB2_32_151 : Window 32 32 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_151
private theorem winBackBandB2_32_156 : Window 32 32 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_156
private theorem winBackBandB2_32_161 : Window 32 32 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_161
private theorem winBackBandB2_32_166 : Window 32 32 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_32_166
private theorem winBackBandB2_33_141 : Window 33 33 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_141
private theorem winBackBandB2_33_146 : Window 33 33 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_146
private theorem winBackBandB2_33_151 : Window 33 33 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_151
private theorem winBackBandB2_33_156 : Window 33 33 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_156
private theorem winBackBandB2_33_161 : Window 33 33 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_161
private theorem winBackBandB2_33_166 : Window 33 33 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_33_166
private theorem winBackBandB2_34_141 : Window 34 34 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_141
private theorem winBackBandB2_34_146 : Window 34 34 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_146
private theorem winBackBandB2_34_151 : Window 34 34 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_151
private theorem winBackBandB2_34_156 : Window 34 34 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_156
private theorem winBackBandB2_34_161 : Window 34 34 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_161
private theorem winBackBandB2_34_166 : Window 34 34 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_34_166
private theorem winBackBandB2_35_141 : Window 35 35 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_141
private theorem winBackBandB2_35_146 : Window 35 35 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_146
private theorem winBackBandB2_35_151 : Window 35 35 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_151
private theorem winBackBandB2_35_156 : Window 35 35 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_156
private theorem winBackBandB2_35_161 : Window 35 35 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_161
private theorem winBackBandB2_35_166 : Window 35 35 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_35_166
private theorem winBackBandB2_36_141 : Window 36 36 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_141
private theorem winBackBandB2_36_146 : Window 36 36 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_146
private theorem winBackBandB2_36_151 : Window 36 36 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_151
private theorem winBackBandB2_36_156 : Window 36 36 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_156
private theorem winBackBandB2_36_161 : Window 36 36 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_161
private theorem winBackBandB2_36_166 : Window 36 36 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_36_166
private theorem winBackBandB2_37_141 : Window 37 37 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_141
private theorem winBackBandB2_37_146 : Window 37 37 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_146
private theorem winBackBandB2_37_151 : Window 37 37 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_151
private theorem winBackBandB2_37_156 : Window 37 37 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_156
private theorem winBackBandB2_37_161 : Window 37 37 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_161
private theorem winBackBandB2_37_166 : Window 37 37 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_37_166
private theorem winBackBandB2_38_141 : Window 38 38 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_141
private theorem winBackBandB2_38_146 : Window 38 38 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_146
private theorem winBackBandB2_38_151 : Window 38 38 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_151
private theorem winBackBandB2_38_156 : Window 38 38 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_156
private theorem winBackBandB2_38_161 : Window 38 38 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_161
private theorem winBackBandB2_38_166 : Window 38 38 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_38_166
private theorem winBackBandB2_39_141 : Window 39 39 5 141 145 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_141
private theorem winBackBandB2_39_146 : Window 39 39 5 146 150 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_146
private theorem winBackBandB2_39_151 : Window 39 39 5 151 155 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_151
private theorem winBackBandB2_39_156 : Window 39 39 5 156 160 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_156
private theorem winBackBandB2_39_161 : Window 39 39 5 161 165 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_161
private theorem winBackBandB2_39_166 : Window 39 39 5 166 170 4683 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB2_39_166
private theorem wBackBandB2 : Window 16 39 5 141 170 4683 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ winBackBandB2_16_141 (windowJ winBackBandB2_16_146 winBackBandB2_16_151)) (windowJ winBackBandB2_16_156 (windowJ winBackBandB2_16_161 winBackBandB2_16_166))) (windowS (windowJ (windowJ winBackBandB2_17_141 (windowJ winBackBandB2_17_146 winBackBandB2_17_151)) (windowJ winBackBandB2_17_156 (windowJ winBackBandB2_17_161 winBackBandB2_17_166))) (windowJ (windowJ winBackBandB2_18_141 (windowJ winBackBandB2_18_146 winBackBandB2_18_151)) (windowJ winBackBandB2_18_156 (windowJ winBackBandB2_18_161 winBackBandB2_18_166))))) (windowS (windowJ (windowJ winBackBandB2_19_141 (windowJ winBackBandB2_19_146 winBackBandB2_19_151)) (windowJ winBackBandB2_19_156 (windowJ winBackBandB2_19_161 winBackBandB2_19_166))) (windowS (windowJ (windowJ winBackBandB2_20_141 (windowJ winBackBandB2_20_146 winBackBandB2_20_151)) (windowJ winBackBandB2_20_156 (windowJ winBackBandB2_20_161 winBackBandB2_20_166))) (windowJ (windowJ winBackBandB2_21_141 (windowJ winBackBandB2_21_146 winBackBandB2_21_151)) (windowJ winBackBandB2_21_156 (windowJ winBackBandB2_21_161 winBackBandB2_21_166)))))) (windowS (windowS (windowJ (windowJ winBackBandB2_22_141 (windowJ winBackBandB2_22_146 winBackBandB2_22_151)) (windowJ winBackBandB2_22_156 (windowJ winBackBandB2_22_161 winBackBandB2_22_166))) (windowS (windowJ (windowJ winBackBandB2_23_141 (windowJ winBackBandB2_23_146 winBackBandB2_23_151)) (windowJ winBackBandB2_23_156 (windowJ winBackBandB2_23_161 winBackBandB2_23_166))) (windowJ (windowJ winBackBandB2_24_141 (windowJ winBackBandB2_24_146 winBackBandB2_24_151)) (windowJ winBackBandB2_24_156 (windowJ winBackBandB2_24_161 winBackBandB2_24_166))))) (windowS (windowJ (windowJ winBackBandB2_25_141 (windowJ winBackBandB2_25_146 winBackBandB2_25_151)) (windowJ winBackBandB2_25_156 (windowJ winBackBandB2_25_161 winBackBandB2_25_166))) (windowS (windowJ (windowJ winBackBandB2_26_141 (windowJ winBackBandB2_26_146 winBackBandB2_26_151)) (windowJ winBackBandB2_26_156 (windowJ winBackBandB2_26_161 winBackBandB2_26_166))) (windowJ (windowJ winBackBandB2_27_141 (windowJ winBackBandB2_27_146 winBackBandB2_27_151)) (windowJ winBackBandB2_27_156 (windowJ winBackBandB2_27_161 winBackBandB2_27_166))))))) (windowS (windowS (windowS (windowJ (windowJ winBackBandB2_28_141 (windowJ winBackBandB2_28_146 winBackBandB2_28_151)) (windowJ winBackBandB2_28_156 (windowJ winBackBandB2_28_161 winBackBandB2_28_166))) (windowS (windowJ (windowJ winBackBandB2_29_141 (windowJ winBackBandB2_29_146 winBackBandB2_29_151)) (windowJ winBackBandB2_29_156 (windowJ winBackBandB2_29_161 winBackBandB2_29_166))) (windowJ (windowJ winBackBandB2_30_141 (windowJ winBackBandB2_30_146 winBackBandB2_30_151)) (windowJ winBackBandB2_30_156 (windowJ winBackBandB2_30_161 winBackBandB2_30_166))))) (windowS (windowJ (windowJ winBackBandB2_31_141 (windowJ winBackBandB2_31_146 winBackBandB2_31_151)) (windowJ winBackBandB2_31_156 (windowJ winBackBandB2_31_161 winBackBandB2_31_166))) (windowS (windowJ (windowJ winBackBandB2_32_141 (windowJ winBackBandB2_32_146 winBackBandB2_32_151)) (windowJ winBackBandB2_32_156 (windowJ winBackBandB2_32_161 winBackBandB2_32_166))) (windowJ (windowJ winBackBandB2_33_141 (windowJ winBackBandB2_33_146 winBackBandB2_33_151)) (windowJ winBackBandB2_33_156 (windowJ winBackBandB2_33_161 winBackBandB2_33_166)))))) (windowS (windowS (windowJ (windowJ winBackBandB2_34_141 (windowJ winBackBandB2_34_146 winBackBandB2_34_151)) (windowJ winBackBandB2_34_156 (windowJ winBackBandB2_34_161 winBackBandB2_34_166))) (windowS (windowJ (windowJ winBackBandB2_35_141 (windowJ winBackBandB2_35_146 winBackBandB2_35_151)) (windowJ winBackBandB2_35_156 (windowJ winBackBandB2_35_161 winBackBandB2_35_166))) (windowJ (windowJ winBackBandB2_36_141 (windowJ winBackBandB2_36_146 winBackBandB2_36_151)) (windowJ winBackBandB2_36_156 (windowJ winBackBandB2_36_161 winBackBandB2_36_166))))) (windowS (windowJ (windowJ winBackBandB2_37_141 (windowJ winBackBandB2_37_146 winBackBandB2_37_151)) (windowJ winBackBandB2_37_156 (windowJ winBackBandB2_37_161 winBackBandB2_37_166))) (windowS (windowJ (windowJ winBackBandB2_38_141 (windowJ winBackBandB2_38_146 winBackBandB2_38_151)) (windowJ winBackBandB2_38_156 (windowJ winBackBandB2_38_161 winBackBandB2_38_166))) (windowJ (windowJ winBackBandB2_39_141 (windowJ winBackBandB2_39_146 winBackBandB2_39_151)) (windowJ winBackBandB2_39_156 (windowJ winBackBandB2_39_161 winBackBandB2_39_166))))))))
private theorem leafBackBandB2_101 : Branch 16 141 5 4683 170 101 110 :=
  leaf (z:=32990) (d:=680) (g:=3340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB2_111 : Branch 16 141 5 4683 170 111 127 :=
  leaf (z:=32990) (d:=580) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB2_128 : Branch 16 141 5 4683 170 128 147 :=
  leaf (z:=32990) (d:=410) (g:=4690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB2_148 : Branch 16 141 5 4683 170 148 162 :=
  leaf (z:=32990) (d:=210) (g:=5690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB2_163 : Branch 16 141 5 4683 170 163 170 :=
  leaf (z:=32990) (d:=60) (g:=6440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandB2 : Cover 16 39 5 141 170 0 := cover wBackBandB2 (join (join leafBackBandB2_101 leafBackBandB2_111) (join leafBackBandB2_128 (join leafBackBandB2_148 leafBackBandB2_163)))
private theorem winBackBandB3_16_171 : Window 16 16 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_16_171
private theorem winBackBandB3_16_176 : Window 16 16 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_16_176
private theorem winBackBandB3_17_171 : Window 17 17 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_17_171
private theorem winBackBandB3_17_176 : Window 17 17 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_17_176
private theorem winBackBandB3_18_171 : Window 18 18 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_18_171
private theorem winBackBandB3_18_176 : Window 18 18 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_18_176
private theorem winBackBandB3_19_171 : Window 19 19 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_19_171
private theorem winBackBandB3_19_176 : Window 19 19 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_19_176
private theorem winBackBandB3_20_171 : Window 20 20 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_20_171
private theorem winBackBandB3_20_176 : Window 20 20 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_20_176
private theorem winBackBandB3_21_171 : Window 21 21 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_21_171
private theorem winBackBandB3_21_176 : Window 21 21 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_21_176
private theorem winBackBandB3_22_171 : Window 22 22 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_22_171
private theorem winBackBandB3_22_176 : Window 22 22 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_22_176
private theorem winBackBandB3_23_171 : Window 23 23 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_23_171
private theorem winBackBandB3_23_176 : Window 23 23 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_23_176
private theorem winBackBandB3_24_171 : Window 24 24 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_24_171
private theorem winBackBandB3_24_176 : Window 24 24 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_24_176
private theorem winBackBandB3_25_171 : Window 25 25 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_25_171
private theorem winBackBandB3_25_176 : Window 25 25 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_25_176
private theorem winBackBandB3_26_171 : Window 26 26 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_26_171
private theorem winBackBandB3_26_176 : Window 26 26 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_26_176
private theorem winBackBandB3_27_171 : Window 27 27 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_27_171
private theorem winBackBandB3_27_176 : Window 27 27 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_27_176
private theorem winBackBandB3_28_171 : Window 28 28 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_28_171
private theorem winBackBandB3_28_176 : Window 28 28 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_28_176
private theorem winBackBandB3_29_171 : Window 29 29 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_29_171
private theorem winBackBandB3_29_176 : Window 29 29 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_29_176
private theorem winBackBandB3_30_171 : Window 30 30 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_30_171
private theorem winBackBandB3_30_176 : Window 30 30 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_30_176
private theorem winBackBandB3_31_171 : Window 31 31 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_31_171
private theorem winBackBandB3_31_176 : Window 31 31 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_31_176
private theorem winBackBandB3_32_171 : Window 32 32 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_32_171
private theorem winBackBandB3_32_176 : Window 32 32 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_32_176
private theorem winBackBandB3_33_171 : Window 33 33 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_33_171
private theorem winBackBandB3_33_176 : Window 33 33 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_33_176
private theorem winBackBandB3_34_171 : Window 34 34 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_34_171
private theorem winBackBandB3_34_176 : Window 34 34 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_34_176
private theorem winBackBandB3_35_171 : Window 35 35 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_35_171
private theorem winBackBandB3_35_176 : Window 35 35 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_35_176
private theorem winBackBandB3_36_171 : Window 36 36 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_36_171
private theorem winBackBandB3_36_176 : Window 36 36 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_36_176
private theorem winBackBandB3_37_171 : Window 37 37 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_37_171
private theorem winBackBandB3_37_176 : Window 37 37 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_37_176
private theorem winBackBandB3_38_171 : Window 38 38 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_38_171
private theorem winBackBandB3_38_176 : Window 38 38 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_38_176
private theorem winBackBandB3_39_171 : Window 39 39 5 171 175 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_39_171
private theorem winBackBandB3_39_176 : Window 39 39 5 176 180 4368 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB3_39_176
private theorem wBackBandB3 : Window 16 39 5 171 180 4368 :=
  (windowS (windowS (windowS (windowS (windowJ winBackBandB3_16_171 winBackBandB3_16_176) (windowS (windowJ winBackBandB3_17_171 winBackBandB3_17_176) (windowJ winBackBandB3_18_171 winBackBandB3_18_176))) (windowS (windowJ winBackBandB3_19_171 winBackBandB3_19_176) (windowS (windowJ winBackBandB3_20_171 winBackBandB3_20_176) (windowJ winBackBandB3_21_171 winBackBandB3_21_176)))) (windowS (windowS (windowJ winBackBandB3_22_171 winBackBandB3_22_176) (windowS (windowJ winBackBandB3_23_171 winBackBandB3_23_176) (windowJ winBackBandB3_24_171 winBackBandB3_24_176))) (windowS (windowJ winBackBandB3_25_171 winBackBandB3_25_176) (windowS (windowJ winBackBandB3_26_171 winBackBandB3_26_176) (windowJ winBackBandB3_27_171 winBackBandB3_27_176))))) (windowS (windowS (windowS (windowJ winBackBandB3_28_171 winBackBandB3_28_176) (windowS (windowJ winBackBandB3_29_171 winBackBandB3_29_176) (windowJ winBackBandB3_30_171 winBackBandB3_30_176))) (windowS (windowJ winBackBandB3_31_171 winBackBandB3_31_176) (windowS (windowJ winBackBandB3_32_171 winBackBandB3_32_176) (windowJ winBackBandB3_33_171 winBackBandB3_33_176)))) (windowS (windowS (windowJ winBackBandB3_34_171 winBackBandB3_34_176) (windowS (windowJ winBackBandB3_35_171 winBackBandB3_35_176) (windowJ winBackBandB3_36_171 winBackBandB3_36_176))) (windowS (windowJ winBackBandB3_37_171 winBackBandB3_37_176) (windowS (windowJ winBackBandB3_38_171 winBackBandB3_38_176) (windowJ winBackBandB3_39_171 winBackBandB3_39_176))))))
private theorem leafBackBandB3_101 : Branch 16 171 5 4368 180 101 126 :=
  leaf (z:=59348) (d:=780) (g:=3240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB3_127 : Branch 16 171 5 4368 180 127 158 :=
  leaf (z:=59348) (d:=520) (g:=4540) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB3_159 : Branch 16 171 5 4368 180 159 180 :=
  leaf (z:=59348) (d:=200) (g:=6140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandB3 : Cover 16 39 5 171 180 0 := cover wBackBandB3 (join leafBackBandB3_101 (join leafBackBandB3_127 leafBackBandB3_159))
private theorem winBackBandB4_16_181 : Window 16 16 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_16_181
private theorem winBackBandB4_17_181 : Window 17 17 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_17_181
private theorem winBackBandB4_18_181 : Window 18 18 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_18_181
private theorem winBackBandB4_19_181 : Window 19 19 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_19_181
private theorem winBackBandB4_20_181 : Window 20 20 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_20_181
private theorem winBackBandB4_21_181 : Window 21 21 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_21_181
private theorem winBackBandB4_22_181 : Window 22 22 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_22_181
private theorem winBackBandB4_23_181 : Window 23 23 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_23_181
private theorem winBackBandB4_24_181 : Window 24 24 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_24_181
private theorem winBackBandB4_25_181 : Window 25 25 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_25_181
private theorem winBackBandB4_26_181 : Window 26 26 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_26_181
private theorem winBackBandB4_27_181 : Window 27 27 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_27_181
private theorem winBackBandB4_28_181 : Window 28 28 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_28_181
private theorem winBackBandB4_29_181 : Window 29 29 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_29_181
private theorem winBackBandB4_30_181 : Window 30 30 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_30_181
private theorem winBackBandB4_31_181 : Window 31 31 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_31_181
private theorem winBackBandB4_32_181 : Window 32 32 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_32_181
private theorem winBackBandB4_33_181 : Window 33 33 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_33_181
private theorem winBackBandB4_34_181 : Window 34 34 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_34_181
private theorem winBackBandB4_35_181 : Window 35 35 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_35_181
private theorem winBackBandB4_36_181 : Window 36 36 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_36_181
private theorem winBackBandB4_37_181 : Window 37 37 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_37_181
private theorem winBackBandB4_38_181 : Window 38 38 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_38_181
private theorem winBackBandB4_39_181 : Window 39 39 5 181 181 4233 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackBandB4_39_181
private theorem wBackBandB4 : Window 16 39 5 181 181 4233 :=
  (windowS (windowS (windowS (windowS winBackBandB4_16_181 (windowS winBackBandB4_17_181 winBackBandB4_18_181)) (windowS winBackBandB4_19_181 (windowS winBackBandB4_20_181 winBackBandB4_21_181))) (windowS (windowS winBackBandB4_22_181 (windowS winBackBandB4_23_181 winBackBandB4_24_181)) (windowS winBackBandB4_25_181 (windowS winBackBandB4_26_181 winBackBandB4_27_181)))) (windowS (windowS (windowS winBackBandB4_28_181 (windowS winBackBandB4_29_181 winBackBandB4_30_181)) (windowS winBackBandB4_31_181 (windowS winBackBandB4_32_181 winBackBandB4_33_181))) (windowS (windowS winBackBandB4_34_181 (windowS winBackBandB4_35_181 winBackBandB4_36_181)) (windowS winBackBandB4_37_181 (windowS winBackBandB4_38_181 winBackBandB4_39_181)))))
private theorem leafBackBandB4_101 : Branch 16 181 5 4233 181 101 132 :=
  leaf (z:=72420) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB4_133 : Branch 16 181 5 4233 181 133 167 :=
  leaf (z:=72420) (d:=470) (g:=4830) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBandB4_168 : Branch 16 181 5 4233 181 168 181 :=
  leaf (z:=72420) (d:=120) (g:=6580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBandB4 : Cover 16 39 5 181 181 0 := cover wBackBandB4 (join leafBackBandB4_101 (join leafBackBandB4_133 leafBackBandB4_168))
theorem certifiedBackBandB : Cover 16 39 5 101 181 0 := (merge (merge cBackBandB0 cBackBandB1) (merge cBackBandB2 (merge cBackBandB3 cBackBandB4)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

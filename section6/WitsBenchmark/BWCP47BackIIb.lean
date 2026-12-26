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
theorem checkBackIIb0_7_101 : ∀ u : Fin 5, Verify 7 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_7_106 : ∀ u : Fin 5, Verify 7 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_8_101 : ∀ u : Fin 5, Verify 8 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_8_106 : ∀ u : Fin 5, Verify 8 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_9_101 : ∀ u : Fin 5, Verify 9 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_9_106 : ∀ u : Fin 5, Verify 9 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_10_101 : ∀ u : Fin 5, Verify 10 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_10_106 : ∀ u : Fin 5, Verify 10 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_11_101 : ∀ u : Fin 5, Verify 11 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_11_106 : ∀ u : Fin 5, Verify 11 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_12_101 : ∀ u : Fin 5, Verify 12 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_12_106 : ∀ u : Fin 5, Verify 12 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_13_101 : ∀ u : Fin 5, Verify 13 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_13_106 : ∀ u : Fin 5, Verify 13 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 106 5 5088 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb0_14_101 : ∀ u : Fin 5, Verify 14 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_14_106 : ∀ u : Fin 5, Verify 14 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_15_101 : ∀ u : Fin 5, Verify 15 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_15_106 : ∀ u : Fin 5, Verify 15 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_16_101 : ∀ u : Fin 5, Verify 16 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_16_106 : ∀ u : Fin 5, Verify 16 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_17_101 : ∀ u : Fin 5, Verify 17 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_17_106 : ∀ u : Fin 5, Verify 17 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_18_101 : ∀ u : Fin 5, Verify 18 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_18_106 : ∀ u : Fin 5, Verify 18 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_19_101 : ∀ u : Fin 5, Verify 19 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_19_106 : ∀ u : Fin 5, Verify 19 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_20_101 : ∀ u : Fin 5, Verify 20 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_20_106 : ∀ u : Fin 5, Verify 20 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 106 5 5088 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb0_21_101 : ∀ u : Fin 5, Verify 21 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_21_106 : ∀ u : Fin 5, Verify 21 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_22_101 : ∀ u : Fin 5, Verify 22 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_22_106 : ∀ u : Fin 5, Verify 22 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_23_101 : ∀ u : Fin 5, Verify 23 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_23_106 : ∀ u : Fin 5, Verify 23 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_24_101 : ∀ u : Fin 5, Verify 24 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_24_106 : ∀ u : Fin 5, Verify 24 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_25_101 : ∀ u : Fin 5, Verify 25 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_25_106 : ∀ u : Fin 5, Verify 25 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_26_101 : ∀ u : Fin 5, Verify 26 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_26_106 : ∀ u : Fin 5, Verify 26 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_27_101 : ∀ u : Fin 5, Verify 27 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_27_106 : ∀ u : Fin 5, Verify 27 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 106 5 5088 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb0_28_101 : ∀ u : Fin 5, Verify 28 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_28_106 : ∀ u : Fin 5, Verify 28 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_29_101 : ∀ u : Fin 5, Verify 29 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_29_106 : ∀ u : Fin 5, Verify 29 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_30_101 : ∀ u : Fin 5, Verify 30 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_30_106 : ∀ u : Fin 5, Verify 30 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_31_101 : ∀ u : Fin 5, Verify 31 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_31_106 : ∀ u : Fin 5, Verify 31 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_32_101 : ∀ u : Fin 5, Verify 32 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_32_106 : ∀ u : Fin 5, Verify 32 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_33_101 : ∀ u : Fin 5, Verify 33 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_33_106 : ∀ u : Fin 5, Verify 33 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_34_101 : ∀ u : Fin 5, Verify 34 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_34_106 : ∀ u : Fin 5, Verify 34 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 106 5 5088 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb0_35_101 : ∀ u : Fin 5, Verify 35 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_35_106 : ∀ u : Fin 5, Verify 35 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_36_101 : ∀ u : Fin 5, Verify 36 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_36_106 : ∀ u : Fin 5, Verify 36 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_37_101 : ∀ u : Fin 5, Verify 37 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_37_106 : ∀ u : Fin 5, Verify 37 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_38_101 : ∀ u : Fin 5, Verify 38 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_38_106 : ∀ u : Fin 5, Verify 38 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb0_39_101 : ∀ u : Fin 5, Verify 39 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (101+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 101 5 5088 (by decide +kernel)
theorem checkBackIIb0_39_106 : ∀ u : Fin 5, Verify 39 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (106+u.val)) 5088 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 106 5 5088 (by decide +kernel)
theorem checkBackIIb1_7_111 : ∀ u : Fin 5, Verify 7 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_7_116 : ∀ u : Fin 2, Verify 7 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_8_111 : ∀ u : Fin 5, Verify 8 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_8_116 : ∀ u : Fin 2, Verify 8 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 116 2 4990 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb1_9_111 : ∀ u : Fin 5, Verify 9 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_9_116 : ∀ u : Fin 2, Verify 9 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_10_111 : ∀ u : Fin 5, Verify 10 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_10_116 : ∀ u : Fin 2, Verify 10 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_11_111 : ∀ u : Fin 5, Verify 11 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_11_116 : ∀ u : Fin 2, Verify 11 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_12_111 : ∀ u : Fin 5, Verify 12 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_12_116 : ∀ u : Fin 2, Verify 12 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_13_111 : ∀ u : Fin 5, Verify 13 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_13_116 : ∀ u : Fin 2, Verify 13 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_14_111 : ∀ u : Fin 5, Verify 14 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_14_116 : ∀ u : Fin 2, Verify 14 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_15_111 : ∀ u : Fin 5, Verify 15 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_15_116 : ∀ u : Fin 2, Verify 15 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 116 2 4990 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb1_16_111 : ∀ u : Fin 5, Verify 16 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_16_116 : ∀ u : Fin 2, Verify 16 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_17_111 : ∀ u : Fin 5, Verify 17 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_17_116 : ∀ u : Fin 2, Verify 17 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_18_111 : ∀ u : Fin 5, Verify 18 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_18_116 : ∀ u : Fin 2, Verify 18 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_19_111 : ∀ u : Fin 5, Verify 19 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_19_116 : ∀ u : Fin 2, Verify 19 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_20_111 : ∀ u : Fin 5, Verify 20 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_20_116 : ∀ u : Fin 2, Verify 20 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_21_111 : ∀ u : Fin 5, Verify 21 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_21_116 : ∀ u : Fin 2, Verify 21 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_22_111 : ∀ u : Fin 5, Verify 22 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_22_116 : ∀ u : Fin 2, Verify 22 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 116 2 4990 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb1_23_111 : ∀ u : Fin 5, Verify 23 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_23_116 : ∀ u : Fin 2, Verify 23 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_24_111 : ∀ u : Fin 5, Verify 24 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_24_116 : ∀ u : Fin 2, Verify 24 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_25_111 : ∀ u : Fin 5, Verify 25 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_25_116 : ∀ u : Fin 2, Verify 25 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_26_111 : ∀ u : Fin 5, Verify 26 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_26_116 : ∀ u : Fin 2, Verify 26 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_27_111 : ∀ u : Fin 5, Verify 27 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_27_116 : ∀ u : Fin 2, Verify 27 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_28_111 : ∀ u : Fin 5, Verify 28 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_28_116 : ∀ u : Fin 2, Verify 28 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_29_111 : ∀ u : Fin 5, Verify 29 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_29_116 : ∀ u : Fin 2, Verify 29 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 116 2 4990 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb1_30_111 : ∀ u : Fin 5, Verify 30 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_30_116 : ∀ u : Fin 2, Verify 30 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_31_111 : ∀ u : Fin 5, Verify 31 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_31_116 : ∀ u : Fin 2, Verify 31 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_32_111 : ∀ u : Fin 5, Verify 32 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_32_116 : ∀ u : Fin 2, Verify 32 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_33_111 : ∀ u : Fin 5, Verify 33 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_33_116 : ∀ u : Fin 2, Verify 33 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_34_111 : ∀ u : Fin 5, Verify 34 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_34_116 : ∀ u : Fin 2, Verify 34 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_35_111 : ∀ u : Fin 5, Verify 35 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_35_116 : ∀ u : Fin 2, Verify 35 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_36_111 : ∀ u : Fin 5, Verify 36 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_36_116 : ∀ u : Fin 2, Verify 36 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 116 2 4990 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb1_37_111 : ∀ u : Fin 5, Verify 37 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_37_116 : ∀ u : Fin 2, Verify 37 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_38_111 : ∀ u : Fin 5, Verify 38 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_38_116 : ∀ u : Fin 2, Verify 38 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb1_39_111 : ∀ u : Fin 5, Verify 39 7 (111+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (111+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (111+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 111 5 4990 (by decide +kernel)
theorem checkBackIIb1_39_116 : ∀ u : Fin 2, Verify 39 7 (116+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (116+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (116+u.val)) 4990 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 116 2 4990 (by decide +kernel)
theorem checkBackIIb2_7_118 : ∀ u : Fin 5, Verify 7 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_7_123 : ∀ u : Fin 5, Verify 7 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_7_128 : ∀ u : Fin 5, Verify 7 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_8_118 : ∀ u : Fin 5, Verify 8 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_8_123 : ∀ u : Fin 5, Verify 8 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_8_128 : ∀ u : Fin 5, Verify 8 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_9_118 : ∀ u : Fin 5, Verify 9 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_9_123 : ∀ u : Fin 5, Verify 9 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 123 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_9_128 : ∀ u : Fin 5, Verify 9 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_10_118 : ∀ u : Fin 5, Verify 10 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_10_123 : ∀ u : Fin 5, Verify 10 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_10_128 : ∀ u : Fin 5, Verify 10 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_11_118 : ∀ u : Fin 5, Verify 11 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_11_123 : ∀ u : Fin 5, Verify 11 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_11_128 : ∀ u : Fin 5, Verify 11 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_12_118 : ∀ u : Fin 5, Verify 12 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_12_123 : ∀ u : Fin 5, Verify 12 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_12_128 : ∀ u : Fin 5, Verify 12 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_13_118 : ∀ u : Fin 5, Verify 13 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_13_123 : ∀ u : Fin 5, Verify 13 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_13_128 : ∀ u : Fin 5, Verify 13 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_14_118 : ∀ u : Fin 5, Verify 14 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 118 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_14_123 : ∀ u : Fin 5, Verify 14 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_14_128 : ∀ u : Fin 5, Verify 14 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_15_118 : ∀ u : Fin 5, Verify 15 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_15_123 : ∀ u : Fin 5, Verify 15 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_15_128 : ∀ u : Fin 5, Verify 15 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_16_118 : ∀ u : Fin 5, Verify 16 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_16_123 : ∀ u : Fin 5, Verify 16 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_16_128 : ∀ u : Fin 5, Verify 16 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_17_118 : ∀ u : Fin 5, Verify 17 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_17_123 : ∀ u : Fin 5, Verify 17 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_17_128 : ∀ u : Fin 5, Verify 17 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_18_118 : ∀ u : Fin 5, Verify 18 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_18_123 : ∀ u : Fin 5, Verify 18 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_18_128 : ∀ u : Fin 5, Verify 18 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 128 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_19_118 : ∀ u : Fin 5, Verify 19 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_19_123 : ∀ u : Fin 5, Verify 19 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_19_128 : ∀ u : Fin 5, Verify 19 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_20_118 : ∀ u : Fin 5, Verify 20 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_20_123 : ∀ u : Fin 5, Verify 20 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_20_128 : ∀ u : Fin 5, Verify 20 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_21_118 : ∀ u : Fin 5, Verify 21 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_21_123 : ∀ u : Fin 5, Verify 21 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_21_128 : ∀ u : Fin 5, Verify 21 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_22_118 : ∀ u : Fin 5, Verify 22 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_22_123 : ∀ u : Fin 5, Verify 22 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_22_128 : ∀ u : Fin 5, Verify 22 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_23_118 : ∀ u : Fin 5, Verify 23 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_23_123 : ∀ u : Fin 5, Verify 23 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 123 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_23_128 : ∀ u : Fin 5, Verify 23 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_24_118 : ∀ u : Fin 5, Verify 24 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_24_123 : ∀ u : Fin 5, Verify 24 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_24_128 : ∀ u : Fin 5, Verify 24 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_25_118 : ∀ u : Fin 5, Verify 25 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_25_123 : ∀ u : Fin 5, Verify 25 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_25_128 : ∀ u : Fin 5, Verify 25 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_26_118 : ∀ u : Fin 5, Verify 26 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_26_123 : ∀ u : Fin 5, Verify 26 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_26_128 : ∀ u : Fin 5, Verify 26 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_27_118 : ∀ u : Fin 5, Verify 27 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_27_123 : ∀ u : Fin 5, Verify 27 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_27_128 : ∀ u : Fin 5, Verify 27 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_28_118 : ∀ u : Fin 5, Verify 28 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 118 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_28_123 : ∀ u : Fin 5, Verify 28 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_28_128 : ∀ u : Fin 5, Verify 28 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_29_118 : ∀ u : Fin 5, Verify 29 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_29_123 : ∀ u : Fin 5, Verify 29 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_29_128 : ∀ u : Fin 5, Verify 29 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_30_118 : ∀ u : Fin 5, Verify 30 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_30_123 : ∀ u : Fin 5, Verify 30 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_30_128 : ∀ u : Fin 5, Verify 30 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_31_118 : ∀ u : Fin 5, Verify 31 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_31_123 : ∀ u : Fin 5, Verify 31 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_31_128 : ∀ u : Fin 5, Verify 31 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_32_118 : ∀ u : Fin 5, Verify 32 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_32_123 : ∀ u : Fin 5, Verify 32 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_32_128 : ∀ u : Fin 5, Verify 32 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 128 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_33_118 : ∀ u : Fin 5, Verify 33 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_33_123 : ∀ u : Fin 5, Verify 33 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_33_128 : ∀ u : Fin 5, Verify 33 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_34_118 : ∀ u : Fin 5, Verify 34 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_34_123 : ∀ u : Fin 5, Verify 34 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_34_128 : ∀ u : Fin 5, Verify 34 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_35_118 : ∀ u : Fin 5, Verify 35 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_35_123 : ∀ u : Fin 5, Verify 35 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_35_128 : ∀ u : Fin 5, Verify 35 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_36_118 : ∀ u : Fin 5, Verify 36 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_36_123 : ∀ u : Fin 5, Verify 36 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_36_128 : ∀ u : Fin 5, Verify 36 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_37_118 : ∀ u : Fin 5, Verify 37 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_37_123 : ∀ u : Fin 5, Verify 37 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 123 5 4924 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb2_37_128 : ∀ u : Fin 5, Verify 37 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_38_118 : ∀ u : Fin 5, Verify 38 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_38_123 : ∀ u : Fin 5, Verify 38 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_38_128 : ∀ u : Fin 5, Verify 38 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb2_39_118 : ∀ u : Fin 5, Verify 39 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (118+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 118 5 4924 (by decide +kernel)
theorem checkBackIIb2_39_123 : ∀ u : Fin 5, Verify 39 7 (123+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (123+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (123+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 123 5 4924 (by decide +kernel)
theorem checkBackIIb2_39_128 : ∀ u : Fin 5, Verify 39 7 (128+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (128+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (128+u.val)) 4924 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 128 5 4924 (by decide +kernel)
theorem checkBackIIb3_7_133 : ∀ u : Fin 5, Verify 7 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_7_138 : ∀ u : Fin 5, Verify 7 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_7_143 : ∀ u : Fin 5, Verify 7 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_7_148 : ∀ u : Fin 5, Verify 7 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_7_153 : ∀ u : Fin 5, Verify 7 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_7_158 : ∀ u : Fin 5, Verify 7 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_8_133 : ∀ u : Fin 5, Verify 8 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 133 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_8_138 : ∀ u : Fin 5, Verify 8 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_8_143 : ∀ u : Fin 5, Verify 8 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_8_148 : ∀ u : Fin 5, Verify 8 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_8_153 : ∀ u : Fin 5, Verify 8 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_8_158 : ∀ u : Fin 5, Verify 8 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_133 : ∀ u : Fin 5, Verify 9 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_138 : ∀ u : Fin 5, Verify 9 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_143 : ∀ u : Fin 5, Verify 9 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_148 : ∀ u : Fin 5, Verify 9 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_153 : ∀ u : Fin 5, Verify 9 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_9_158 : ∀ u : Fin 5, Verify 9 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_10_133 : ∀ u : Fin 5, Verify 10 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_10_138 : ∀ u : Fin 5, Verify 10 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_10_143 : ∀ u : Fin 5, Verify 10 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 143 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_10_148 : ∀ u : Fin 5, Verify 10 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_10_153 : ∀ u : Fin 5, Verify 10 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_10_158 : ∀ u : Fin 5, Verify 10 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_133 : ∀ u : Fin 5, Verify 11 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_138 : ∀ u : Fin 5, Verify 11 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_143 : ∀ u : Fin 5, Verify 11 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_148 : ∀ u : Fin 5, Verify 11 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_153 : ∀ u : Fin 5, Verify 11 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_11_158 : ∀ u : Fin 5, Verify 11 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_12_133 : ∀ u : Fin 5, Verify 12 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_12_138 : ∀ u : Fin 5, Verify 12 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_12_143 : ∀ u : Fin 5, Verify 12 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_12_148 : ∀ u : Fin 5, Verify 12 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_12_153 : ∀ u : Fin 5, Verify 12 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 153 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_12_158 : ∀ u : Fin 5, Verify 12 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_133 : ∀ u : Fin 5, Verify 13 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_138 : ∀ u : Fin 5, Verify 13 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_143 : ∀ u : Fin 5, Verify 13 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_148 : ∀ u : Fin 5, Verify 13 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_153 : ∀ u : Fin 5, Verify 13 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_13_158 : ∀ u : Fin 5, Verify 13 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_133 : ∀ u : Fin 5, Verify 14 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_138 : ∀ u : Fin 5, Verify 14 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_143 : ∀ u : Fin 5, Verify 14 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_148 : ∀ u : Fin 5, Verify 14 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_153 : ∀ u : Fin 5, Verify 14 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_14_158 : ∀ u : Fin 5, Verify 14 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_15_133 : ∀ u : Fin 5, Verify 15 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 133 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_15_138 : ∀ u : Fin 5, Verify 15 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_15_143 : ∀ u : Fin 5, Verify 15 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_15_148 : ∀ u : Fin 5, Verify 15 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_15_153 : ∀ u : Fin 5, Verify 15 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_15_158 : ∀ u : Fin 5, Verify 15 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_133 : ∀ u : Fin 5, Verify 16 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_138 : ∀ u : Fin 5, Verify 16 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_143 : ∀ u : Fin 5, Verify 16 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_148 : ∀ u : Fin 5, Verify 16 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_153 : ∀ u : Fin 5, Verify 16 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_16_158 : ∀ u : Fin 5, Verify 16 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_17_133 : ∀ u : Fin 5, Verify 17 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_17_138 : ∀ u : Fin 5, Verify 17 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_17_143 : ∀ u : Fin 5, Verify 17 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 143 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_17_148 : ∀ u : Fin 5, Verify 17 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_17_153 : ∀ u : Fin 5, Verify 17 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_17_158 : ∀ u : Fin 5, Verify 17 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_133 : ∀ u : Fin 5, Verify 18 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_138 : ∀ u : Fin 5, Verify 18 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_143 : ∀ u : Fin 5, Verify 18 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_148 : ∀ u : Fin 5, Verify 18 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_153 : ∀ u : Fin 5, Verify 18 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_18_158 : ∀ u : Fin 5, Verify 18 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_19_133 : ∀ u : Fin 5, Verify 19 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_19_138 : ∀ u : Fin 5, Verify 19 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_19_143 : ∀ u : Fin 5, Verify 19 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_19_148 : ∀ u : Fin 5, Verify 19 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_19_153 : ∀ u : Fin 5, Verify 19 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 153 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_19_158 : ∀ u : Fin 5, Verify 19 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_133 : ∀ u : Fin 5, Verify 20 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_138 : ∀ u : Fin 5, Verify 20 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_143 : ∀ u : Fin 5, Verify 20 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_148 : ∀ u : Fin 5, Verify 20 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_153 : ∀ u : Fin 5, Verify 20 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_20_158 : ∀ u : Fin 5, Verify 20 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_133 : ∀ u : Fin 5, Verify 21 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_138 : ∀ u : Fin 5, Verify 21 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_143 : ∀ u : Fin 5, Verify 21 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_148 : ∀ u : Fin 5, Verify 21 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_153 : ∀ u : Fin 5, Verify 21 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_21_158 : ∀ u : Fin 5, Verify 21 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_22_133 : ∀ u : Fin 5, Verify 22 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 133 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_22_138 : ∀ u : Fin 5, Verify 22 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_22_143 : ∀ u : Fin 5, Verify 22 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_22_148 : ∀ u : Fin 5, Verify 22 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_22_153 : ∀ u : Fin 5, Verify 22 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_22_158 : ∀ u : Fin 5, Verify 22 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_133 : ∀ u : Fin 5, Verify 23 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_138 : ∀ u : Fin 5, Verify 23 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_143 : ∀ u : Fin 5, Verify 23 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_148 : ∀ u : Fin 5, Verify 23 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_153 : ∀ u : Fin 5, Verify 23 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_23_158 : ∀ u : Fin 5, Verify 23 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_24_133 : ∀ u : Fin 5, Verify 24 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_24_138 : ∀ u : Fin 5, Verify 24 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_24_143 : ∀ u : Fin 5, Verify 24 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 143 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_24_148 : ∀ u : Fin 5, Verify 24 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_24_153 : ∀ u : Fin 5, Verify 24 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_24_158 : ∀ u : Fin 5, Verify 24 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_133 : ∀ u : Fin 5, Verify 25 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_138 : ∀ u : Fin 5, Verify 25 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_143 : ∀ u : Fin 5, Verify 25 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_148 : ∀ u : Fin 5, Verify 25 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_153 : ∀ u : Fin 5, Verify 25 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_25_158 : ∀ u : Fin 5, Verify 25 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_26_133 : ∀ u : Fin 5, Verify 26 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_26_138 : ∀ u : Fin 5, Verify 26 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_26_143 : ∀ u : Fin 5, Verify 26 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_26_148 : ∀ u : Fin 5, Verify 26 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_26_153 : ∀ u : Fin 5, Verify 26 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 153 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_26_158 : ∀ u : Fin 5, Verify 26 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_133 : ∀ u : Fin 5, Verify 27 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_138 : ∀ u : Fin 5, Verify 27 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_143 : ∀ u : Fin 5, Verify 27 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_148 : ∀ u : Fin 5, Verify 27 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_153 : ∀ u : Fin 5, Verify 27 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_27_158 : ∀ u : Fin 5, Verify 27 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_133 : ∀ u : Fin 5, Verify 28 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_138 : ∀ u : Fin 5, Verify 28 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_143 : ∀ u : Fin 5, Verify 28 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_148 : ∀ u : Fin 5, Verify 28 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_153 : ∀ u : Fin 5, Verify 28 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_28_158 : ∀ u : Fin 5, Verify 28 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_29_133 : ∀ u : Fin 5, Verify 29 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 133 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_29_138 : ∀ u : Fin 5, Verify 29 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_29_143 : ∀ u : Fin 5, Verify 29 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_29_148 : ∀ u : Fin 5, Verify 29 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_29_153 : ∀ u : Fin 5, Verify 29 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_29_158 : ∀ u : Fin 5, Verify 29 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_133 : ∀ u : Fin 5, Verify 30 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_138 : ∀ u : Fin 5, Verify 30 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_143 : ∀ u : Fin 5, Verify 30 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_148 : ∀ u : Fin 5, Verify 30 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_153 : ∀ u : Fin 5, Verify 30 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_30_158 : ∀ u : Fin 5, Verify 30 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_31_133 : ∀ u : Fin 5, Verify 31 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_31_138 : ∀ u : Fin 5, Verify 31 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_31_143 : ∀ u : Fin 5, Verify 31 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 143 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_31_148 : ∀ u : Fin 5, Verify 31 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_31_153 : ∀ u : Fin 5, Verify 31 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_31_158 : ∀ u : Fin 5, Verify 31 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_133 : ∀ u : Fin 5, Verify 32 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_138 : ∀ u : Fin 5, Verify 32 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_143 : ∀ u : Fin 5, Verify 32 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_148 : ∀ u : Fin 5, Verify 32 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_153 : ∀ u : Fin 5, Verify 32 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_32_158 : ∀ u : Fin 5, Verify 32 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_33_133 : ∀ u : Fin 5, Verify 33 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_33_138 : ∀ u : Fin 5, Verify 33 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_33_143 : ∀ u : Fin 5, Verify 33 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_33_148 : ∀ u : Fin 5, Verify 33 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_33_153 : ∀ u : Fin 5, Verify 33 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 153 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_33_158 : ∀ u : Fin 5, Verify 33 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_133 : ∀ u : Fin 5, Verify 34 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_138 : ∀ u : Fin 5, Verify 34 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_143 : ∀ u : Fin 5, Verify 34 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_148 : ∀ u : Fin 5, Verify 34 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_153 : ∀ u : Fin 5, Verify 34 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_34_158 : ∀ u : Fin 5, Verify 34 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_133 : ∀ u : Fin 5, Verify 35 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_138 : ∀ u : Fin 5, Verify 35 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_143 : ∀ u : Fin 5, Verify 35 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_148 : ∀ u : Fin 5, Verify 35 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_153 : ∀ u : Fin 5, Verify 35 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_35_158 : ∀ u : Fin 5, Verify 35 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_36_133 : ∀ u : Fin 5, Verify 36 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 133 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_36_138 : ∀ u : Fin 5, Verify 36 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_36_143 : ∀ u : Fin 5, Verify 36 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_36_148 : ∀ u : Fin 5, Verify 36 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_36_153 : ∀ u : Fin 5, Verify 36 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_36_158 : ∀ u : Fin 5, Verify 36 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_133 : ∀ u : Fin 5, Verify 37 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_138 : ∀ u : Fin 5, Verify 37 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_143 : ∀ u : Fin 5, Verify 37 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_148 : ∀ u : Fin 5, Verify 37 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_153 : ∀ u : Fin 5, Verify 37 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_37_158 : ∀ u : Fin 5, Verify 37 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_38_133 : ∀ u : Fin 5, Verify 38 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_38_138 : ∀ u : Fin 5, Verify 38 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_38_143 : ∀ u : Fin 5, Verify 38 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 143 5 4789 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb3_38_148 : ∀ u : Fin 5, Verify 38 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_38_153 : ∀ u : Fin 5, Verify 38 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_38_158 : ∀ u : Fin 5, Verify 38 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_133 : ∀ u : Fin 5, Verify 39 7 (133+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (133+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (133+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 133 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_138 : ∀ u : Fin 5, Verify 39 7 (138+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (138+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (138+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 138 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_143 : ∀ u : Fin 5, Verify 39 7 (143+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (143+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (143+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 143 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_148 : ∀ u : Fin 5, Verify 39 7 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (148+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (148+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 148 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_153 : ∀ u : Fin 5, Verify 39 7 (153+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (153+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 153 5 4789 (by decide +kernel)
theorem checkBackIIb3_39_158 : ∀ u : Fin 5, Verify 39 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (158+u.val)) 4789 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 158 5 4789 (by decide +kernel)
theorem checkBackIIb4_7_163 : ∀ u : Fin 5, Verify 7 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_7_168 : ∀ u : Fin 5, Verify 7 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_7_173 : ∀ u : Fin 5, Verify 7 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_7_178 : ∀ u : Fin 4, Verify 7 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_8_163 : ∀ u : Fin 5, Verify 8 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 163 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_8_168 : ∀ u : Fin 5, Verify 8 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_8_173 : ∀ u : Fin 5, Verify 8 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_8_178 : ∀ u : Fin 4, Verify 8 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_9_163 : ∀ u : Fin 5, Verify 9 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_9_168 : ∀ u : Fin 5, Verify 9 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_9_173 : ∀ u : Fin 5, Verify 9 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_9_178 : ∀ u : Fin 4, Verify 9 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_10_163 : ∀ u : Fin 5, Verify 10 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_10_168 : ∀ u : Fin 5, Verify 10 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_10_173 : ∀ u : Fin 5, Verify 10 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_10_178 : ∀ u : Fin 4, Verify 10 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_11_163 : ∀ u : Fin 5, Verify 11 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_11_168 : ∀ u : Fin 5, Verify 11 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_11_173 : ∀ u : Fin 5, Verify 11 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 173 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_11_178 : ∀ u : Fin 4, Verify 11 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_12_163 : ∀ u : Fin 5, Verify 12 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_12_168 : ∀ u : Fin 5, Verify 12 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_12_173 : ∀ u : Fin 5, Verify 12 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_12_178 : ∀ u : Fin 4, Verify 12 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_13_163 : ∀ u : Fin 5, Verify 13 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_13_168 : ∀ u : Fin 5, Verify 13 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_13_173 : ∀ u : Fin 5, Verify 13 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_13_178 : ∀ u : Fin 4, Verify 13 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_14_163 : ∀ u : Fin 5, Verify 14 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_14_168 : ∀ u : Fin 5, Verify 14 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_14_173 : ∀ u : Fin 5, Verify 14 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_14_178 : ∀ u : Fin 4, Verify 14 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_15_163 : ∀ u : Fin 5, Verify 15 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 163 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_15_168 : ∀ u : Fin 5, Verify 15 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_15_173 : ∀ u : Fin 5, Verify 15 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_15_178 : ∀ u : Fin 4, Verify 15 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_16_163 : ∀ u : Fin 5, Verify 16 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_16_168 : ∀ u : Fin 5, Verify 16 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_16_173 : ∀ u : Fin 5, Verify 16 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_16_178 : ∀ u : Fin 4, Verify 16 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_17_163 : ∀ u : Fin 5, Verify 17 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_17_168 : ∀ u : Fin 5, Verify 17 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_17_173 : ∀ u : Fin 5, Verify 17 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_17_178 : ∀ u : Fin 4, Verify 17 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_18_163 : ∀ u : Fin 5, Verify 18 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_18_168 : ∀ u : Fin 5, Verify 18 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_18_173 : ∀ u : Fin 5, Verify 18 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 173 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_18_178 : ∀ u : Fin 4, Verify 18 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_19_163 : ∀ u : Fin 5, Verify 19 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_19_168 : ∀ u : Fin 5, Verify 19 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_19_173 : ∀ u : Fin 5, Verify 19 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_19_178 : ∀ u : Fin 4, Verify 19 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_20_163 : ∀ u : Fin 5, Verify 20 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_20_168 : ∀ u : Fin 5, Verify 20 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_20_173 : ∀ u : Fin 5, Verify 20 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_20_178 : ∀ u : Fin 4, Verify 20 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_21_163 : ∀ u : Fin 5, Verify 21 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_21_168 : ∀ u : Fin 5, Verify 21 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_21_173 : ∀ u : Fin 5, Verify 21 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_21_178 : ∀ u : Fin 4, Verify 21 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_22_163 : ∀ u : Fin 5, Verify 22 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 163 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_22_168 : ∀ u : Fin 5, Verify 22 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_22_173 : ∀ u : Fin 5, Verify 22 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_22_178 : ∀ u : Fin 4, Verify 22 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_23_163 : ∀ u : Fin 5, Verify 23 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_23_168 : ∀ u : Fin 5, Verify 23 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_23_173 : ∀ u : Fin 5, Verify 23 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_23_178 : ∀ u : Fin 4, Verify 23 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_24_163 : ∀ u : Fin 5, Verify 24 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_24_168 : ∀ u : Fin 5, Verify 24 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_24_173 : ∀ u : Fin 5, Verify 24 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_24_178 : ∀ u : Fin 4, Verify 24 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_25_163 : ∀ u : Fin 5, Verify 25 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_25_168 : ∀ u : Fin 5, Verify 25 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_25_173 : ∀ u : Fin 5, Verify 25 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 173 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_25_178 : ∀ u : Fin 4, Verify 25 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_26_163 : ∀ u : Fin 5, Verify 26 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_26_168 : ∀ u : Fin 5, Verify 26 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_26_173 : ∀ u : Fin 5, Verify 26 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_26_178 : ∀ u : Fin 4, Verify 26 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_27_163 : ∀ u : Fin 5, Verify 27 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_27_168 : ∀ u : Fin 5, Verify 27 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_27_173 : ∀ u : Fin 5, Verify 27 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_27_178 : ∀ u : Fin 4, Verify 27 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_28_163 : ∀ u : Fin 5, Verify 28 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_28_168 : ∀ u : Fin 5, Verify 28 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_28_173 : ∀ u : Fin 5, Verify 28 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_28_178 : ∀ u : Fin 4, Verify 28 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_29_163 : ∀ u : Fin 5, Verify 29 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 163 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_29_168 : ∀ u : Fin 5, Verify 29 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_29_173 : ∀ u : Fin 5, Verify 29 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_29_178 : ∀ u : Fin 4, Verify 29 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_30_163 : ∀ u : Fin 5, Verify 30 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_30_168 : ∀ u : Fin 5, Verify 30 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_30_173 : ∀ u : Fin 5, Verify 30 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_30_178 : ∀ u : Fin 4, Verify 30 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_31_163 : ∀ u : Fin 5, Verify 31 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_31_168 : ∀ u : Fin 5, Verify 31 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_31_173 : ∀ u : Fin 5, Verify 31 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_31_178 : ∀ u : Fin 4, Verify 31 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_32_163 : ∀ u : Fin 5, Verify 32 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_32_168 : ∀ u : Fin 5, Verify 32 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_32_173 : ∀ u : Fin 5, Verify 32 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 173 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_32_178 : ∀ u : Fin 4, Verify 32 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_33_163 : ∀ u : Fin 5, Verify 33 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_33_168 : ∀ u : Fin 5, Verify 33 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_33_173 : ∀ u : Fin 5, Verify 33 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_33_178 : ∀ u : Fin 4, Verify 33 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_34_163 : ∀ u : Fin 5, Verify 34 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_34_168 : ∀ u : Fin 5, Verify 34 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_34_173 : ∀ u : Fin 5, Verify 34 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_34_178 : ∀ u : Fin 4, Verify 34 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_35_163 : ∀ u : Fin 5, Verify 35 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_35_168 : ∀ u : Fin 5, Verify 35 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_35_173 : ∀ u : Fin 5, Verify 35 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_35_178 : ∀ u : Fin 4, Verify 35 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_36_163 : ∀ u : Fin 5, Verify 36 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 163 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_36_168 : ∀ u : Fin 5, Verify 36 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_36_173 : ∀ u : Fin 5, Verify 36 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_36_178 : ∀ u : Fin 4, Verify 36 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_37_163 : ∀ u : Fin 5, Verify 37 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_37_168 : ∀ u : Fin 5, Verify 37 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_37_173 : ∀ u : Fin 5, Verify 37 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_37_178 : ∀ u : Fin 4, Verify 37 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_38_163 : ∀ u : Fin 5, Verify 38 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_38_168 : ∀ u : Fin 5, Verify 38 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_38_173 : ∀ u : Fin 5, Verify 38 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 173 5 4515 (by decide +kernel)
theorem checkBackIIb4_38_178 : ∀ u : Fin 4, Verify 38 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 178 4 4515 (by decide +kernel)
theorem checkBackIIb4_39_163 : ∀ u : Fin 5, Verify 39 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (163+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 163 5 4515 (by decide +kernel)
theorem checkBackIIb4_39_168 : ∀ u : Fin 5, Verify 39 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (168+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 168 5 4515 (by decide +kernel)
theorem checkBackIIb4_39_173 : ∀ u : Fin 5, Verify 39 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (173+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 173 5 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIb4_39_178 : ∀ u : Fin 4, Verify 39 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (178+u.val)) 4515 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 178 4 4515 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackIIb0_7_101 : Window 7 7 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_7_101
private theorem winBackIIb0_7_106 : Window 7 7 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_7_106
private theorem winBackIIb0_8_101 : Window 8 8 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_8_101
private theorem winBackIIb0_8_106 : Window 8 8 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_8_106
private theorem winBackIIb0_9_101 : Window 9 9 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_9_101
private theorem winBackIIb0_9_106 : Window 9 9 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_9_106
private theorem winBackIIb0_10_101 : Window 10 10 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_10_101
private theorem winBackIIb0_10_106 : Window 10 10 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_10_106
private theorem winBackIIb0_11_101 : Window 11 11 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_11_101
private theorem winBackIIb0_11_106 : Window 11 11 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_11_106
private theorem winBackIIb0_12_101 : Window 12 12 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_12_101
private theorem winBackIIb0_12_106 : Window 12 12 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_12_106
private theorem winBackIIb0_13_101 : Window 13 13 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_13_101
private theorem winBackIIb0_13_106 : Window 13 13 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_13_106
private theorem winBackIIb0_14_101 : Window 14 14 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_14_101
private theorem winBackIIb0_14_106 : Window 14 14 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_14_106
private theorem winBackIIb0_15_101 : Window 15 15 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_15_101
private theorem winBackIIb0_15_106 : Window 15 15 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_15_106
private theorem winBackIIb0_16_101 : Window 16 16 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_16_101
private theorem winBackIIb0_16_106 : Window 16 16 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_16_106
private theorem winBackIIb0_17_101 : Window 17 17 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_17_101
private theorem winBackIIb0_17_106 : Window 17 17 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_17_106
private theorem winBackIIb0_18_101 : Window 18 18 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_18_101
private theorem winBackIIb0_18_106 : Window 18 18 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_18_106
private theorem winBackIIb0_19_101 : Window 19 19 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_19_101
private theorem winBackIIb0_19_106 : Window 19 19 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_19_106
private theorem winBackIIb0_20_101 : Window 20 20 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_20_101
private theorem winBackIIb0_20_106 : Window 20 20 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_20_106
private theorem winBackIIb0_21_101 : Window 21 21 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_21_101
private theorem winBackIIb0_21_106 : Window 21 21 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_21_106
private theorem winBackIIb0_22_101 : Window 22 22 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_22_101
private theorem winBackIIb0_22_106 : Window 22 22 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_22_106
private theorem winBackIIb0_23_101 : Window 23 23 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_23_101
private theorem winBackIIb0_23_106 : Window 23 23 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_23_106
private theorem winBackIIb0_24_101 : Window 24 24 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_24_101
private theorem winBackIIb0_24_106 : Window 24 24 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_24_106
private theorem winBackIIb0_25_101 : Window 25 25 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_25_101
private theorem winBackIIb0_25_106 : Window 25 25 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_25_106
private theorem winBackIIb0_26_101 : Window 26 26 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_26_101
private theorem winBackIIb0_26_106 : Window 26 26 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_26_106
private theorem winBackIIb0_27_101 : Window 27 27 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_27_101
private theorem winBackIIb0_27_106 : Window 27 27 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_27_106
private theorem winBackIIb0_28_101 : Window 28 28 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_28_101
private theorem winBackIIb0_28_106 : Window 28 28 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_28_106
private theorem winBackIIb0_29_101 : Window 29 29 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_29_101
private theorem winBackIIb0_29_106 : Window 29 29 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_29_106
private theorem winBackIIb0_30_101 : Window 30 30 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_30_101
private theorem winBackIIb0_30_106 : Window 30 30 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_30_106
private theorem winBackIIb0_31_101 : Window 31 31 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_31_101
private theorem winBackIIb0_31_106 : Window 31 31 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_31_106
private theorem winBackIIb0_32_101 : Window 32 32 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_32_101
private theorem winBackIIb0_32_106 : Window 32 32 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_32_106
private theorem winBackIIb0_33_101 : Window 33 33 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_33_101
private theorem winBackIIb0_33_106 : Window 33 33 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_33_106
private theorem winBackIIb0_34_101 : Window 34 34 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_34_101
private theorem winBackIIb0_34_106 : Window 34 34 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_34_106
private theorem winBackIIb0_35_101 : Window 35 35 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_35_101
private theorem winBackIIb0_35_106 : Window 35 35 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_35_106
private theorem winBackIIb0_36_101 : Window 36 36 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_36_101
private theorem winBackIIb0_36_106 : Window 36 36 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_36_106
private theorem winBackIIb0_37_101 : Window 37 37 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_37_101
private theorem winBackIIb0_37_106 : Window 37 37 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_37_106
private theorem winBackIIb0_38_101 : Window 38 38 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_38_101
private theorem winBackIIb0_38_106 : Window 38 38 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_38_106
private theorem winBackIIb0_39_101 : Window 39 39 7 101 105 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_39_101
private theorem winBackIIb0_39_106 : Window 39 39 7 106 110 5088 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb0_39_106
private theorem wBackIIb0 : Window 7 39 7 101 110 5088 :=
  (windowS (windowS (windowS (windowS (windowS (windowJ winBackIIb0_7_101 winBackIIb0_7_106) (windowJ winBackIIb0_8_101 winBackIIb0_8_106)) (windowS (windowJ winBackIIb0_9_101 winBackIIb0_9_106) (windowJ winBackIIb0_10_101 winBackIIb0_10_106))) (windowS (windowS (windowJ winBackIIb0_11_101 winBackIIb0_11_106) (windowJ winBackIIb0_12_101 winBackIIb0_12_106)) (windowS (windowJ winBackIIb0_13_101 winBackIIb0_13_106) (windowJ winBackIIb0_14_101 winBackIIb0_14_106)))) (windowS (windowS (windowS (windowJ winBackIIb0_15_101 winBackIIb0_15_106) (windowJ winBackIIb0_16_101 winBackIIb0_16_106)) (windowS (windowJ winBackIIb0_17_101 winBackIIb0_17_106) (windowJ winBackIIb0_18_101 winBackIIb0_18_106))) (windowS (windowS (windowJ winBackIIb0_19_101 winBackIIb0_19_106) (windowJ winBackIIb0_20_101 winBackIIb0_20_106)) (windowS (windowJ winBackIIb0_21_101 winBackIIb0_21_106) (windowJ winBackIIb0_22_101 winBackIIb0_22_106))))) (windowS (windowS (windowS (windowS (windowJ winBackIIb0_23_101 winBackIIb0_23_106) (windowJ winBackIIb0_24_101 winBackIIb0_24_106)) (windowS (windowJ winBackIIb0_25_101 winBackIIb0_25_106) (windowJ winBackIIb0_26_101 winBackIIb0_26_106))) (windowS (windowS (windowJ winBackIIb0_27_101 winBackIIb0_27_106) (windowJ winBackIIb0_28_101 winBackIIb0_28_106)) (windowS (windowJ winBackIIb0_29_101 winBackIIb0_29_106) (windowJ winBackIIb0_30_101 winBackIIb0_30_106)))) (windowS (windowS (windowS (windowJ winBackIIb0_31_101 winBackIIb0_31_106) (windowJ winBackIIb0_32_101 winBackIIb0_32_106)) (windowS (windowJ winBackIIb0_33_101 winBackIIb0_33_106) (windowJ winBackIIb0_34_101 winBackIIb0_34_106))) (windowS (windowS (windowJ winBackIIb0_35_101 winBackIIb0_35_106) (windowJ winBackIIb0_36_101 winBackIIb0_36_106)) (windowS (windowJ winBackIIb0_37_101 winBackIIb0_37_106) (windowS (windowJ winBackIIb0_38_101 winBackIIb0_38_106) (windowJ winBackIIb0_39_101 winBackIIb0_39_106)))))))
private theorem leafBackIIb0_101 : Branch 7 101 7 5088 110 101 101 :=
  leaf (z:=15333) (d:=80) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb0_102 : Branch 7 101 7 5088 110 102 103 :=
  leaf (z:=15333) (d:=70) (g:=4092) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb0_104 : Branch 7 101 7 5088 110 104 107 :=
  leaf (z:=15333) (d:=50) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb0_108 : Branch 7 101 7 5088 110 108 110 :=
  leaf (z:=15333) (d:=10) (g:=4392) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIb0 : Cover 7 39 7 101 110 0 := cover wBackIIb0 (join (join leafBackIIb0_101 leafBackIIb0_102) (join leafBackIIb0_104 leafBackIIb0_108))
private theorem winBackIIb1_7_111 : Window 7 7 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_7_111
private theorem winBackIIb1_7_116 : Window 7 7 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_7_116
private theorem winBackIIb1_8_111 : Window 8 8 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_8_111
private theorem winBackIIb1_8_116 : Window 8 8 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_8_116
private theorem winBackIIb1_9_111 : Window 9 9 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_9_111
private theorem winBackIIb1_9_116 : Window 9 9 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_9_116
private theorem winBackIIb1_10_111 : Window 10 10 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_10_111
private theorem winBackIIb1_10_116 : Window 10 10 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_10_116
private theorem winBackIIb1_11_111 : Window 11 11 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_11_111
private theorem winBackIIb1_11_116 : Window 11 11 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_11_116
private theorem winBackIIb1_12_111 : Window 12 12 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_12_111
private theorem winBackIIb1_12_116 : Window 12 12 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_12_116
private theorem winBackIIb1_13_111 : Window 13 13 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_13_111
private theorem winBackIIb1_13_116 : Window 13 13 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_13_116
private theorem winBackIIb1_14_111 : Window 14 14 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_14_111
private theorem winBackIIb1_14_116 : Window 14 14 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_14_116
private theorem winBackIIb1_15_111 : Window 15 15 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_15_111
private theorem winBackIIb1_15_116 : Window 15 15 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_15_116
private theorem winBackIIb1_16_111 : Window 16 16 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_16_111
private theorem winBackIIb1_16_116 : Window 16 16 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_16_116
private theorem winBackIIb1_17_111 : Window 17 17 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_17_111
private theorem winBackIIb1_17_116 : Window 17 17 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_17_116
private theorem winBackIIb1_18_111 : Window 18 18 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_18_111
private theorem winBackIIb1_18_116 : Window 18 18 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_18_116
private theorem winBackIIb1_19_111 : Window 19 19 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_19_111
private theorem winBackIIb1_19_116 : Window 19 19 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_19_116
private theorem winBackIIb1_20_111 : Window 20 20 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_20_111
private theorem winBackIIb1_20_116 : Window 20 20 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_20_116
private theorem winBackIIb1_21_111 : Window 21 21 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_21_111
private theorem winBackIIb1_21_116 : Window 21 21 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_21_116
private theorem winBackIIb1_22_111 : Window 22 22 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_22_111
private theorem winBackIIb1_22_116 : Window 22 22 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_22_116
private theorem winBackIIb1_23_111 : Window 23 23 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_23_111
private theorem winBackIIb1_23_116 : Window 23 23 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_23_116
private theorem winBackIIb1_24_111 : Window 24 24 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_24_111
private theorem winBackIIb1_24_116 : Window 24 24 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_24_116
private theorem winBackIIb1_25_111 : Window 25 25 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_25_111
private theorem winBackIIb1_25_116 : Window 25 25 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_25_116
private theorem winBackIIb1_26_111 : Window 26 26 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_26_111
private theorem winBackIIb1_26_116 : Window 26 26 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_26_116
private theorem winBackIIb1_27_111 : Window 27 27 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_27_111
private theorem winBackIIb1_27_116 : Window 27 27 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_27_116
private theorem winBackIIb1_28_111 : Window 28 28 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_28_111
private theorem winBackIIb1_28_116 : Window 28 28 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_28_116
private theorem winBackIIb1_29_111 : Window 29 29 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_29_111
private theorem winBackIIb1_29_116 : Window 29 29 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_29_116
private theorem winBackIIb1_30_111 : Window 30 30 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_30_111
private theorem winBackIIb1_30_116 : Window 30 30 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_30_116
private theorem winBackIIb1_31_111 : Window 31 31 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_31_111
private theorem winBackIIb1_31_116 : Window 31 31 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_31_116
private theorem winBackIIb1_32_111 : Window 32 32 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_32_111
private theorem winBackIIb1_32_116 : Window 32 32 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_32_116
private theorem winBackIIb1_33_111 : Window 33 33 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_33_111
private theorem winBackIIb1_33_116 : Window 33 33 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_33_116
private theorem winBackIIb1_34_111 : Window 34 34 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_34_111
private theorem winBackIIb1_34_116 : Window 34 34 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_34_116
private theorem winBackIIb1_35_111 : Window 35 35 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_35_111
private theorem winBackIIb1_35_116 : Window 35 35 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_35_116
private theorem winBackIIb1_36_111 : Window 36 36 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_36_111
private theorem winBackIIb1_36_116 : Window 36 36 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_36_116
private theorem winBackIIb1_37_111 : Window 37 37 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_37_111
private theorem winBackIIb1_37_116 : Window 37 37 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_37_116
private theorem winBackIIb1_38_111 : Window 38 38 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_38_111
private theorem winBackIIb1_38_116 : Window 38 38 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_38_116
private theorem winBackIIb1_39_111 : Window 39 39 7 111 115 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_39_111
private theorem winBackIIb1_39_116 : Window 39 39 7 116 117 4990 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb1_39_116
private theorem wBackIIb1 : Window 7 39 7 111 117 4990 :=
  (windowS (windowS (windowS (windowS (windowS (windowJ winBackIIb1_7_111 winBackIIb1_7_116) (windowJ winBackIIb1_8_111 winBackIIb1_8_116)) (windowS (windowJ winBackIIb1_9_111 winBackIIb1_9_116) (windowJ winBackIIb1_10_111 winBackIIb1_10_116))) (windowS (windowS (windowJ winBackIIb1_11_111 winBackIIb1_11_116) (windowJ winBackIIb1_12_111 winBackIIb1_12_116)) (windowS (windowJ winBackIIb1_13_111 winBackIIb1_13_116) (windowJ winBackIIb1_14_111 winBackIIb1_14_116)))) (windowS (windowS (windowS (windowJ winBackIIb1_15_111 winBackIIb1_15_116) (windowJ winBackIIb1_16_111 winBackIIb1_16_116)) (windowS (windowJ winBackIIb1_17_111 winBackIIb1_17_116) (windowJ winBackIIb1_18_111 winBackIIb1_18_116))) (windowS (windowS (windowJ winBackIIb1_19_111 winBackIIb1_19_116) (windowJ winBackIIb1_20_111 winBackIIb1_20_116)) (windowS (windowJ winBackIIb1_21_111 winBackIIb1_21_116) (windowJ winBackIIb1_22_111 winBackIIb1_22_116))))) (windowS (windowS (windowS (windowS (windowJ winBackIIb1_23_111 winBackIIb1_23_116) (windowJ winBackIIb1_24_111 winBackIIb1_24_116)) (windowS (windowJ winBackIIb1_25_111 winBackIIb1_25_116) (windowJ winBackIIb1_26_111 winBackIIb1_26_116))) (windowS (windowS (windowJ winBackIIb1_27_111 winBackIIb1_27_116) (windowJ winBackIIb1_28_111 winBackIIb1_28_116)) (windowS (windowJ winBackIIb1_29_111 winBackIIb1_29_116) (windowJ winBackIIb1_30_111 winBackIIb1_30_116)))) (windowS (windowS (windowS (windowJ winBackIIb1_31_111 winBackIIb1_31_116) (windowJ winBackIIb1_32_111 winBackIIb1_32_116)) (windowS (windowJ winBackIIb1_33_111 winBackIIb1_33_116) (windowJ winBackIIb1_34_111 winBackIIb1_34_116))) (windowS (windowS (windowJ winBackIIb1_35_111 winBackIIb1_35_116) (windowJ winBackIIb1_36_111 winBackIIb1_36_116)) (windowS (windowJ winBackIIb1_37_111 winBackIIb1_37_116) (windowS (windowJ winBackIIb1_38_111 winBackIIb1_38_116) (windowJ winBackIIb1_39_111 winBackIIb1_39_116)))))))
private theorem leafBackIIb1_101 : Branch 7 111 7 4990 117 101 104 :=
  leaf (z:=18140) (d:=150) (g:=3972) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb1_105 : Branch 7 111 7 4990 117 105 111 :=
  leaf (z:=18140) (d:=110) (g:=4172) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb1_112 : Branch 7 111 7 4990 117 112 117 :=
  leaf (z:=18140) (d:=40) (g:=4522) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIb1 : Cover 7 39 7 111 117 0 := cover wBackIIb1 (join leafBackIIb1_101 (join leafBackIIb1_105 leafBackIIb1_112))
private theorem winBackIIb2_7_118 : Window 7 7 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_7_118
private theorem winBackIIb2_7_123 : Window 7 7 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_7_123
private theorem winBackIIb2_7_128 : Window 7 7 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_7_128
private theorem winBackIIb2_8_118 : Window 8 8 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_8_118
private theorem winBackIIb2_8_123 : Window 8 8 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_8_123
private theorem winBackIIb2_8_128 : Window 8 8 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_8_128
private theorem winBackIIb2_9_118 : Window 9 9 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_9_118
private theorem winBackIIb2_9_123 : Window 9 9 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_9_123
private theorem winBackIIb2_9_128 : Window 9 9 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_9_128
private theorem winBackIIb2_10_118 : Window 10 10 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_10_118
private theorem winBackIIb2_10_123 : Window 10 10 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_10_123
private theorem winBackIIb2_10_128 : Window 10 10 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_10_128
private theorem winBackIIb2_11_118 : Window 11 11 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_11_118
private theorem winBackIIb2_11_123 : Window 11 11 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_11_123
private theorem winBackIIb2_11_128 : Window 11 11 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_11_128
private theorem winBackIIb2_12_118 : Window 12 12 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_12_118
private theorem winBackIIb2_12_123 : Window 12 12 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_12_123
private theorem winBackIIb2_12_128 : Window 12 12 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_12_128
private theorem winBackIIb2_13_118 : Window 13 13 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_13_118
private theorem winBackIIb2_13_123 : Window 13 13 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_13_123
private theorem winBackIIb2_13_128 : Window 13 13 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_13_128
private theorem winBackIIb2_14_118 : Window 14 14 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_14_118
private theorem winBackIIb2_14_123 : Window 14 14 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_14_123
private theorem winBackIIb2_14_128 : Window 14 14 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_14_128
private theorem winBackIIb2_15_118 : Window 15 15 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_15_118
private theorem winBackIIb2_15_123 : Window 15 15 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_15_123
private theorem winBackIIb2_15_128 : Window 15 15 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_15_128
private theorem winBackIIb2_16_118 : Window 16 16 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_16_118
private theorem winBackIIb2_16_123 : Window 16 16 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_16_123
private theorem winBackIIb2_16_128 : Window 16 16 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_16_128
private theorem winBackIIb2_17_118 : Window 17 17 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_17_118
private theorem winBackIIb2_17_123 : Window 17 17 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_17_123
private theorem winBackIIb2_17_128 : Window 17 17 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_17_128
private theorem winBackIIb2_18_118 : Window 18 18 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_18_118
private theorem winBackIIb2_18_123 : Window 18 18 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_18_123
private theorem winBackIIb2_18_128 : Window 18 18 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_18_128
private theorem winBackIIb2_19_118 : Window 19 19 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_19_118
private theorem winBackIIb2_19_123 : Window 19 19 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_19_123
private theorem winBackIIb2_19_128 : Window 19 19 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_19_128
private theorem winBackIIb2_20_118 : Window 20 20 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_20_118
private theorem winBackIIb2_20_123 : Window 20 20 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_20_123
private theorem winBackIIb2_20_128 : Window 20 20 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_20_128
private theorem winBackIIb2_21_118 : Window 21 21 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_21_118
private theorem winBackIIb2_21_123 : Window 21 21 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_21_123
private theorem winBackIIb2_21_128 : Window 21 21 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_21_128
private theorem winBackIIb2_22_118 : Window 22 22 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_22_118
private theorem winBackIIb2_22_123 : Window 22 22 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_22_123
private theorem winBackIIb2_22_128 : Window 22 22 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_22_128
private theorem winBackIIb2_23_118 : Window 23 23 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_23_118
private theorem winBackIIb2_23_123 : Window 23 23 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_23_123
private theorem winBackIIb2_23_128 : Window 23 23 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_23_128
private theorem winBackIIb2_24_118 : Window 24 24 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_24_118
private theorem winBackIIb2_24_123 : Window 24 24 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_24_123
private theorem winBackIIb2_24_128 : Window 24 24 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_24_128
private theorem winBackIIb2_25_118 : Window 25 25 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_25_118
private theorem winBackIIb2_25_123 : Window 25 25 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_25_123
private theorem winBackIIb2_25_128 : Window 25 25 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_25_128
private theorem winBackIIb2_26_118 : Window 26 26 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_26_118
private theorem winBackIIb2_26_123 : Window 26 26 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_26_123
private theorem winBackIIb2_26_128 : Window 26 26 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_26_128
private theorem winBackIIb2_27_118 : Window 27 27 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_27_118
private theorem winBackIIb2_27_123 : Window 27 27 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_27_123
private theorem winBackIIb2_27_128 : Window 27 27 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_27_128
private theorem winBackIIb2_28_118 : Window 28 28 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_28_118
private theorem winBackIIb2_28_123 : Window 28 28 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_28_123
private theorem winBackIIb2_28_128 : Window 28 28 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_28_128
private theorem winBackIIb2_29_118 : Window 29 29 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_29_118
private theorem winBackIIb2_29_123 : Window 29 29 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_29_123
private theorem winBackIIb2_29_128 : Window 29 29 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_29_128
private theorem winBackIIb2_30_118 : Window 30 30 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_30_118
private theorem winBackIIb2_30_123 : Window 30 30 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_30_123
private theorem winBackIIb2_30_128 : Window 30 30 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_30_128
private theorem winBackIIb2_31_118 : Window 31 31 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_31_118
private theorem winBackIIb2_31_123 : Window 31 31 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_31_123
private theorem winBackIIb2_31_128 : Window 31 31 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_31_128
private theorem winBackIIb2_32_118 : Window 32 32 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_32_118
private theorem winBackIIb2_32_123 : Window 32 32 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_32_123
private theorem winBackIIb2_32_128 : Window 32 32 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_32_128
private theorem winBackIIb2_33_118 : Window 33 33 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_33_118
private theorem winBackIIb2_33_123 : Window 33 33 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_33_123
private theorem winBackIIb2_33_128 : Window 33 33 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_33_128
private theorem winBackIIb2_34_118 : Window 34 34 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_34_118
private theorem winBackIIb2_34_123 : Window 34 34 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_34_123
private theorem winBackIIb2_34_128 : Window 34 34 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_34_128
private theorem winBackIIb2_35_118 : Window 35 35 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_35_118
private theorem winBackIIb2_35_123 : Window 35 35 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_35_123
private theorem winBackIIb2_35_128 : Window 35 35 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_35_128
private theorem winBackIIb2_36_118 : Window 36 36 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_36_118
private theorem winBackIIb2_36_123 : Window 36 36 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_36_123
private theorem winBackIIb2_36_128 : Window 36 36 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_36_128
private theorem winBackIIb2_37_118 : Window 37 37 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_37_118
private theorem winBackIIb2_37_123 : Window 37 37 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_37_123
private theorem winBackIIb2_37_128 : Window 37 37 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_37_128
private theorem winBackIIb2_38_118 : Window 38 38 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_38_118
private theorem winBackIIb2_38_123 : Window 38 38 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_38_123
private theorem winBackIIb2_38_128 : Window 38 38 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_38_128
private theorem winBackIIb2_39_118 : Window 39 39 7 118 122 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_39_118
private theorem winBackIIb2_39_123 : Window 39 39 7 123 127 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_39_123
private theorem winBackIIb2_39_128 : Window 39 39 7 128 132 4924 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb2_39_128
private theorem wBackIIb2 : Window 7 39 7 118 132 4924 :=
  (windowS (windowS (windowS (windowS (windowS (windowJ winBackIIb2_7_118 (windowJ winBackIIb2_7_123 winBackIIb2_7_128)) (windowJ winBackIIb2_8_118 (windowJ winBackIIb2_8_123 winBackIIb2_8_128))) (windowS (windowJ winBackIIb2_9_118 (windowJ winBackIIb2_9_123 winBackIIb2_9_128)) (windowJ winBackIIb2_10_118 (windowJ winBackIIb2_10_123 winBackIIb2_10_128)))) (windowS (windowS (windowJ winBackIIb2_11_118 (windowJ winBackIIb2_11_123 winBackIIb2_11_128)) (windowJ winBackIIb2_12_118 (windowJ winBackIIb2_12_123 winBackIIb2_12_128))) (windowS (windowJ winBackIIb2_13_118 (windowJ winBackIIb2_13_123 winBackIIb2_13_128)) (windowJ winBackIIb2_14_118 (windowJ winBackIIb2_14_123 winBackIIb2_14_128))))) (windowS (windowS (windowS (windowJ winBackIIb2_15_118 (windowJ winBackIIb2_15_123 winBackIIb2_15_128)) (windowJ winBackIIb2_16_118 (windowJ winBackIIb2_16_123 winBackIIb2_16_128))) (windowS (windowJ winBackIIb2_17_118 (windowJ winBackIIb2_17_123 winBackIIb2_17_128)) (windowJ winBackIIb2_18_118 (windowJ winBackIIb2_18_123 winBackIIb2_18_128)))) (windowS (windowS (windowJ winBackIIb2_19_118 (windowJ winBackIIb2_19_123 winBackIIb2_19_128)) (windowJ winBackIIb2_20_118 (windowJ winBackIIb2_20_123 winBackIIb2_20_128))) (windowS (windowJ winBackIIb2_21_118 (windowJ winBackIIb2_21_123 winBackIIb2_21_128)) (windowJ winBackIIb2_22_118 (windowJ winBackIIb2_22_123 winBackIIb2_22_128)))))) (windowS (windowS (windowS (windowS (windowJ winBackIIb2_23_118 (windowJ winBackIIb2_23_123 winBackIIb2_23_128)) (windowJ winBackIIb2_24_118 (windowJ winBackIIb2_24_123 winBackIIb2_24_128))) (windowS (windowJ winBackIIb2_25_118 (windowJ winBackIIb2_25_123 winBackIIb2_25_128)) (windowJ winBackIIb2_26_118 (windowJ winBackIIb2_26_123 winBackIIb2_26_128)))) (windowS (windowS (windowJ winBackIIb2_27_118 (windowJ winBackIIb2_27_123 winBackIIb2_27_128)) (windowJ winBackIIb2_28_118 (windowJ winBackIIb2_28_123 winBackIIb2_28_128))) (windowS (windowJ winBackIIb2_29_118 (windowJ winBackIIb2_29_123 winBackIIb2_29_128)) (windowJ winBackIIb2_30_118 (windowJ winBackIIb2_30_123 winBackIIb2_30_128))))) (windowS (windowS (windowS (windowJ winBackIIb2_31_118 (windowJ winBackIIb2_31_123 winBackIIb2_31_128)) (windowJ winBackIIb2_32_118 (windowJ winBackIIb2_32_123 winBackIIb2_32_128))) (windowS (windowJ winBackIIb2_33_118 (windowJ winBackIIb2_33_123 winBackIIb2_33_128)) (windowJ winBackIIb2_34_118 (windowJ winBackIIb2_34_123 winBackIIb2_34_128)))) (windowS (windowS (windowJ winBackIIb2_35_118 (windowJ winBackIIb2_35_123 winBackIIb2_35_128)) (windowJ winBackIIb2_36_118 (windowJ winBackIIb2_36_123 winBackIIb2_36_128))) (windowS (windowJ winBackIIb2_37_118 (windowJ winBackIIb2_37_123 winBackIIb2_37_128)) (windowS (windowJ winBackIIb2_38_118 (windowJ winBackIIb2_38_123 winBackIIb2_38_128)) (windowJ winBackIIb2_39_118 (windowJ winBackIIb2_39_123 winBackIIb2_39_128))))))))
private theorem leafBackIIb2_101 : Branch 7 118 7 4924 132 101 101 :=
  leaf (z:=20417) (d:=300) (g:=3720) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb2_102 : Branch 7 118 7 4924 132 102 104 :=
  leaf (z:=20417) (d:=290) (g:=3770) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb2_105 : Branch 7 118 7 4924 132 105 109 :=
  leaf (z:=20417) (d:=260) (g:=3920) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb2_110 : Branch 7 118 7 4924 132 110 118 :=
  leaf (z:=20417) (d:=210) (g:=4170) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb2_119 : Branch 7 118 7 4924 132 119 129 :=
  leaf (z:=20417) (d:=120) (g:=4620) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb2_130 : Branch 7 118 7 4924 132 130 132 :=
  leaf (z:=20417) (d:=10) (g:=5170) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIb2 : Cover 7 39 7 118 132 0 := cover wBackIIb2 (join (join leafBackIIb2_101 (join leafBackIIb2_102 leafBackIIb2_105)) (join leafBackIIb2_110 (join leafBackIIb2_119 leafBackIIb2_130)))
private theorem winBackIIb3_7_133 : Window 7 7 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_133
private theorem winBackIIb3_7_138 : Window 7 7 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_138
private theorem winBackIIb3_7_143 : Window 7 7 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_143
private theorem winBackIIb3_7_148 : Window 7 7 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_148
private theorem winBackIIb3_7_153 : Window 7 7 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_153
private theorem winBackIIb3_7_158 : Window 7 7 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_7_158
private theorem winBackIIb3_8_133 : Window 8 8 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_133
private theorem winBackIIb3_8_138 : Window 8 8 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_138
private theorem winBackIIb3_8_143 : Window 8 8 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_143
private theorem winBackIIb3_8_148 : Window 8 8 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_148
private theorem winBackIIb3_8_153 : Window 8 8 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_153
private theorem winBackIIb3_8_158 : Window 8 8 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_8_158
private theorem winBackIIb3_9_133 : Window 9 9 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_133
private theorem winBackIIb3_9_138 : Window 9 9 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_138
private theorem winBackIIb3_9_143 : Window 9 9 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_143
private theorem winBackIIb3_9_148 : Window 9 9 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_148
private theorem winBackIIb3_9_153 : Window 9 9 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_153
private theorem winBackIIb3_9_158 : Window 9 9 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_9_158
private theorem winBackIIb3_10_133 : Window 10 10 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_133
private theorem winBackIIb3_10_138 : Window 10 10 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_138
private theorem winBackIIb3_10_143 : Window 10 10 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_143
private theorem winBackIIb3_10_148 : Window 10 10 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_148
private theorem winBackIIb3_10_153 : Window 10 10 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_153
private theorem winBackIIb3_10_158 : Window 10 10 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_10_158
private theorem winBackIIb3_11_133 : Window 11 11 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_133
private theorem winBackIIb3_11_138 : Window 11 11 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_138
private theorem winBackIIb3_11_143 : Window 11 11 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_143
private theorem winBackIIb3_11_148 : Window 11 11 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_148
private theorem winBackIIb3_11_153 : Window 11 11 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_153
private theorem winBackIIb3_11_158 : Window 11 11 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_11_158
private theorem winBackIIb3_12_133 : Window 12 12 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_133
private theorem winBackIIb3_12_138 : Window 12 12 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_138
private theorem winBackIIb3_12_143 : Window 12 12 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_143
private theorem winBackIIb3_12_148 : Window 12 12 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_148
private theorem winBackIIb3_12_153 : Window 12 12 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_153
private theorem winBackIIb3_12_158 : Window 12 12 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_12_158
private theorem winBackIIb3_13_133 : Window 13 13 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_133
private theorem winBackIIb3_13_138 : Window 13 13 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_138
private theorem winBackIIb3_13_143 : Window 13 13 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_143
private theorem winBackIIb3_13_148 : Window 13 13 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_148
private theorem winBackIIb3_13_153 : Window 13 13 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_153
private theorem winBackIIb3_13_158 : Window 13 13 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_13_158
private theorem winBackIIb3_14_133 : Window 14 14 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_133
private theorem winBackIIb3_14_138 : Window 14 14 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_138
private theorem winBackIIb3_14_143 : Window 14 14 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_143
private theorem winBackIIb3_14_148 : Window 14 14 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_148
private theorem winBackIIb3_14_153 : Window 14 14 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_153
private theorem winBackIIb3_14_158 : Window 14 14 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_14_158
private theorem winBackIIb3_15_133 : Window 15 15 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_133
private theorem winBackIIb3_15_138 : Window 15 15 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_138
private theorem winBackIIb3_15_143 : Window 15 15 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_143
private theorem winBackIIb3_15_148 : Window 15 15 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_148
private theorem winBackIIb3_15_153 : Window 15 15 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_153
private theorem winBackIIb3_15_158 : Window 15 15 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_15_158
private theorem winBackIIb3_16_133 : Window 16 16 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_133
private theorem winBackIIb3_16_138 : Window 16 16 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_138
private theorem winBackIIb3_16_143 : Window 16 16 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_143
private theorem winBackIIb3_16_148 : Window 16 16 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_148
private theorem winBackIIb3_16_153 : Window 16 16 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_153
private theorem winBackIIb3_16_158 : Window 16 16 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_16_158
private theorem winBackIIb3_17_133 : Window 17 17 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_133
private theorem winBackIIb3_17_138 : Window 17 17 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_138
private theorem winBackIIb3_17_143 : Window 17 17 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_143
private theorem winBackIIb3_17_148 : Window 17 17 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_148
private theorem winBackIIb3_17_153 : Window 17 17 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_153
private theorem winBackIIb3_17_158 : Window 17 17 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_17_158
private theorem winBackIIb3_18_133 : Window 18 18 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_133
private theorem winBackIIb3_18_138 : Window 18 18 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_138
private theorem winBackIIb3_18_143 : Window 18 18 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_143
private theorem winBackIIb3_18_148 : Window 18 18 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_148
private theorem winBackIIb3_18_153 : Window 18 18 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_153
private theorem winBackIIb3_18_158 : Window 18 18 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_18_158
private theorem winBackIIb3_19_133 : Window 19 19 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_133
private theorem winBackIIb3_19_138 : Window 19 19 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_138
private theorem winBackIIb3_19_143 : Window 19 19 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_143
private theorem winBackIIb3_19_148 : Window 19 19 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_148
private theorem winBackIIb3_19_153 : Window 19 19 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_153
private theorem winBackIIb3_19_158 : Window 19 19 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_19_158
private theorem winBackIIb3_20_133 : Window 20 20 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_133
private theorem winBackIIb3_20_138 : Window 20 20 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_138
private theorem winBackIIb3_20_143 : Window 20 20 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_143
private theorem winBackIIb3_20_148 : Window 20 20 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_148
private theorem winBackIIb3_20_153 : Window 20 20 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_153
private theorem winBackIIb3_20_158 : Window 20 20 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_20_158
private theorem winBackIIb3_21_133 : Window 21 21 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_133
private theorem winBackIIb3_21_138 : Window 21 21 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_138
private theorem winBackIIb3_21_143 : Window 21 21 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_143
private theorem winBackIIb3_21_148 : Window 21 21 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_148
private theorem winBackIIb3_21_153 : Window 21 21 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_153
private theorem winBackIIb3_21_158 : Window 21 21 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_21_158
private theorem winBackIIb3_22_133 : Window 22 22 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_133
private theorem winBackIIb3_22_138 : Window 22 22 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_138
private theorem winBackIIb3_22_143 : Window 22 22 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_143
private theorem winBackIIb3_22_148 : Window 22 22 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_148
private theorem winBackIIb3_22_153 : Window 22 22 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_153
private theorem winBackIIb3_22_158 : Window 22 22 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_22_158
private theorem winBackIIb3_23_133 : Window 23 23 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_133
private theorem winBackIIb3_23_138 : Window 23 23 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_138
private theorem winBackIIb3_23_143 : Window 23 23 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_143
private theorem winBackIIb3_23_148 : Window 23 23 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_148
private theorem winBackIIb3_23_153 : Window 23 23 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_153
private theorem winBackIIb3_23_158 : Window 23 23 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_23_158
private theorem winBackIIb3_24_133 : Window 24 24 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_133
private theorem winBackIIb3_24_138 : Window 24 24 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_138
private theorem winBackIIb3_24_143 : Window 24 24 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_143
private theorem winBackIIb3_24_148 : Window 24 24 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_148
private theorem winBackIIb3_24_153 : Window 24 24 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_153
private theorem winBackIIb3_24_158 : Window 24 24 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_24_158
private theorem winBackIIb3_25_133 : Window 25 25 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_133
private theorem winBackIIb3_25_138 : Window 25 25 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_138
private theorem winBackIIb3_25_143 : Window 25 25 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_143
private theorem winBackIIb3_25_148 : Window 25 25 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_148
private theorem winBackIIb3_25_153 : Window 25 25 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_153
private theorem winBackIIb3_25_158 : Window 25 25 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_25_158
private theorem winBackIIb3_26_133 : Window 26 26 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_133
private theorem winBackIIb3_26_138 : Window 26 26 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_138
private theorem winBackIIb3_26_143 : Window 26 26 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_143
private theorem winBackIIb3_26_148 : Window 26 26 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_148
private theorem winBackIIb3_26_153 : Window 26 26 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_153
private theorem winBackIIb3_26_158 : Window 26 26 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_26_158
private theorem winBackIIb3_27_133 : Window 27 27 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_133
private theorem winBackIIb3_27_138 : Window 27 27 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_138
private theorem winBackIIb3_27_143 : Window 27 27 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_143
private theorem winBackIIb3_27_148 : Window 27 27 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_148
private theorem winBackIIb3_27_153 : Window 27 27 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_153
private theorem winBackIIb3_27_158 : Window 27 27 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_27_158
private theorem winBackIIb3_28_133 : Window 28 28 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_133
private theorem winBackIIb3_28_138 : Window 28 28 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_138
private theorem winBackIIb3_28_143 : Window 28 28 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_143
private theorem winBackIIb3_28_148 : Window 28 28 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_148
private theorem winBackIIb3_28_153 : Window 28 28 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_153
private theorem winBackIIb3_28_158 : Window 28 28 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_28_158
private theorem winBackIIb3_29_133 : Window 29 29 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_133
private theorem winBackIIb3_29_138 : Window 29 29 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_138
private theorem winBackIIb3_29_143 : Window 29 29 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_143
private theorem winBackIIb3_29_148 : Window 29 29 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_148
private theorem winBackIIb3_29_153 : Window 29 29 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_153
private theorem winBackIIb3_29_158 : Window 29 29 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_29_158
private theorem winBackIIb3_30_133 : Window 30 30 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_133
private theorem winBackIIb3_30_138 : Window 30 30 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_138
private theorem winBackIIb3_30_143 : Window 30 30 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_143
private theorem winBackIIb3_30_148 : Window 30 30 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_148
private theorem winBackIIb3_30_153 : Window 30 30 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_153
private theorem winBackIIb3_30_158 : Window 30 30 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_30_158
private theorem winBackIIb3_31_133 : Window 31 31 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_133
private theorem winBackIIb3_31_138 : Window 31 31 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_138
private theorem winBackIIb3_31_143 : Window 31 31 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_143
private theorem winBackIIb3_31_148 : Window 31 31 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_148
private theorem winBackIIb3_31_153 : Window 31 31 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_153
private theorem winBackIIb3_31_158 : Window 31 31 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_31_158
private theorem winBackIIb3_32_133 : Window 32 32 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_133
private theorem winBackIIb3_32_138 : Window 32 32 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_138
private theorem winBackIIb3_32_143 : Window 32 32 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_143
private theorem winBackIIb3_32_148 : Window 32 32 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_148
private theorem winBackIIb3_32_153 : Window 32 32 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_153
private theorem winBackIIb3_32_158 : Window 32 32 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_32_158
private theorem winBackIIb3_33_133 : Window 33 33 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_133
private theorem winBackIIb3_33_138 : Window 33 33 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_138
private theorem winBackIIb3_33_143 : Window 33 33 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_143
private theorem winBackIIb3_33_148 : Window 33 33 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_148
private theorem winBackIIb3_33_153 : Window 33 33 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_153
private theorem winBackIIb3_33_158 : Window 33 33 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_33_158
private theorem winBackIIb3_34_133 : Window 34 34 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_133
private theorem winBackIIb3_34_138 : Window 34 34 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_138
private theorem winBackIIb3_34_143 : Window 34 34 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_143
private theorem winBackIIb3_34_148 : Window 34 34 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_148
private theorem winBackIIb3_34_153 : Window 34 34 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_153
private theorem winBackIIb3_34_158 : Window 34 34 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_34_158
private theorem winBackIIb3_35_133 : Window 35 35 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_133
private theorem winBackIIb3_35_138 : Window 35 35 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_138
private theorem winBackIIb3_35_143 : Window 35 35 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_143
private theorem winBackIIb3_35_148 : Window 35 35 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_148
private theorem winBackIIb3_35_153 : Window 35 35 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_153
private theorem winBackIIb3_35_158 : Window 35 35 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_35_158
private theorem winBackIIb3_36_133 : Window 36 36 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_133
private theorem winBackIIb3_36_138 : Window 36 36 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_138
private theorem winBackIIb3_36_143 : Window 36 36 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_143
private theorem winBackIIb3_36_148 : Window 36 36 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_148
private theorem winBackIIb3_36_153 : Window 36 36 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_153
private theorem winBackIIb3_36_158 : Window 36 36 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_36_158
private theorem winBackIIb3_37_133 : Window 37 37 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_133
private theorem winBackIIb3_37_138 : Window 37 37 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_138
private theorem winBackIIb3_37_143 : Window 37 37 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_143
private theorem winBackIIb3_37_148 : Window 37 37 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_148
private theorem winBackIIb3_37_153 : Window 37 37 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_153
private theorem winBackIIb3_37_158 : Window 37 37 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_37_158
private theorem winBackIIb3_38_133 : Window 38 38 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_133
private theorem winBackIIb3_38_138 : Window 38 38 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_138
private theorem winBackIIb3_38_143 : Window 38 38 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_143
private theorem winBackIIb3_38_148 : Window 38 38 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_148
private theorem winBackIIb3_38_153 : Window 38 38 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_153
private theorem winBackIIb3_38_158 : Window 38 38 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_38_158
private theorem winBackIIb3_39_133 : Window 39 39 7 133 137 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_133
private theorem winBackIIb3_39_138 : Window 39 39 7 138 142 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_138
private theorem winBackIIb3_39_143 : Window 39 39 7 143 147 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_143
private theorem winBackIIb3_39_148 : Window 39 39 7 148 152 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_148
private theorem winBackIIb3_39_153 : Window 39 39 7 153 157 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_153
private theorem winBackIIb3_39_158 : Window 39 39 7 158 162 4789 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb3_39_158
private theorem wBackIIb3 : Window 7 39 7 133 162 4789 :=
  (windowS (windowS (windowS (windowS (windowS (windowJ (windowJ winBackIIb3_7_133 (windowJ winBackIIb3_7_138 winBackIIb3_7_143)) (windowJ winBackIIb3_7_148 (windowJ winBackIIb3_7_153 winBackIIb3_7_158))) (windowJ (windowJ winBackIIb3_8_133 (windowJ winBackIIb3_8_138 winBackIIb3_8_143)) (windowJ winBackIIb3_8_148 (windowJ winBackIIb3_8_153 winBackIIb3_8_158)))) (windowS (windowJ (windowJ winBackIIb3_9_133 (windowJ winBackIIb3_9_138 winBackIIb3_9_143)) (windowJ winBackIIb3_9_148 (windowJ winBackIIb3_9_153 winBackIIb3_9_158))) (windowJ (windowJ winBackIIb3_10_133 (windowJ winBackIIb3_10_138 winBackIIb3_10_143)) (windowJ winBackIIb3_10_148 (windowJ winBackIIb3_10_153 winBackIIb3_10_158))))) (windowS (windowS (windowJ (windowJ winBackIIb3_11_133 (windowJ winBackIIb3_11_138 winBackIIb3_11_143)) (windowJ winBackIIb3_11_148 (windowJ winBackIIb3_11_153 winBackIIb3_11_158))) (windowJ (windowJ winBackIIb3_12_133 (windowJ winBackIIb3_12_138 winBackIIb3_12_143)) (windowJ winBackIIb3_12_148 (windowJ winBackIIb3_12_153 winBackIIb3_12_158)))) (windowS (windowJ (windowJ winBackIIb3_13_133 (windowJ winBackIIb3_13_138 winBackIIb3_13_143)) (windowJ winBackIIb3_13_148 (windowJ winBackIIb3_13_153 winBackIIb3_13_158))) (windowJ (windowJ winBackIIb3_14_133 (windowJ winBackIIb3_14_138 winBackIIb3_14_143)) (windowJ winBackIIb3_14_148 (windowJ winBackIIb3_14_153 winBackIIb3_14_158)))))) (windowS (windowS (windowS (windowJ (windowJ winBackIIb3_15_133 (windowJ winBackIIb3_15_138 winBackIIb3_15_143)) (windowJ winBackIIb3_15_148 (windowJ winBackIIb3_15_153 winBackIIb3_15_158))) (windowJ (windowJ winBackIIb3_16_133 (windowJ winBackIIb3_16_138 winBackIIb3_16_143)) (windowJ winBackIIb3_16_148 (windowJ winBackIIb3_16_153 winBackIIb3_16_158)))) (windowS (windowJ (windowJ winBackIIb3_17_133 (windowJ winBackIIb3_17_138 winBackIIb3_17_143)) (windowJ winBackIIb3_17_148 (windowJ winBackIIb3_17_153 winBackIIb3_17_158))) (windowJ (windowJ winBackIIb3_18_133 (windowJ winBackIIb3_18_138 winBackIIb3_18_143)) (windowJ winBackIIb3_18_148 (windowJ winBackIIb3_18_153 winBackIIb3_18_158))))) (windowS (windowS (windowJ (windowJ winBackIIb3_19_133 (windowJ winBackIIb3_19_138 winBackIIb3_19_143)) (windowJ winBackIIb3_19_148 (windowJ winBackIIb3_19_153 winBackIIb3_19_158))) (windowJ (windowJ winBackIIb3_20_133 (windowJ winBackIIb3_20_138 winBackIIb3_20_143)) (windowJ winBackIIb3_20_148 (windowJ winBackIIb3_20_153 winBackIIb3_20_158)))) (windowS (windowJ (windowJ winBackIIb3_21_133 (windowJ winBackIIb3_21_138 winBackIIb3_21_143)) (windowJ winBackIIb3_21_148 (windowJ winBackIIb3_21_153 winBackIIb3_21_158))) (windowJ (windowJ winBackIIb3_22_133 (windowJ winBackIIb3_22_138 winBackIIb3_22_143)) (windowJ winBackIIb3_22_148 (windowJ winBackIIb3_22_153 winBackIIb3_22_158))))))) (windowS (windowS (windowS (windowS (windowJ (windowJ winBackIIb3_23_133 (windowJ winBackIIb3_23_138 winBackIIb3_23_143)) (windowJ winBackIIb3_23_148 (windowJ winBackIIb3_23_153 winBackIIb3_23_158))) (windowJ (windowJ winBackIIb3_24_133 (windowJ winBackIIb3_24_138 winBackIIb3_24_143)) (windowJ winBackIIb3_24_148 (windowJ winBackIIb3_24_153 winBackIIb3_24_158)))) (windowS (windowJ (windowJ winBackIIb3_25_133 (windowJ winBackIIb3_25_138 winBackIIb3_25_143)) (windowJ winBackIIb3_25_148 (windowJ winBackIIb3_25_153 winBackIIb3_25_158))) (windowJ (windowJ winBackIIb3_26_133 (windowJ winBackIIb3_26_138 winBackIIb3_26_143)) (windowJ winBackIIb3_26_148 (windowJ winBackIIb3_26_153 winBackIIb3_26_158))))) (windowS (windowS (windowJ (windowJ winBackIIb3_27_133 (windowJ winBackIIb3_27_138 winBackIIb3_27_143)) (windowJ winBackIIb3_27_148 (windowJ winBackIIb3_27_153 winBackIIb3_27_158))) (windowJ (windowJ winBackIIb3_28_133 (windowJ winBackIIb3_28_138 winBackIIb3_28_143)) (windowJ winBackIIb3_28_148 (windowJ winBackIIb3_28_153 winBackIIb3_28_158)))) (windowS (windowJ (windowJ winBackIIb3_29_133 (windowJ winBackIIb3_29_138 winBackIIb3_29_143)) (windowJ winBackIIb3_29_148 (windowJ winBackIIb3_29_153 winBackIIb3_29_158))) (windowJ (windowJ winBackIIb3_30_133 (windowJ winBackIIb3_30_138 winBackIIb3_30_143)) (windowJ winBackIIb3_30_148 (windowJ winBackIIb3_30_153 winBackIIb3_30_158)))))) (windowS (windowS (windowS (windowJ (windowJ winBackIIb3_31_133 (windowJ winBackIIb3_31_138 winBackIIb3_31_143)) (windowJ winBackIIb3_31_148 (windowJ winBackIIb3_31_153 winBackIIb3_31_158))) (windowJ (windowJ winBackIIb3_32_133 (windowJ winBackIIb3_32_138 winBackIIb3_32_143)) (windowJ winBackIIb3_32_148 (windowJ winBackIIb3_32_153 winBackIIb3_32_158)))) (windowS (windowJ (windowJ winBackIIb3_33_133 (windowJ winBackIIb3_33_138 winBackIIb3_33_143)) (windowJ winBackIIb3_33_148 (windowJ winBackIIb3_33_153 winBackIIb3_33_158))) (windowJ (windowJ winBackIIb3_34_133 (windowJ winBackIIb3_34_138 winBackIIb3_34_143)) (windowJ winBackIIb3_34_148 (windowJ winBackIIb3_34_153 winBackIIb3_34_158))))) (windowS (windowS (windowJ (windowJ winBackIIb3_35_133 (windowJ winBackIIb3_35_138 winBackIIb3_35_143)) (windowJ winBackIIb3_35_148 (windowJ winBackIIb3_35_153 winBackIIb3_35_158))) (windowJ (windowJ winBackIIb3_36_133 (windowJ winBackIIb3_36_138 winBackIIb3_36_143)) (windowJ winBackIIb3_36_148 (windowJ winBackIIb3_36_153 winBackIIb3_36_158)))) (windowS (windowJ (windowJ winBackIIb3_37_133 (windowJ winBackIIb3_37_138 winBackIIb3_37_143)) (windowJ winBackIIb3_37_148 (windowJ winBackIIb3_37_153 winBackIIb3_37_158))) (windowS (windowJ (windowJ winBackIIb3_38_133 (windowJ winBackIIb3_38_138 winBackIIb3_38_143)) (windowJ winBackIIb3_38_148 (windowJ winBackIIb3_38_153 winBackIIb3_38_158))) (windowJ (windowJ winBackIIb3_39_133 (windowJ winBackIIb3_39_138 winBackIIb3_39_143)) (windowJ winBackIIb3_39_148 (windowJ winBackIIb3_39_153 winBackIIb3_39_158)))))))))
private theorem leafBackIIb3_101 : Branch 7 133 7 4789 162 101 103 :=
  leaf (z:=26354) (d:=600) (g:=3420) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_104 : Branch 7 133 7 4789 162 104 110 :=
  leaf (z:=26354) (d:=570) (g:=3570) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_111 : Branch 7 133 7 4789 162 111 121 :=
  leaf (z:=26354) (d:=500) (g:=3920) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_122 : Branch 7 133 7 4789 162 122 135 :=
  leaf (z:=26354) (d:=390) (g:=4470) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_136 : Branch 7 133 7 4789 162 136 148 :=
  leaf (z:=26354) (d:=250) (g:=5170) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_149 : Branch 7 133 7 4789 162 149 157 :=
  leaf (z:=26354) (d:=120) (g:=5820) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb3_158 : Branch 7 133 7 4789 162 158 162 :=
  leaf (z:=26354) (d:=30) (g:=6270) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIb3 : Cover 7 39 7 133 162 0 := cover wBackIIb3 (join (join leafBackIIb3_101 (join leafBackIIb3_104 leafBackIIb3_111)) (join (join leafBackIIb3_122 leafBackIIb3_136) (join leafBackIIb3_149 leafBackIIb3_158)))
private theorem winBackIIb4_7_163 : Window 7 7 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_7_163
private theorem winBackIIb4_7_168 : Window 7 7 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_7_168
private theorem winBackIIb4_7_173 : Window 7 7 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_7_173
private theorem winBackIIb4_7_178 : Window 7 7 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_7_178
private theorem winBackIIb4_8_163 : Window 8 8 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_8_163
private theorem winBackIIb4_8_168 : Window 8 8 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_8_168
private theorem winBackIIb4_8_173 : Window 8 8 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_8_173
private theorem winBackIIb4_8_178 : Window 8 8 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_8_178
private theorem winBackIIb4_9_163 : Window 9 9 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_9_163
private theorem winBackIIb4_9_168 : Window 9 9 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_9_168
private theorem winBackIIb4_9_173 : Window 9 9 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_9_173
private theorem winBackIIb4_9_178 : Window 9 9 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_9_178
private theorem winBackIIb4_10_163 : Window 10 10 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_10_163
private theorem winBackIIb4_10_168 : Window 10 10 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_10_168
private theorem winBackIIb4_10_173 : Window 10 10 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_10_173
private theorem winBackIIb4_10_178 : Window 10 10 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_10_178
private theorem winBackIIb4_11_163 : Window 11 11 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_11_163
private theorem winBackIIb4_11_168 : Window 11 11 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_11_168
private theorem winBackIIb4_11_173 : Window 11 11 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_11_173
private theorem winBackIIb4_11_178 : Window 11 11 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_11_178
private theorem winBackIIb4_12_163 : Window 12 12 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_12_163
private theorem winBackIIb4_12_168 : Window 12 12 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_12_168
private theorem winBackIIb4_12_173 : Window 12 12 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_12_173
private theorem winBackIIb4_12_178 : Window 12 12 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_12_178
private theorem winBackIIb4_13_163 : Window 13 13 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_13_163
private theorem winBackIIb4_13_168 : Window 13 13 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_13_168
private theorem winBackIIb4_13_173 : Window 13 13 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_13_173
private theorem winBackIIb4_13_178 : Window 13 13 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_13_178
private theorem winBackIIb4_14_163 : Window 14 14 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_14_163
private theorem winBackIIb4_14_168 : Window 14 14 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_14_168
private theorem winBackIIb4_14_173 : Window 14 14 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_14_173
private theorem winBackIIb4_14_178 : Window 14 14 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_14_178
private theorem winBackIIb4_15_163 : Window 15 15 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_15_163
private theorem winBackIIb4_15_168 : Window 15 15 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_15_168
private theorem winBackIIb4_15_173 : Window 15 15 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_15_173
private theorem winBackIIb4_15_178 : Window 15 15 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_15_178
private theorem winBackIIb4_16_163 : Window 16 16 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_16_163
private theorem winBackIIb4_16_168 : Window 16 16 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_16_168
private theorem winBackIIb4_16_173 : Window 16 16 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_16_173
private theorem winBackIIb4_16_178 : Window 16 16 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_16_178
private theorem winBackIIb4_17_163 : Window 17 17 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_17_163
private theorem winBackIIb4_17_168 : Window 17 17 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_17_168
private theorem winBackIIb4_17_173 : Window 17 17 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_17_173
private theorem winBackIIb4_17_178 : Window 17 17 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_17_178
private theorem winBackIIb4_18_163 : Window 18 18 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_18_163
private theorem winBackIIb4_18_168 : Window 18 18 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_18_168
private theorem winBackIIb4_18_173 : Window 18 18 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_18_173
private theorem winBackIIb4_18_178 : Window 18 18 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_18_178
private theorem winBackIIb4_19_163 : Window 19 19 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_19_163
private theorem winBackIIb4_19_168 : Window 19 19 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_19_168
private theorem winBackIIb4_19_173 : Window 19 19 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_19_173
private theorem winBackIIb4_19_178 : Window 19 19 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_19_178
private theorem winBackIIb4_20_163 : Window 20 20 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_20_163
private theorem winBackIIb4_20_168 : Window 20 20 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_20_168
private theorem winBackIIb4_20_173 : Window 20 20 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_20_173
private theorem winBackIIb4_20_178 : Window 20 20 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_20_178
private theorem winBackIIb4_21_163 : Window 21 21 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_21_163
private theorem winBackIIb4_21_168 : Window 21 21 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_21_168
private theorem winBackIIb4_21_173 : Window 21 21 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_21_173
private theorem winBackIIb4_21_178 : Window 21 21 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_21_178
private theorem winBackIIb4_22_163 : Window 22 22 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_22_163
private theorem winBackIIb4_22_168 : Window 22 22 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_22_168
private theorem winBackIIb4_22_173 : Window 22 22 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_22_173
private theorem winBackIIb4_22_178 : Window 22 22 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_22_178
private theorem winBackIIb4_23_163 : Window 23 23 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_23_163
private theorem winBackIIb4_23_168 : Window 23 23 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_23_168
private theorem winBackIIb4_23_173 : Window 23 23 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_23_173
private theorem winBackIIb4_23_178 : Window 23 23 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_23_178
private theorem winBackIIb4_24_163 : Window 24 24 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_24_163
private theorem winBackIIb4_24_168 : Window 24 24 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_24_168
private theorem winBackIIb4_24_173 : Window 24 24 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_24_173
private theorem winBackIIb4_24_178 : Window 24 24 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_24_178
private theorem winBackIIb4_25_163 : Window 25 25 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_25_163
private theorem winBackIIb4_25_168 : Window 25 25 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_25_168
private theorem winBackIIb4_25_173 : Window 25 25 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_25_173
private theorem winBackIIb4_25_178 : Window 25 25 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_25_178
private theorem winBackIIb4_26_163 : Window 26 26 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_26_163
private theorem winBackIIb4_26_168 : Window 26 26 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_26_168
private theorem winBackIIb4_26_173 : Window 26 26 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_26_173
private theorem winBackIIb4_26_178 : Window 26 26 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_26_178
private theorem winBackIIb4_27_163 : Window 27 27 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_27_163
private theorem winBackIIb4_27_168 : Window 27 27 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_27_168
private theorem winBackIIb4_27_173 : Window 27 27 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_27_173
private theorem winBackIIb4_27_178 : Window 27 27 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_27_178
private theorem winBackIIb4_28_163 : Window 28 28 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_28_163
private theorem winBackIIb4_28_168 : Window 28 28 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_28_168
private theorem winBackIIb4_28_173 : Window 28 28 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_28_173
private theorem winBackIIb4_28_178 : Window 28 28 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_28_178
private theorem winBackIIb4_29_163 : Window 29 29 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_29_163
private theorem winBackIIb4_29_168 : Window 29 29 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_29_168
private theorem winBackIIb4_29_173 : Window 29 29 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_29_173
private theorem winBackIIb4_29_178 : Window 29 29 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_29_178
private theorem winBackIIb4_30_163 : Window 30 30 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_30_163
private theorem winBackIIb4_30_168 : Window 30 30 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_30_168
private theorem winBackIIb4_30_173 : Window 30 30 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_30_173
private theorem winBackIIb4_30_178 : Window 30 30 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_30_178
private theorem winBackIIb4_31_163 : Window 31 31 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_31_163
private theorem winBackIIb4_31_168 : Window 31 31 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_31_168
private theorem winBackIIb4_31_173 : Window 31 31 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_31_173
private theorem winBackIIb4_31_178 : Window 31 31 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_31_178
private theorem winBackIIb4_32_163 : Window 32 32 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_32_163
private theorem winBackIIb4_32_168 : Window 32 32 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_32_168
private theorem winBackIIb4_32_173 : Window 32 32 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_32_173
private theorem winBackIIb4_32_178 : Window 32 32 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_32_178
private theorem winBackIIb4_33_163 : Window 33 33 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_33_163
private theorem winBackIIb4_33_168 : Window 33 33 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_33_168
private theorem winBackIIb4_33_173 : Window 33 33 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_33_173
private theorem winBackIIb4_33_178 : Window 33 33 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_33_178
private theorem winBackIIb4_34_163 : Window 34 34 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_34_163
private theorem winBackIIb4_34_168 : Window 34 34 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_34_168
private theorem winBackIIb4_34_173 : Window 34 34 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_34_173
private theorem winBackIIb4_34_178 : Window 34 34 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_34_178
private theorem winBackIIb4_35_163 : Window 35 35 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_35_163
private theorem winBackIIb4_35_168 : Window 35 35 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_35_168
private theorem winBackIIb4_35_173 : Window 35 35 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_35_173
private theorem winBackIIb4_35_178 : Window 35 35 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_35_178
private theorem winBackIIb4_36_163 : Window 36 36 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_36_163
private theorem winBackIIb4_36_168 : Window 36 36 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_36_168
private theorem winBackIIb4_36_173 : Window 36 36 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_36_173
private theorem winBackIIb4_36_178 : Window 36 36 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_36_178
private theorem winBackIIb4_37_163 : Window 37 37 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_37_163
private theorem winBackIIb4_37_168 : Window 37 37 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_37_168
private theorem winBackIIb4_37_173 : Window 37 37 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_37_173
private theorem winBackIIb4_37_178 : Window 37 37 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_37_178
private theorem winBackIIb4_38_163 : Window 38 38 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_38_163
private theorem winBackIIb4_38_168 : Window 38 38 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_38_168
private theorem winBackIIb4_38_173 : Window 38 38 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_38_173
private theorem winBackIIb4_38_178 : Window 38 38 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_38_178
private theorem winBackIIb4_39_163 : Window 39 39 7 163 167 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_39_163
private theorem winBackIIb4_39_168 : Window 39 39 7 168 172 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_39_168
private theorem winBackIIb4_39_173 : Window 39 39 7 173 177 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_39_173
private theorem winBackIIb4_39_178 : Window 39 39 7 178 181 4515 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) Calc.Quick.checkBackIIb4_39_178
private theorem wBackIIb4 : Window 7 39 7 163 181 4515 :=
  (windowS (windowS (windowS (windowS (windowS (windowJ (windowJ winBackIIb4_7_163 winBackIIb4_7_168) (windowJ winBackIIb4_7_173 winBackIIb4_7_178)) (windowJ (windowJ winBackIIb4_8_163 winBackIIb4_8_168) (windowJ winBackIIb4_8_173 winBackIIb4_8_178))) (windowS (windowJ (windowJ winBackIIb4_9_163 winBackIIb4_9_168) (windowJ winBackIIb4_9_173 winBackIIb4_9_178)) (windowJ (windowJ winBackIIb4_10_163 winBackIIb4_10_168) (windowJ winBackIIb4_10_173 winBackIIb4_10_178)))) (windowS (windowS (windowJ (windowJ winBackIIb4_11_163 winBackIIb4_11_168) (windowJ winBackIIb4_11_173 winBackIIb4_11_178)) (windowJ (windowJ winBackIIb4_12_163 winBackIIb4_12_168) (windowJ winBackIIb4_12_173 winBackIIb4_12_178))) (windowS (windowJ (windowJ winBackIIb4_13_163 winBackIIb4_13_168) (windowJ winBackIIb4_13_173 winBackIIb4_13_178)) (windowJ (windowJ winBackIIb4_14_163 winBackIIb4_14_168) (windowJ winBackIIb4_14_173 winBackIIb4_14_178))))) (windowS (windowS (windowS (windowJ (windowJ winBackIIb4_15_163 winBackIIb4_15_168) (windowJ winBackIIb4_15_173 winBackIIb4_15_178)) (windowJ (windowJ winBackIIb4_16_163 winBackIIb4_16_168) (windowJ winBackIIb4_16_173 winBackIIb4_16_178))) (windowS (windowJ (windowJ winBackIIb4_17_163 winBackIIb4_17_168) (windowJ winBackIIb4_17_173 winBackIIb4_17_178)) (windowJ (windowJ winBackIIb4_18_163 winBackIIb4_18_168) (windowJ winBackIIb4_18_173 winBackIIb4_18_178)))) (windowS (windowS (windowJ (windowJ winBackIIb4_19_163 winBackIIb4_19_168) (windowJ winBackIIb4_19_173 winBackIIb4_19_178)) (windowJ (windowJ winBackIIb4_20_163 winBackIIb4_20_168) (windowJ winBackIIb4_20_173 winBackIIb4_20_178))) (windowS (windowJ (windowJ winBackIIb4_21_163 winBackIIb4_21_168) (windowJ winBackIIb4_21_173 winBackIIb4_21_178)) (windowJ (windowJ winBackIIb4_22_163 winBackIIb4_22_168) (windowJ winBackIIb4_22_173 winBackIIb4_22_178)))))) (windowS (windowS (windowS (windowS (windowJ (windowJ winBackIIb4_23_163 winBackIIb4_23_168) (windowJ winBackIIb4_23_173 winBackIIb4_23_178)) (windowJ (windowJ winBackIIb4_24_163 winBackIIb4_24_168) (windowJ winBackIIb4_24_173 winBackIIb4_24_178))) (windowS (windowJ (windowJ winBackIIb4_25_163 winBackIIb4_25_168) (windowJ winBackIIb4_25_173 winBackIIb4_25_178)) (windowJ (windowJ winBackIIb4_26_163 winBackIIb4_26_168) (windowJ winBackIIb4_26_173 winBackIIb4_26_178)))) (windowS (windowS (windowJ (windowJ winBackIIb4_27_163 winBackIIb4_27_168) (windowJ winBackIIb4_27_173 winBackIIb4_27_178)) (windowJ (windowJ winBackIIb4_28_163 winBackIIb4_28_168) (windowJ winBackIIb4_28_173 winBackIIb4_28_178))) (windowS (windowJ (windowJ winBackIIb4_29_163 winBackIIb4_29_168) (windowJ winBackIIb4_29_173 winBackIIb4_29_178)) (windowJ (windowJ winBackIIb4_30_163 winBackIIb4_30_168) (windowJ winBackIIb4_30_173 winBackIIb4_30_178))))) (windowS (windowS (windowS (windowJ (windowJ winBackIIb4_31_163 winBackIIb4_31_168) (windowJ winBackIIb4_31_173 winBackIIb4_31_178)) (windowJ (windowJ winBackIIb4_32_163 winBackIIb4_32_168) (windowJ winBackIIb4_32_173 winBackIIb4_32_178))) (windowS (windowJ (windowJ winBackIIb4_33_163 winBackIIb4_33_168) (windowJ winBackIIb4_33_173 winBackIIb4_33_178)) (windowJ (windowJ winBackIIb4_34_163 winBackIIb4_34_168) (windowJ winBackIIb4_34_173 winBackIIb4_34_178)))) (windowS (windowS (windowJ (windowJ winBackIIb4_35_163 winBackIIb4_35_168) (windowJ winBackIIb4_35_173 winBackIIb4_35_178)) (windowJ (windowJ winBackIIb4_36_163 winBackIIb4_36_168) (windowJ winBackIIb4_36_173 winBackIIb4_36_178))) (windowS (windowJ (windowJ winBackIIb4_37_163 winBackIIb4_37_168) (windowJ winBackIIb4_37_173 winBackIIb4_37_178)) (windowS (windowJ (windowJ winBackIIb4_38_163 winBackIIb4_38_168) (windowJ winBackIIb4_38_173 winBackIIb4_38_178)) (windowJ (windowJ winBackIIb4_39_163 winBackIIb4_39_168) (windowJ winBackIIb4_39_173 winBackIIb4_39_178))))))))
private theorem leafBackIIb4_101 : Branch 7 163 7 4515 181 101 118 :=
  leaf (z:=44327) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb4_119 : Branch 7 163 7 4515 181 119 142 :=
  leaf (z:=44327) (d:=610) (g:=4130) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb4_143 : Branch 7 163 7 4515 181 143 163 :=
  leaf (z:=44327) (d:=370) (g:=5330) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb4_164 : Branch 7 163 7 4515 181 164 175 :=
  leaf (z:=44327) (d:=160) (g:=6380) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIb4_176 : Branch 7 163 7 4515 181 176 181 :=
  leaf (z:=44327) (d:=40) (g:=6980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIb4 : Cover 7 39 7 163 181 0 := cover wBackIIb4 (join (join leafBackIIb4_101 leafBackIIb4_119) (join leafBackIIb4_143 (join leafBackIIb4_164 leafBackIIb4_176)))
theorem certifiedBackIIb : Cover 7 39 7 101 181 0 := (merge (merge cBackIIb0 cBackIIb1) (merge cBackIIb2 (merge cBackIIb3 cBackIIb4)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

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
theorem checkBackIIIb0_12_101 : ∀ u : Fin 5, Verify 12 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_12_106 : ∀ u : Fin 5, Verify 12 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_12_111 : ∀ u : Fin 5, Verify 12 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_12_116 : ∀ u : Fin 5, Verify 12 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_12_121 : ∀ u : Fin 5, Verify 12 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_12_126 : ∀ u : Fin 5, Verify 12 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_101 : ∀ u : Fin 5, Verify 13 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_106 : ∀ u : Fin 5, Verify 13 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_111 : ∀ u : Fin 5, Verify 13 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_116 : ∀ u : Fin 5, Verify 13 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_121 : ∀ u : Fin 5, Verify 13 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_13_126 : ∀ u : Fin 5, Verify 13 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_14_101 : ∀ u : Fin 5, Verify 14 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_14_106 : ∀ u : Fin 5, Verify 14 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 106 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_14_111 : ∀ u : Fin 5, Verify 14 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_14_116 : ∀ u : Fin 5, Verify 14 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_14_121 : ∀ u : Fin 5, Verify 14 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_14_126 : ∀ u : Fin 5, Verify 14 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_101 : ∀ u : Fin 5, Verify 15 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_106 : ∀ u : Fin 5, Verify 15 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_111 : ∀ u : Fin 5, Verify 15 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_116 : ∀ u : Fin 5, Verify 15 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_121 : ∀ u : Fin 5, Verify 15 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_15_126 : ∀ u : Fin 5, Verify 15 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_16_101 : ∀ u : Fin 5, Verify 16 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_16_106 : ∀ u : Fin 5, Verify 16 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_16_111 : ∀ u : Fin 5, Verify 16 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_16_116 : ∀ u : Fin 5, Verify 16 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 116 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_16_121 : ∀ u : Fin 5, Verify 16 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_16_126 : ∀ u : Fin 5, Verify 16 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_101 : ∀ u : Fin 5, Verify 17 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_106 : ∀ u : Fin 5, Verify 17 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_111 : ∀ u : Fin 5, Verify 17 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_116 : ∀ u : Fin 5, Verify 17 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_121 : ∀ u : Fin 5, Verify 17 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_17_126 : ∀ u : Fin 5, Verify 17 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_101 : ∀ u : Fin 5, Verify 18 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_106 : ∀ u : Fin 5, Verify 18 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_111 : ∀ u : Fin 5, Verify 18 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_116 : ∀ u : Fin 5, Verify 18 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_121 : ∀ u : Fin 5, Verify 18 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_18_126 : ∀ u : Fin 5, Verify 18 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 126 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_19_101 : ∀ u : Fin 5, Verify 19 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_19_106 : ∀ u : Fin 5, Verify 19 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_19_111 : ∀ u : Fin 5, Verify 19 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_19_116 : ∀ u : Fin 5, Verify 19 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_19_121 : ∀ u : Fin 5, Verify 19 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_19_126 : ∀ u : Fin 5, Verify 19 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_101 : ∀ u : Fin 5, Verify 20 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_106 : ∀ u : Fin 5, Verify 20 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_111 : ∀ u : Fin 5, Verify 20 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_116 : ∀ u : Fin 5, Verify 20 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_121 : ∀ u : Fin 5, Verify 20 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_20_126 : ∀ u : Fin 5, Verify 20 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_21_101 : ∀ u : Fin 5, Verify 21 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_21_106 : ∀ u : Fin 5, Verify 21 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 106 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_21_111 : ∀ u : Fin 5, Verify 21 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_21_116 : ∀ u : Fin 5, Verify 21 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_21_121 : ∀ u : Fin 5, Verify 21 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_21_126 : ∀ u : Fin 5, Verify 21 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_101 : ∀ u : Fin 5, Verify 22 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_106 : ∀ u : Fin 5, Verify 22 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_111 : ∀ u : Fin 5, Verify 22 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_116 : ∀ u : Fin 5, Verify 22 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_121 : ∀ u : Fin 5, Verify 22 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_22_126 : ∀ u : Fin 5, Verify 22 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_23_101 : ∀ u : Fin 5, Verify 23 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_23_106 : ∀ u : Fin 5, Verify 23 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_23_111 : ∀ u : Fin 5, Verify 23 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_23_116 : ∀ u : Fin 5, Verify 23 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 116 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_23_121 : ∀ u : Fin 5, Verify 23 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_23_126 : ∀ u : Fin 5, Verify 23 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_101 : ∀ u : Fin 5, Verify 24 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_106 : ∀ u : Fin 5, Verify 24 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_111 : ∀ u : Fin 5, Verify 24 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_116 : ∀ u : Fin 5, Verify 24 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_121 : ∀ u : Fin 5, Verify 24 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_24_126 : ∀ u : Fin 5, Verify 24 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_101 : ∀ u : Fin 5, Verify 25 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_106 : ∀ u : Fin 5, Verify 25 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_111 : ∀ u : Fin 5, Verify 25 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_116 : ∀ u : Fin 5, Verify 25 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_121 : ∀ u : Fin 5, Verify 25 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_25_126 : ∀ u : Fin 5, Verify 25 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 126 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_26_101 : ∀ u : Fin 5, Verify 26 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_26_106 : ∀ u : Fin 5, Verify 26 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_26_111 : ∀ u : Fin 5, Verify 26 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_26_116 : ∀ u : Fin 5, Verify 26 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_26_121 : ∀ u : Fin 5, Verify 26 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_26_126 : ∀ u : Fin 5, Verify 26 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_101 : ∀ u : Fin 5, Verify 27 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_106 : ∀ u : Fin 5, Verify 27 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_111 : ∀ u : Fin 5, Verify 27 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_116 : ∀ u : Fin 5, Verify 27 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_121 : ∀ u : Fin 5, Verify 27 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_27_126 : ∀ u : Fin 5, Verify 27 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_28_101 : ∀ u : Fin 5, Verify 28 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_28_106 : ∀ u : Fin 5, Verify 28 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 106 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_28_111 : ∀ u : Fin 5, Verify 28 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_28_116 : ∀ u : Fin 5, Verify 28 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_28_121 : ∀ u : Fin 5, Verify 28 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_28_126 : ∀ u : Fin 5, Verify 28 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_101 : ∀ u : Fin 5, Verify 29 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_106 : ∀ u : Fin 5, Verify 29 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_111 : ∀ u : Fin 5, Verify 29 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_116 : ∀ u : Fin 5, Verify 29 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_121 : ∀ u : Fin 5, Verify 29 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_29_126 : ∀ u : Fin 5, Verify 29 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_30_101 : ∀ u : Fin 5, Verify 30 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_30_106 : ∀ u : Fin 5, Verify 30 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_30_111 : ∀ u : Fin 5, Verify 30 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_30_116 : ∀ u : Fin 5, Verify 30 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 116 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_30_121 : ∀ u : Fin 5, Verify 30 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_30_126 : ∀ u : Fin 5, Verify 30 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_101 : ∀ u : Fin 5, Verify 31 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_106 : ∀ u : Fin 5, Verify 31 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_111 : ∀ u : Fin 5, Verify 31 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_116 : ∀ u : Fin 5, Verify 31 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_121 : ∀ u : Fin 5, Verify 31 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_31_126 : ∀ u : Fin 5, Verify 31 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_101 : ∀ u : Fin 5, Verify 32 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_106 : ∀ u : Fin 5, Verify 32 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_111 : ∀ u : Fin 5, Verify 32 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_116 : ∀ u : Fin 5, Verify 32 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_121 : ∀ u : Fin 5, Verify 32 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_32_126 : ∀ u : Fin 5, Verify 32 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 126 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_33_101 : ∀ u : Fin 5, Verify 33 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_33_106 : ∀ u : Fin 5, Verify 33 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_33_111 : ∀ u : Fin 5, Verify 33 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_33_116 : ∀ u : Fin 5, Verify 33 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_33_121 : ∀ u : Fin 5, Verify 33 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_33_126 : ∀ u : Fin 5, Verify 33 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_101 : ∀ u : Fin 5, Verify 34 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_106 : ∀ u : Fin 5, Verify 34 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_111 : ∀ u : Fin 5, Verify 34 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_116 : ∀ u : Fin 5, Verify 34 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_121 : ∀ u : Fin 5, Verify 34 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_34_126 : ∀ u : Fin 5, Verify 34 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_35_101 : ∀ u : Fin 5, Verify 35 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_35_106 : ∀ u : Fin 5, Verify 35 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 106 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_35_111 : ∀ u : Fin 5, Verify 35 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_35_116 : ∀ u : Fin 5, Verify 35 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_35_121 : ∀ u : Fin 5, Verify 35 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_35_126 : ∀ u : Fin 5, Verify 35 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_101 : ∀ u : Fin 5, Verify 36 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_106 : ∀ u : Fin 5, Verify 36 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_111 : ∀ u : Fin 5, Verify 36 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_116 : ∀ u : Fin 5, Verify 36 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_121 : ∀ u : Fin 5, Verify 36 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_36_126 : ∀ u : Fin 5, Verify 36 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_37_101 : ∀ u : Fin 5, Verify 37 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_37_106 : ∀ u : Fin 5, Verify 37 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_37_111 : ∀ u : Fin 5, Verify 37 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_37_116 : ∀ u : Fin 5, Verify 37 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 116 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb0_37_121 : ∀ u : Fin 5, Verify 37 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_37_126 : ∀ u : Fin 5, Verify 37 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_101 : ∀ u : Fin 5, Verify 38 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_106 : ∀ u : Fin 5, Verify 38 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_111 : ∀ u : Fin 5, Verify 38 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_116 : ∀ u : Fin 5, Verify 38 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_121 : ∀ u : Fin 5, Verify 38 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_38_126 : ∀ u : Fin 5, Verify 38 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 126 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_101 : ∀ u : Fin 5, Verify 39 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (101+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 101 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_106 : ∀ u : Fin 5, Verify 39 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (106+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 106 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_111 : ∀ u : Fin 5, Verify 39 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (111+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 111 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_116 : ∀ u : Fin 5, Verify 39 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (116+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 116 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_121 : ∀ u : Fin 5, Verify 39 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (121+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 121 5 5180 (by decide +kernel)

theorem checkBackIIIb0_39_126 : ∀ u : Fin 5, Verify 39 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (126+u.val)) 5180 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 126 5 5180 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_12_131 : ∀ u : Fin 5, Verify 12 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_136 : ∀ u : Fin 5, Verify 12 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_141 : ∀ u : Fin 5, Verify 12 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_146 : ∀ u : Fin 5, Verify 12 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_151 : ∀ u : Fin 5, Verify 12 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_156 : ∀ u : Fin 5, Verify 12 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_161 : ∀ u : Fin 5, Verify 12 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_12_166 : ∀ u : Fin 5, Verify 12 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_131 : ∀ u : Fin 5, Verify 13 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_136 : ∀ u : Fin 5, Verify 13 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_141 : ∀ u : Fin 5, Verify 13 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_146 : ∀ u : Fin 5, Verify 13 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_151 : ∀ u : Fin 5, Verify 13 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_156 : ∀ u : Fin 5, Verify 13 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 156 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_13_161 : ∀ u : Fin 5, Verify 13 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_13_166 : ∀ u : Fin 5, Verify 13 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_131 : ∀ u : Fin 5, Verify 14 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_136 : ∀ u : Fin 5, Verify 14 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_141 : ∀ u : Fin 5, Verify 14 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_146 : ∀ u : Fin 5, Verify 14 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_151 : ∀ u : Fin 5, Verify 14 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_156 : ∀ u : Fin 5, Verify 14 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_161 : ∀ u : Fin 5, Verify 14 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_14_166 : ∀ u : Fin 5, Verify 14 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_131 : ∀ u : Fin 5, Verify 15 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_136 : ∀ u : Fin 5, Verify 15 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_141 : ∀ u : Fin 5, Verify 15 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_146 : ∀ u : Fin 5, Verify 15 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 146 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_15_151 : ∀ u : Fin 5, Verify 15 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_156 : ∀ u : Fin 5, Verify 15 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_161 : ∀ u : Fin 5, Verify 15 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_15_166 : ∀ u : Fin 5, Verify 15 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_131 : ∀ u : Fin 5, Verify 16 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_136 : ∀ u : Fin 5, Verify 16 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_141 : ∀ u : Fin 5, Verify 16 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_146 : ∀ u : Fin 5, Verify 16 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_151 : ∀ u : Fin 5, Verify 16 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_156 : ∀ u : Fin 5, Verify 16 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_161 : ∀ u : Fin 5, Verify 16 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_16_166 : ∀ u : Fin 5, Verify 16 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_131 : ∀ u : Fin 5, Verify 17 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_136 : ∀ u : Fin 5, Verify 17 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 136 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_17_141 : ∀ u : Fin 5, Verify 17 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_146 : ∀ u : Fin 5, Verify 17 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_151 : ∀ u : Fin 5, Verify 17 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_156 : ∀ u : Fin 5, Verify 17 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_161 : ∀ u : Fin 5, Verify 17 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_17_166 : ∀ u : Fin 5, Verify 17 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_131 : ∀ u : Fin 5, Verify 18 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_136 : ∀ u : Fin 5, Verify 18 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_141 : ∀ u : Fin 5, Verify 18 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_146 : ∀ u : Fin 5, Verify 18 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_151 : ∀ u : Fin 5, Verify 18 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_156 : ∀ u : Fin 5, Verify 18 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_161 : ∀ u : Fin 5, Verify 18 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_18_166 : ∀ u : Fin 5, Verify 18 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 166 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_19_131 : ∀ u : Fin 5, Verify 19 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_136 : ∀ u : Fin 5, Verify 19 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_141 : ∀ u : Fin 5, Verify 19 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_146 : ∀ u : Fin 5, Verify 19 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_151 : ∀ u : Fin 5, Verify 19 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_156 : ∀ u : Fin 5, Verify 19 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_161 : ∀ u : Fin 5, Verify 19 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_19_166 : ∀ u : Fin 5, Verify 19 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_131 : ∀ u : Fin 5, Verify 20 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_136 : ∀ u : Fin 5, Verify 20 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_141 : ∀ u : Fin 5, Verify 20 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_146 : ∀ u : Fin 5, Verify 20 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_151 : ∀ u : Fin 5, Verify 20 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_156 : ∀ u : Fin 5, Verify 20 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 156 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_20_161 : ∀ u : Fin 5, Verify 20 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_20_166 : ∀ u : Fin 5, Verify 20 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_131 : ∀ u : Fin 5, Verify 21 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_136 : ∀ u : Fin 5, Verify 21 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_141 : ∀ u : Fin 5, Verify 21 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_146 : ∀ u : Fin 5, Verify 21 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_151 : ∀ u : Fin 5, Verify 21 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_156 : ∀ u : Fin 5, Verify 21 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_161 : ∀ u : Fin 5, Verify 21 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_21_166 : ∀ u : Fin 5, Verify 21 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_131 : ∀ u : Fin 5, Verify 22 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_136 : ∀ u : Fin 5, Verify 22 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_141 : ∀ u : Fin 5, Verify 22 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_146 : ∀ u : Fin 5, Verify 22 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 146 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_22_151 : ∀ u : Fin 5, Verify 22 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_156 : ∀ u : Fin 5, Verify 22 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_161 : ∀ u : Fin 5, Verify 22 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_22_166 : ∀ u : Fin 5, Verify 22 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_131 : ∀ u : Fin 5, Verify 23 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_136 : ∀ u : Fin 5, Verify 23 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_141 : ∀ u : Fin 5, Verify 23 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_146 : ∀ u : Fin 5, Verify 23 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_151 : ∀ u : Fin 5, Verify 23 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_156 : ∀ u : Fin 5, Verify 23 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_161 : ∀ u : Fin 5, Verify 23 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_23_166 : ∀ u : Fin 5, Verify 23 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_131 : ∀ u : Fin 5, Verify 24 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_136 : ∀ u : Fin 5, Verify 24 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 136 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_24_141 : ∀ u : Fin 5, Verify 24 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_146 : ∀ u : Fin 5, Verify 24 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_151 : ∀ u : Fin 5, Verify 24 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_156 : ∀ u : Fin 5, Verify 24 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_161 : ∀ u : Fin 5, Verify 24 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_24_166 : ∀ u : Fin 5, Verify 24 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_131 : ∀ u : Fin 5, Verify 25 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_136 : ∀ u : Fin 5, Verify 25 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_141 : ∀ u : Fin 5, Verify 25 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_146 : ∀ u : Fin 5, Verify 25 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_151 : ∀ u : Fin 5, Verify 25 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_156 : ∀ u : Fin 5, Verify 25 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_161 : ∀ u : Fin 5, Verify 25 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_25_166 : ∀ u : Fin 5, Verify 25 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 166 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_26_131 : ∀ u : Fin 5, Verify 26 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_136 : ∀ u : Fin 5, Verify 26 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_141 : ∀ u : Fin 5, Verify 26 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_146 : ∀ u : Fin 5, Verify 26 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_151 : ∀ u : Fin 5, Verify 26 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_156 : ∀ u : Fin 5, Verify 26 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_161 : ∀ u : Fin 5, Verify 26 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_26_166 : ∀ u : Fin 5, Verify 26 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_131 : ∀ u : Fin 5, Verify 27 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_136 : ∀ u : Fin 5, Verify 27 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_141 : ∀ u : Fin 5, Verify 27 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_146 : ∀ u : Fin 5, Verify 27 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_151 : ∀ u : Fin 5, Verify 27 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_156 : ∀ u : Fin 5, Verify 27 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 156 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_27_161 : ∀ u : Fin 5, Verify 27 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_27_166 : ∀ u : Fin 5, Verify 27 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_131 : ∀ u : Fin 5, Verify 28 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_136 : ∀ u : Fin 5, Verify 28 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_141 : ∀ u : Fin 5, Verify 28 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_146 : ∀ u : Fin 5, Verify 28 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_151 : ∀ u : Fin 5, Verify 28 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_156 : ∀ u : Fin 5, Verify 28 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_161 : ∀ u : Fin 5, Verify 28 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_28_166 : ∀ u : Fin 5, Verify 28 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_131 : ∀ u : Fin 5, Verify 29 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_136 : ∀ u : Fin 5, Verify 29 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_141 : ∀ u : Fin 5, Verify 29 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_146 : ∀ u : Fin 5, Verify 29 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 146 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_29_151 : ∀ u : Fin 5, Verify 29 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_156 : ∀ u : Fin 5, Verify 29 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_161 : ∀ u : Fin 5, Verify 29 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_29_166 : ∀ u : Fin 5, Verify 29 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_131 : ∀ u : Fin 5, Verify 30 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_136 : ∀ u : Fin 5, Verify 30 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_141 : ∀ u : Fin 5, Verify 30 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_146 : ∀ u : Fin 5, Verify 30 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_151 : ∀ u : Fin 5, Verify 30 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_156 : ∀ u : Fin 5, Verify 30 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_161 : ∀ u : Fin 5, Verify 30 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_30_166 : ∀ u : Fin 5, Verify 30 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_131 : ∀ u : Fin 5, Verify 31 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_136 : ∀ u : Fin 5, Verify 31 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 136 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_31_141 : ∀ u : Fin 5, Verify 31 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_146 : ∀ u : Fin 5, Verify 31 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_151 : ∀ u : Fin 5, Verify 31 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_156 : ∀ u : Fin 5, Verify 31 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_161 : ∀ u : Fin 5, Verify 31 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_31_166 : ∀ u : Fin 5, Verify 31 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_131 : ∀ u : Fin 5, Verify 32 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_136 : ∀ u : Fin 5, Verify 32 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_141 : ∀ u : Fin 5, Verify 32 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_146 : ∀ u : Fin 5, Verify 32 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_151 : ∀ u : Fin 5, Verify 32 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_156 : ∀ u : Fin 5, Verify 32 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_161 : ∀ u : Fin 5, Verify 32 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_32_166 : ∀ u : Fin 5, Verify 32 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 166 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_33_131 : ∀ u : Fin 5, Verify 33 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_136 : ∀ u : Fin 5, Verify 33 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_141 : ∀ u : Fin 5, Verify 33 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_146 : ∀ u : Fin 5, Verify 33 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_151 : ∀ u : Fin 5, Verify 33 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_156 : ∀ u : Fin 5, Verify 33 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_161 : ∀ u : Fin 5, Verify 33 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_33_166 : ∀ u : Fin 5, Verify 33 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_131 : ∀ u : Fin 5, Verify 34 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_136 : ∀ u : Fin 5, Verify 34 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_141 : ∀ u : Fin 5, Verify 34 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_146 : ∀ u : Fin 5, Verify 34 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_151 : ∀ u : Fin 5, Verify 34 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_156 : ∀ u : Fin 5, Verify 34 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 156 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_34_161 : ∀ u : Fin 5, Verify 34 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_34_166 : ∀ u : Fin 5, Verify 34 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_131 : ∀ u : Fin 5, Verify 35 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_136 : ∀ u : Fin 5, Verify 35 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_141 : ∀ u : Fin 5, Verify 35 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_146 : ∀ u : Fin 5, Verify 35 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_151 : ∀ u : Fin 5, Verify 35 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_156 : ∀ u : Fin 5, Verify 35 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_161 : ∀ u : Fin 5, Verify 35 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_35_166 : ∀ u : Fin 5, Verify 35 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_131 : ∀ u : Fin 5, Verify 36 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_136 : ∀ u : Fin 5, Verify 36 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_141 : ∀ u : Fin 5, Verify 36 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_146 : ∀ u : Fin 5, Verify 36 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 146 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_36_151 : ∀ u : Fin 5, Verify 36 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_156 : ∀ u : Fin 5, Verify 36 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_161 : ∀ u : Fin 5, Verify 36 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_36_166 : ∀ u : Fin 5, Verify 36 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_131 : ∀ u : Fin 5, Verify 37 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_136 : ∀ u : Fin 5, Verify 37 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_141 : ∀ u : Fin 5, Verify 37 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_146 : ∀ u : Fin 5, Verify 37 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_151 : ∀ u : Fin 5, Verify 37 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_156 : ∀ u : Fin 5, Verify 37 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_161 : ∀ u : Fin 5, Verify 37 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_37_166 : ∀ u : Fin 5, Verify 37 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_131 : ∀ u : Fin 5, Verify 38 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_136 : ∀ u : Fin 5, Verify 38 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 136 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb1_38_141 : ∀ u : Fin 5, Verify 38 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_146 : ∀ u : Fin 5, Verify 38 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_151 : ∀ u : Fin 5, Verify 38 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_156 : ∀ u : Fin 5, Verify 38 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_161 : ∀ u : Fin 5, Verify 38 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_38_166 : ∀ u : Fin 5, Verify 38 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 166 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_131 : ∀ u : Fin 5, Verify 39 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (131+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 131 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_136 : ∀ u : Fin 5, Verify 39 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (136+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 136 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_141 : ∀ u : Fin 5, Verify 39 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (141+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 141 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_146 : ∀ u : Fin 5, Verify 39 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (146+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 146 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_151 : ∀ u : Fin 5, Verify 39 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (151+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 151 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_156 : ∀ u : Fin 5, Verify 39 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (156+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 156 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_161 : ∀ u : Fin 5, Verify 39 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (161+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 161 5 4880 (by decide +kernel)

theorem checkBackIIIb1_39_166 : ∀ u : Fin 5, Verify 39 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (166+u.val)) 4880 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 166 5 4880 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_12_171 : ∀ u : Fin 5, Verify 12 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_12_176 : ∀ u : Fin 5, Verify 12 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_12_181 : ∀ u : Fin 1, Verify 12 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_13_171 : ∀ u : Fin 5, Verify 13 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_13_176 : ∀ u : Fin 5, Verify 13 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_13_181 : ∀ u : Fin 1, Verify 13 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_14_171 : ∀ u : Fin 5, Verify 14 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_14_176 : ∀ u : Fin 5, Verify 14 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_14_181 : ∀ u : Fin 1, Verify 14 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_15_171 : ∀ u : Fin 5, Verify 15 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_15_176 : ∀ u : Fin 5, Verify 15 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_15_181 : ∀ u : Fin 1, Verify 15 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_16_171 : ∀ u : Fin 5, Verify 16 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_16_176 : ∀ u : Fin 5, Verify 16 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 176 5 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_16_181 : ∀ u : Fin 1, Verify 16 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_17_171 : ∀ u : Fin 5, Verify 17 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_17_176 : ∀ u : Fin 5, Verify 17 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_17_181 : ∀ u : Fin 1, Verify 17 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_18_171 : ∀ u : Fin 5, Verify 18 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_18_176 : ∀ u : Fin 5, Verify 18 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_18_181 : ∀ u : Fin 1, Verify 18 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_19_171 : ∀ u : Fin 5, Verify 19 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_19_176 : ∀ u : Fin 5, Verify 19 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_19_181 : ∀ u : Fin 1, Verify 19 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_20_171 : ∀ u : Fin 5, Verify 20 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_20_176 : ∀ u : Fin 5, Verify 20 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_20_181 : ∀ u : Fin 1, Verify 20 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_21_171 : ∀ u : Fin 5, Verify 21 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 171 5 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_21_176 : ∀ u : Fin 5, Verify 21 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_21_181 : ∀ u : Fin 1, Verify 21 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_22_171 : ∀ u : Fin 5, Verify 22 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_22_176 : ∀ u : Fin 5, Verify 22 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_22_181 : ∀ u : Fin 1, Verify 22 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_23_171 : ∀ u : Fin 5, Verify 23 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_23_176 : ∀ u : Fin 5, Verify 23 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_23_181 : ∀ u : Fin 1, Verify 23 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_24_171 : ∀ u : Fin 5, Verify 24 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_24_176 : ∀ u : Fin 5, Verify 24 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_24_181 : ∀ u : Fin 1, Verify 24 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_25_171 : ∀ u : Fin 5, Verify 25 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_25_176 : ∀ u : Fin 5, Verify 25 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_25_181 : ∀ u : Fin 1, Verify 25 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 181 1 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_26_171 : ∀ u : Fin 5, Verify 26 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_26_176 : ∀ u : Fin 5, Verify 26 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_26_181 : ∀ u : Fin 1, Verify 26 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_27_171 : ∀ u : Fin 5, Verify 27 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_27_176 : ∀ u : Fin 5, Verify 27 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_27_181 : ∀ u : Fin 1, Verify 27 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_28_171 : ∀ u : Fin 5, Verify 28 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_28_176 : ∀ u : Fin 5, Verify 28 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_28_181 : ∀ u : Fin 1, Verify 28 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_29_171 : ∀ u : Fin 5, Verify 29 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_29_176 : ∀ u : Fin 5, Verify 29 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_29_181 : ∀ u : Fin 1, Verify 29 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_30_171 : ∀ u : Fin 5, Verify 30 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_30_176 : ∀ u : Fin 5, Verify 30 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 176 5 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_30_181 : ∀ u : Fin 1, Verify 30 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_31_171 : ∀ u : Fin 5, Verify 31 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_31_176 : ∀ u : Fin 5, Verify 31 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_31_181 : ∀ u : Fin 1, Verify 31 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_32_171 : ∀ u : Fin 5, Verify 32 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_32_176 : ∀ u : Fin 5, Verify 32 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_32_181 : ∀ u : Fin 1, Verify 32 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_33_171 : ∀ u : Fin 5, Verify 33 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_33_176 : ∀ u : Fin 5, Verify 33 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_33_181 : ∀ u : Fin 1, Verify 33 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_34_171 : ∀ u : Fin 5, Verify 34 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_34_176 : ∀ u : Fin 5, Verify 34 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_34_181 : ∀ u : Fin 1, Verify 34 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_35_171 : ∀ u : Fin 5, Verify 35 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 171 5 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIIIb2_35_176 : ∀ u : Fin 5, Verify 35 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_35_181 : ∀ u : Fin 1, Verify 35 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_36_171 : ∀ u : Fin 5, Verify 36 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_36_176 : ∀ u : Fin 5, Verify 36 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_36_181 : ∀ u : Fin 1, Verify 36 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_37_171 : ∀ u : Fin 5, Verify 37 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_37_176 : ∀ u : Fin 5, Verify 37 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_37_181 : ∀ u : Fin 1, Verify 37 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_38_171 : ∀ u : Fin 5, Verify 38 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_38_176 : ∀ u : Fin 5, Verify 38 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_38_181 : ∀ u : Fin 1, Verify 38 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 181 1 4457 (by decide +kernel)

theorem checkBackIIIb2_39_171 : ∀ u : Fin 5, Verify 39 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (171+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 171 5 4457 (by decide +kernel)

theorem checkBackIIIb2_39_176 : ∀ u : Fin 5, Verify 39 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (176+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 176 5 4457 (by decide +kernel)

theorem checkBackIIIb2_39_181 : ∀ u : Fin 1, Verify 39 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (181+u.val)) 4457 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 181 1 4457 (by decide +kernel)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackIIIb0_12_101 : Window 12 12 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_101
private theorem winBackIIIb0_12_106 : Window 12 12 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_106
private theorem winBackIIIb0_12_111 : Window 12 12 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_111
private theorem winBackIIIb0_12_116 : Window 12 12 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_116
private theorem winBackIIIb0_12_121 : Window 12 12 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_121
private theorem winBackIIIb0_12_126 : Window 12 12 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_12_126
private theorem winBackIIIb0_13_101 : Window 13 13 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_101
private theorem winBackIIIb0_13_106 : Window 13 13 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_106
private theorem winBackIIIb0_13_111 : Window 13 13 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_111
private theorem winBackIIIb0_13_116 : Window 13 13 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_116
private theorem winBackIIIb0_13_121 : Window 13 13 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_121
private theorem winBackIIIb0_13_126 : Window 13 13 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_13_126
private theorem winBackIIIb0_14_101 : Window 14 14 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_101
private theorem winBackIIIb0_14_106 : Window 14 14 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_106
private theorem winBackIIIb0_14_111 : Window 14 14 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_111
private theorem winBackIIIb0_14_116 : Window 14 14 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_116
private theorem winBackIIIb0_14_121 : Window 14 14 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_121
private theorem winBackIIIb0_14_126 : Window 14 14 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_14_126
private theorem winBackIIIb0_15_101 : Window 15 15 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_101
private theorem winBackIIIb0_15_106 : Window 15 15 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_106
private theorem winBackIIIb0_15_111 : Window 15 15 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_111
private theorem winBackIIIb0_15_116 : Window 15 15 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_116
private theorem winBackIIIb0_15_121 : Window 15 15 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_121
private theorem winBackIIIb0_15_126 : Window 15 15 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_15_126
private theorem winBackIIIb0_16_101 : Window 16 16 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_101
private theorem winBackIIIb0_16_106 : Window 16 16 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_106
private theorem winBackIIIb0_16_111 : Window 16 16 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_111
private theorem winBackIIIb0_16_116 : Window 16 16 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_116
private theorem winBackIIIb0_16_121 : Window 16 16 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_121
private theorem winBackIIIb0_16_126 : Window 16 16 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_16_126
private theorem winBackIIIb0_17_101 : Window 17 17 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_101
private theorem winBackIIIb0_17_106 : Window 17 17 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_106
private theorem winBackIIIb0_17_111 : Window 17 17 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_111
private theorem winBackIIIb0_17_116 : Window 17 17 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_116
private theorem winBackIIIb0_17_121 : Window 17 17 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_121
private theorem winBackIIIb0_17_126 : Window 17 17 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_17_126
private theorem winBackIIIb0_18_101 : Window 18 18 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_101
private theorem winBackIIIb0_18_106 : Window 18 18 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_106
private theorem winBackIIIb0_18_111 : Window 18 18 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_111
private theorem winBackIIIb0_18_116 : Window 18 18 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_116
private theorem winBackIIIb0_18_121 : Window 18 18 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_121
private theorem winBackIIIb0_18_126 : Window 18 18 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_18_126
private theorem winBackIIIb0_19_101 : Window 19 19 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_101
private theorem winBackIIIb0_19_106 : Window 19 19 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_106
private theorem winBackIIIb0_19_111 : Window 19 19 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_111
private theorem winBackIIIb0_19_116 : Window 19 19 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_116
private theorem winBackIIIb0_19_121 : Window 19 19 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_121
private theorem winBackIIIb0_19_126 : Window 19 19 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_19_126
private theorem winBackIIIb0_20_101 : Window 20 20 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_101
private theorem winBackIIIb0_20_106 : Window 20 20 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_106
private theorem winBackIIIb0_20_111 : Window 20 20 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_111
private theorem winBackIIIb0_20_116 : Window 20 20 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_116
private theorem winBackIIIb0_20_121 : Window 20 20 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_121
private theorem winBackIIIb0_20_126 : Window 20 20 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_20_126
private theorem winBackIIIb0_21_101 : Window 21 21 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_101
private theorem winBackIIIb0_21_106 : Window 21 21 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_106
private theorem winBackIIIb0_21_111 : Window 21 21 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_111
private theorem winBackIIIb0_21_116 : Window 21 21 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_116
private theorem winBackIIIb0_21_121 : Window 21 21 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_121
private theorem winBackIIIb0_21_126 : Window 21 21 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_21_126
private theorem winBackIIIb0_22_101 : Window 22 22 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_101
private theorem winBackIIIb0_22_106 : Window 22 22 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_106
private theorem winBackIIIb0_22_111 : Window 22 22 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_111
private theorem winBackIIIb0_22_116 : Window 22 22 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_116
private theorem winBackIIIb0_22_121 : Window 22 22 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_121
private theorem winBackIIIb0_22_126 : Window 22 22 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_22_126
private theorem winBackIIIb0_23_101 : Window 23 23 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_101
private theorem winBackIIIb0_23_106 : Window 23 23 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_106
private theorem winBackIIIb0_23_111 : Window 23 23 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_111
private theorem winBackIIIb0_23_116 : Window 23 23 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_116
private theorem winBackIIIb0_23_121 : Window 23 23 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_121
private theorem winBackIIIb0_23_126 : Window 23 23 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_23_126
private theorem winBackIIIb0_24_101 : Window 24 24 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_101
private theorem winBackIIIb0_24_106 : Window 24 24 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_106
private theorem winBackIIIb0_24_111 : Window 24 24 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_111
private theorem winBackIIIb0_24_116 : Window 24 24 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_116
private theorem winBackIIIb0_24_121 : Window 24 24 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_121
private theorem winBackIIIb0_24_126 : Window 24 24 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_24_126
private theorem winBackIIIb0_25_101 : Window 25 25 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_101
private theorem winBackIIIb0_25_106 : Window 25 25 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_106
private theorem winBackIIIb0_25_111 : Window 25 25 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_111
private theorem winBackIIIb0_25_116 : Window 25 25 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_116
private theorem winBackIIIb0_25_121 : Window 25 25 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_121
private theorem winBackIIIb0_25_126 : Window 25 25 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_25_126
private theorem winBackIIIb0_26_101 : Window 26 26 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_101
private theorem winBackIIIb0_26_106 : Window 26 26 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_106
private theorem winBackIIIb0_26_111 : Window 26 26 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_111
private theorem winBackIIIb0_26_116 : Window 26 26 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_116
private theorem winBackIIIb0_26_121 : Window 26 26 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_121
private theorem winBackIIIb0_26_126 : Window 26 26 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_26_126
private theorem winBackIIIb0_27_101 : Window 27 27 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_101
private theorem winBackIIIb0_27_106 : Window 27 27 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_106
private theorem winBackIIIb0_27_111 : Window 27 27 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_111
private theorem winBackIIIb0_27_116 : Window 27 27 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_116
private theorem winBackIIIb0_27_121 : Window 27 27 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_121
private theorem winBackIIIb0_27_126 : Window 27 27 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_27_126
private theorem winBackIIIb0_28_101 : Window 28 28 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_101
private theorem winBackIIIb0_28_106 : Window 28 28 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_106
private theorem winBackIIIb0_28_111 : Window 28 28 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_111
private theorem winBackIIIb0_28_116 : Window 28 28 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_116
private theorem winBackIIIb0_28_121 : Window 28 28 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_121
private theorem winBackIIIb0_28_126 : Window 28 28 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_28_126
private theorem winBackIIIb0_29_101 : Window 29 29 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_101
private theorem winBackIIIb0_29_106 : Window 29 29 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_106
private theorem winBackIIIb0_29_111 : Window 29 29 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_111
private theorem winBackIIIb0_29_116 : Window 29 29 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_116
private theorem winBackIIIb0_29_121 : Window 29 29 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_121
private theorem winBackIIIb0_29_126 : Window 29 29 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_29_126
private theorem winBackIIIb0_30_101 : Window 30 30 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_101
private theorem winBackIIIb0_30_106 : Window 30 30 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_106
private theorem winBackIIIb0_30_111 : Window 30 30 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_111
private theorem winBackIIIb0_30_116 : Window 30 30 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_116
private theorem winBackIIIb0_30_121 : Window 30 30 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_121
private theorem winBackIIIb0_30_126 : Window 30 30 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_30_126
private theorem winBackIIIb0_31_101 : Window 31 31 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_101
private theorem winBackIIIb0_31_106 : Window 31 31 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_106
private theorem winBackIIIb0_31_111 : Window 31 31 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_111
private theorem winBackIIIb0_31_116 : Window 31 31 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_116
private theorem winBackIIIb0_31_121 : Window 31 31 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_121
private theorem winBackIIIb0_31_126 : Window 31 31 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_31_126
private theorem winBackIIIb0_32_101 : Window 32 32 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_101
private theorem winBackIIIb0_32_106 : Window 32 32 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_106
private theorem winBackIIIb0_32_111 : Window 32 32 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_111
private theorem winBackIIIb0_32_116 : Window 32 32 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_116
private theorem winBackIIIb0_32_121 : Window 32 32 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_121
private theorem winBackIIIb0_32_126 : Window 32 32 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_32_126
private theorem winBackIIIb0_33_101 : Window 33 33 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_101
private theorem winBackIIIb0_33_106 : Window 33 33 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_106
private theorem winBackIIIb0_33_111 : Window 33 33 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_111
private theorem winBackIIIb0_33_116 : Window 33 33 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_116
private theorem winBackIIIb0_33_121 : Window 33 33 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_121
private theorem winBackIIIb0_33_126 : Window 33 33 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_33_126
private theorem winBackIIIb0_34_101 : Window 34 34 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_101
private theorem winBackIIIb0_34_106 : Window 34 34 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_106
private theorem winBackIIIb0_34_111 : Window 34 34 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_111
private theorem winBackIIIb0_34_116 : Window 34 34 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_116
private theorem winBackIIIb0_34_121 : Window 34 34 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_121
private theorem winBackIIIb0_34_126 : Window 34 34 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_34_126
private theorem winBackIIIb0_35_101 : Window 35 35 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_101
private theorem winBackIIIb0_35_106 : Window 35 35 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_106
private theorem winBackIIIb0_35_111 : Window 35 35 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_111
private theorem winBackIIIb0_35_116 : Window 35 35 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_116
private theorem winBackIIIb0_35_121 : Window 35 35 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_121
private theorem winBackIIIb0_35_126 : Window 35 35 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_35_126
private theorem winBackIIIb0_36_101 : Window 36 36 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_101
private theorem winBackIIIb0_36_106 : Window 36 36 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_106
private theorem winBackIIIb0_36_111 : Window 36 36 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_111
private theorem winBackIIIb0_36_116 : Window 36 36 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_116
private theorem winBackIIIb0_36_121 : Window 36 36 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_121
private theorem winBackIIIb0_36_126 : Window 36 36 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_36_126
private theorem winBackIIIb0_37_101 : Window 37 37 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_101
private theorem winBackIIIb0_37_106 : Window 37 37 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_106
private theorem winBackIIIb0_37_111 : Window 37 37 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_111
private theorem winBackIIIb0_37_116 : Window 37 37 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_116
private theorem winBackIIIb0_37_121 : Window 37 37 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_121
private theorem winBackIIIb0_37_126 : Window 37 37 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_37_126
private theorem winBackIIIb0_38_101 : Window 38 38 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_101
private theorem winBackIIIb0_38_106 : Window 38 38 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_106
private theorem winBackIIIb0_38_111 : Window 38 38 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_111
private theorem winBackIIIb0_38_116 : Window 38 38 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_116
private theorem winBackIIIb0_38_121 : Window 38 38 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_121
private theorem winBackIIIb0_38_126 : Window 38 38 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_38_126
private theorem winBackIIIb0_39_101 : Window 39 39 10 101 105 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_101
private theorem winBackIIIb0_39_106 : Window 39 39 10 106 110 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_106
private theorem winBackIIIb0_39_111 : Window 39 39 10 111 115 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_111
private theorem winBackIIIb0_39_116 : Window 39 39 10 116 120 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_116
private theorem winBackIIIb0_39_121 : Window 39 39 10 121 125 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_121
private theorem winBackIIIb0_39_126 : Window 39 39 10 126 130 5180 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb0_39_126
private theorem wBackIIIb0 : Window 12 39 10 101 130 5180 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ winBackIIIb0_12_101 (windowJ winBackIIIb0_12_106 winBackIIIb0_12_111)) (windowJ winBackIIIb0_12_116 (windowJ winBackIIIb0_12_121 winBackIIIb0_12_126))) (windowS (windowJ (windowJ winBackIIIb0_13_101 (windowJ winBackIIIb0_13_106 winBackIIIb0_13_111)) (windowJ winBackIIIb0_13_116 (windowJ winBackIIIb0_13_121 winBackIIIb0_13_126))) (windowJ (windowJ winBackIIIb0_14_101 (windowJ winBackIIIb0_14_106 winBackIIIb0_14_111)) (windowJ winBackIIIb0_14_116 (windowJ winBackIIIb0_14_121 winBackIIIb0_14_126))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_15_101 (windowJ winBackIIIb0_15_106 winBackIIIb0_15_111)) (windowJ winBackIIIb0_15_116 (windowJ winBackIIIb0_15_121 winBackIIIb0_15_126))) (windowJ (windowJ winBackIIIb0_16_101 (windowJ winBackIIIb0_16_106 winBackIIIb0_16_111)) (windowJ winBackIIIb0_16_116 (windowJ winBackIIIb0_16_121 winBackIIIb0_16_126)))) (windowS (windowJ (windowJ winBackIIIb0_17_101 (windowJ winBackIIIb0_17_106 winBackIIIb0_17_111)) (windowJ winBackIIIb0_17_116 (windowJ winBackIIIb0_17_121 winBackIIIb0_17_126))) (windowJ (windowJ winBackIIIb0_18_101 (windowJ winBackIIIb0_18_106 winBackIIIb0_18_111)) (windowJ winBackIIIb0_18_116 (windowJ winBackIIIb0_18_121 winBackIIIb0_18_126)))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_19_101 (windowJ winBackIIIb0_19_106 winBackIIIb0_19_111)) (windowJ winBackIIIb0_19_116 (windowJ winBackIIIb0_19_121 winBackIIIb0_19_126))) (windowS (windowJ (windowJ winBackIIIb0_20_101 (windowJ winBackIIIb0_20_106 winBackIIIb0_20_111)) (windowJ winBackIIIb0_20_116 (windowJ winBackIIIb0_20_121 winBackIIIb0_20_126))) (windowJ (windowJ winBackIIIb0_21_101 (windowJ winBackIIIb0_21_106 winBackIIIb0_21_111)) (windowJ winBackIIIb0_21_116 (windowJ winBackIIIb0_21_121 winBackIIIb0_21_126))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_22_101 (windowJ winBackIIIb0_22_106 winBackIIIb0_22_111)) (windowJ winBackIIIb0_22_116 (windowJ winBackIIIb0_22_121 winBackIIIb0_22_126))) (windowJ (windowJ winBackIIIb0_23_101 (windowJ winBackIIIb0_23_106 winBackIIIb0_23_111)) (windowJ winBackIIIb0_23_116 (windowJ winBackIIIb0_23_121 winBackIIIb0_23_126)))) (windowS (windowJ (windowJ winBackIIIb0_24_101 (windowJ winBackIIIb0_24_106 winBackIIIb0_24_111)) (windowJ winBackIIIb0_24_116 (windowJ winBackIIIb0_24_121 winBackIIIb0_24_126))) (windowJ (windowJ winBackIIIb0_25_101 (windowJ winBackIIIb0_25_106 winBackIIIb0_25_111)) (windowJ winBackIIIb0_25_116 (windowJ winBackIIIb0_25_121 winBackIIIb0_25_126))))))) (windowS (windowS (windowS (windowJ (windowJ winBackIIIb0_26_101 (windowJ winBackIIIb0_26_106 winBackIIIb0_26_111)) (windowJ winBackIIIb0_26_116 (windowJ winBackIIIb0_26_121 winBackIIIb0_26_126))) (windowS (windowJ (windowJ winBackIIIb0_27_101 (windowJ winBackIIIb0_27_106 winBackIIIb0_27_111)) (windowJ winBackIIIb0_27_116 (windowJ winBackIIIb0_27_121 winBackIIIb0_27_126))) (windowJ (windowJ winBackIIIb0_28_101 (windowJ winBackIIIb0_28_106 winBackIIIb0_28_111)) (windowJ winBackIIIb0_28_116 (windowJ winBackIIIb0_28_121 winBackIIIb0_28_126))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_29_101 (windowJ winBackIIIb0_29_106 winBackIIIb0_29_111)) (windowJ winBackIIIb0_29_116 (windowJ winBackIIIb0_29_121 winBackIIIb0_29_126))) (windowJ (windowJ winBackIIIb0_30_101 (windowJ winBackIIIb0_30_106 winBackIIIb0_30_111)) (windowJ winBackIIIb0_30_116 (windowJ winBackIIIb0_30_121 winBackIIIb0_30_126)))) (windowS (windowJ (windowJ winBackIIIb0_31_101 (windowJ winBackIIIb0_31_106 winBackIIIb0_31_111)) (windowJ winBackIIIb0_31_116 (windowJ winBackIIIb0_31_121 winBackIIIb0_31_126))) (windowJ (windowJ winBackIIIb0_32_101 (windowJ winBackIIIb0_32_106 winBackIIIb0_32_111)) (windowJ winBackIIIb0_32_116 (windowJ winBackIIIb0_32_121 winBackIIIb0_32_126)))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_33_101 (windowJ winBackIIIb0_33_106 winBackIIIb0_33_111)) (windowJ winBackIIIb0_33_116 (windowJ winBackIIIb0_33_121 winBackIIIb0_33_126))) (windowS (windowJ (windowJ winBackIIIb0_34_101 (windowJ winBackIIIb0_34_106 winBackIIIb0_34_111)) (windowJ winBackIIIb0_34_116 (windowJ winBackIIIb0_34_121 winBackIIIb0_34_126))) (windowJ (windowJ winBackIIIb0_35_101 (windowJ winBackIIIb0_35_106 winBackIIIb0_35_111)) (windowJ winBackIIIb0_35_116 (windowJ winBackIIIb0_35_121 winBackIIIb0_35_126))))) (windowS (windowS (windowJ (windowJ winBackIIIb0_36_101 (windowJ winBackIIIb0_36_106 winBackIIIb0_36_111)) (windowJ winBackIIIb0_36_116 (windowJ winBackIIIb0_36_121 winBackIIIb0_36_126))) (windowJ (windowJ winBackIIIb0_37_101 (windowJ winBackIIIb0_37_106 winBackIIIb0_37_111)) (windowJ winBackIIIb0_37_116 (windowJ winBackIIIb0_37_121 winBackIIIb0_37_126)))) (windowS (windowJ (windowJ winBackIIIb0_38_101 (windowJ winBackIIIb0_38_106 winBackIIIb0_38_111)) (windowJ winBackIIIb0_38_116 (windowJ winBackIIIb0_38_121 winBackIIIb0_38_126))) (windowJ (windowJ winBackIIIb0_39_101 (windowJ winBackIIIb0_39_106 winBackIIIb0_39_111)) (windowJ winBackIIIb0_39_116 (windowJ winBackIIIb0_39_121 winBackIIIb0_39_126))))))))
private theorem leafBackIIIb0_101 : Branch 12 101 10 5180 130 101 102 :=
  leaf (z:=31312) (d:=280) (g:=3740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb0_103 : Branch 12 101 10 5180 130 103 106 :=
  leaf (z:=31312) (d:=260) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb0_107 : Branch 12 101 10 5180 130 107 114 :=
  leaf (z:=31312) (d:=220) (g:=4040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb0_115 : Branch 12 101 10 5180 130 115 125 :=
  leaf (z:=31312) (d:=140) (g:=4440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb0_126 : Branch 12 101 10 5180 130 126 130 :=
  leaf (z:=31312) (d:=30) (g:=4990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIIb0 : Cover 12 39 10 101 130 0 := cover wBackIIIb0 (join (join leafBackIIIb0_101 leafBackIIIb0_103) (join leafBackIIIb0_107 (join leafBackIIIb0_115 leafBackIIIb0_126)))
private theorem winBackIIIb1_12_131 : Window 12 12 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_131
private theorem winBackIIIb1_12_136 : Window 12 12 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_136
private theorem winBackIIIb1_12_141 : Window 12 12 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_141
private theorem winBackIIIb1_12_146 : Window 12 12 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_146
private theorem winBackIIIb1_12_151 : Window 12 12 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_151
private theorem winBackIIIb1_12_156 : Window 12 12 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_156
private theorem winBackIIIb1_12_161 : Window 12 12 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_161
private theorem winBackIIIb1_12_166 : Window 12 12 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_12_166
private theorem winBackIIIb1_13_131 : Window 13 13 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_131
private theorem winBackIIIb1_13_136 : Window 13 13 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_136
private theorem winBackIIIb1_13_141 : Window 13 13 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_141
private theorem winBackIIIb1_13_146 : Window 13 13 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_146
private theorem winBackIIIb1_13_151 : Window 13 13 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_151
private theorem winBackIIIb1_13_156 : Window 13 13 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_156
private theorem winBackIIIb1_13_161 : Window 13 13 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_161
private theorem winBackIIIb1_13_166 : Window 13 13 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_13_166
private theorem winBackIIIb1_14_131 : Window 14 14 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_131
private theorem winBackIIIb1_14_136 : Window 14 14 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_136
private theorem winBackIIIb1_14_141 : Window 14 14 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_141
private theorem winBackIIIb1_14_146 : Window 14 14 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_146
private theorem winBackIIIb1_14_151 : Window 14 14 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_151
private theorem winBackIIIb1_14_156 : Window 14 14 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_156
private theorem winBackIIIb1_14_161 : Window 14 14 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_161
private theorem winBackIIIb1_14_166 : Window 14 14 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_14_166
private theorem winBackIIIb1_15_131 : Window 15 15 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_131
private theorem winBackIIIb1_15_136 : Window 15 15 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_136
private theorem winBackIIIb1_15_141 : Window 15 15 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_141
private theorem winBackIIIb1_15_146 : Window 15 15 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_146
private theorem winBackIIIb1_15_151 : Window 15 15 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_151
private theorem winBackIIIb1_15_156 : Window 15 15 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_156
private theorem winBackIIIb1_15_161 : Window 15 15 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_161
private theorem winBackIIIb1_15_166 : Window 15 15 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_15_166
private theorem winBackIIIb1_16_131 : Window 16 16 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_131
private theorem winBackIIIb1_16_136 : Window 16 16 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_136
private theorem winBackIIIb1_16_141 : Window 16 16 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_141
private theorem winBackIIIb1_16_146 : Window 16 16 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_146
private theorem winBackIIIb1_16_151 : Window 16 16 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_151
private theorem winBackIIIb1_16_156 : Window 16 16 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_156
private theorem winBackIIIb1_16_161 : Window 16 16 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_161
private theorem winBackIIIb1_16_166 : Window 16 16 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_16_166
private theorem winBackIIIb1_17_131 : Window 17 17 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_131
private theorem winBackIIIb1_17_136 : Window 17 17 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_136
private theorem winBackIIIb1_17_141 : Window 17 17 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_141
private theorem winBackIIIb1_17_146 : Window 17 17 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_146
private theorem winBackIIIb1_17_151 : Window 17 17 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_151
private theorem winBackIIIb1_17_156 : Window 17 17 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_156
private theorem winBackIIIb1_17_161 : Window 17 17 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_161
private theorem winBackIIIb1_17_166 : Window 17 17 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_17_166
private theorem winBackIIIb1_18_131 : Window 18 18 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_131
private theorem winBackIIIb1_18_136 : Window 18 18 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_136
private theorem winBackIIIb1_18_141 : Window 18 18 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_141
private theorem winBackIIIb1_18_146 : Window 18 18 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_146
private theorem winBackIIIb1_18_151 : Window 18 18 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_151
private theorem winBackIIIb1_18_156 : Window 18 18 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_156
private theorem winBackIIIb1_18_161 : Window 18 18 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_161
private theorem winBackIIIb1_18_166 : Window 18 18 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_18_166
private theorem winBackIIIb1_19_131 : Window 19 19 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_131
private theorem winBackIIIb1_19_136 : Window 19 19 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_136
private theorem winBackIIIb1_19_141 : Window 19 19 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_141
private theorem winBackIIIb1_19_146 : Window 19 19 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_146
private theorem winBackIIIb1_19_151 : Window 19 19 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_151
private theorem winBackIIIb1_19_156 : Window 19 19 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_156
private theorem winBackIIIb1_19_161 : Window 19 19 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_161
private theorem winBackIIIb1_19_166 : Window 19 19 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_19_166
private theorem winBackIIIb1_20_131 : Window 20 20 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_131
private theorem winBackIIIb1_20_136 : Window 20 20 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_136
private theorem winBackIIIb1_20_141 : Window 20 20 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_141
private theorem winBackIIIb1_20_146 : Window 20 20 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_146
private theorem winBackIIIb1_20_151 : Window 20 20 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_151
private theorem winBackIIIb1_20_156 : Window 20 20 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_156
private theorem winBackIIIb1_20_161 : Window 20 20 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_161
private theorem winBackIIIb1_20_166 : Window 20 20 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_20_166
private theorem winBackIIIb1_21_131 : Window 21 21 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_131
private theorem winBackIIIb1_21_136 : Window 21 21 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_136
private theorem winBackIIIb1_21_141 : Window 21 21 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_141
private theorem winBackIIIb1_21_146 : Window 21 21 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_146
private theorem winBackIIIb1_21_151 : Window 21 21 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_151
private theorem winBackIIIb1_21_156 : Window 21 21 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_156
private theorem winBackIIIb1_21_161 : Window 21 21 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_161
private theorem winBackIIIb1_21_166 : Window 21 21 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_21_166
private theorem winBackIIIb1_22_131 : Window 22 22 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_131
private theorem winBackIIIb1_22_136 : Window 22 22 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_136
private theorem winBackIIIb1_22_141 : Window 22 22 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_141
private theorem winBackIIIb1_22_146 : Window 22 22 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_146
private theorem winBackIIIb1_22_151 : Window 22 22 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_151
private theorem winBackIIIb1_22_156 : Window 22 22 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_156
private theorem winBackIIIb1_22_161 : Window 22 22 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_161
private theorem winBackIIIb1_22_166 : Window 22 22 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_22_166
private theorem winBackIIIb1_23_131 : Window 23 23 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_131
private theorem winBackIIIb1_23_136 : Window 23 23 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_136
private theorem winBackIIIb1_23_141 : Window 23 23 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_141
private theorem winBackIIIb1_23_146 : Window 23 23 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_146
private theorem winBackIIIb1_23_151 : Window 23 23 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_151
private theorem winBackIIIb1_23_156 : Window 23 23 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_156
private theorem winBackIIIb1_23_161 : Window 23 23 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_161
private theorem winBackIIIb1_23_166 : Window 23 23 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_23_166
private theorem winBackIIIb1_24_131 : Window 24 24 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_131
private theorem winBackIIIb1_24_136 : Window 24 24 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_136
private theorem winBackIIIb1_24_141 : Window 24 24 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_141
private theorem winBackIIIb1_24_146 : Window 24 24 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_146
private theorem winBackIIIb1_24_151 : Window 24 24 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_151
private theorem winBackIIIb1_24_156 : Window 24 24 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_156
private theorem winBackIIIb1_24_161 : Window 24 24 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_161
private theorem winBackIIIb1_24_166 : Window 24 24 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_24_166
private theorem winBackIIIb1_25_131 : Window 25 25 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_131
private theorem winBackIIIb1_25_136 : Window 25 25 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_136
private theorem winBackIIIb1_25_141 : Window 25 25 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_141
private theorem winBackIIIb1_25_146 : Window 25 25 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_146
private theorem winBackIIIb1_25_151 : Window 25 25 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_151
private theorem winBackIIIb1_25_156 : Window 25 25 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_156
private theorem winBackIIIb1_25_161 : Window 25 25 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_161
private theorem winBackIIIb1_25_166 : Window 25 25 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_25_166
private theorem winBackIIIb1_26_131 : Window 26 26 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_131
private theorem winBackIIIb1_26_136 : Window 26 26 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_136
private theorem winBackIIIb1_26_141 : Window 26 26 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_141
private theorem winBackIIIb1_26_146 : Window 26 26 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_146
private theorem winBackIIIb1_26_151 : Window 26 26 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_151
private theorem winBackIIIb1_26_156 : Window 26 26 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_156
private theorem winBackIIIb1_26_161 : Window 26 26 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_161
private theorem winBackIIIb1_26_166 : Window 26 26 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_26_166
private theorem winBackIIIb1_27_131 : Window 27 27 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_131
private theorem winBackIIIb1_27_136 : Window 27 27 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_136
private theorem winBackIIIb1_27_141 : Window 27 27 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_141
private theorem winBackIIIb1_27_146 : Window 27 27 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_146
private theorem winBackIIIb1_27_151 : Window 27 27 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_151
private theorem winBackIIIb1_27_156 : Window 27 27 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_156
private theorem winBackIIIb1_27_161 : Window 27 27 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_161
private theorem winBackIIIb1_27_166 : Window 27 27 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_27_166
private theorem winBackIIIb1_28_131 : Window 28 28 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_131
private theorem winBackIIIb1_28_136 : Window 28 28 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_136
private theorem winBackIIIb1_28_141 : Window 28 28 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_141
private theorem winBackIIIb1_28_146 : Window 28 28 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_146
private theorem winBackIIIb1_28_151 : Window 28 28 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_151
private theorem winBackIIIb1_28_156 : Window 28 28 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_156
private theorem winBackIIIb1_28_161 : Window 28 28 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_161
private theorem winBackIIIb1_28_166 : Window 28 28 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_28_166
private theorem winBackIIIb1_29_131 : Window 29 29 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_131
private theorem winBackIIIb1_29_136 : Window 29 29 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_136
private theorem winBackIIIb1_29_141 : Window 29 29 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_141
private theorem winBackIIIb1_29_146 : Window 29 29 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_146
private theorem winBackIIIb1_29_151 : Window 29 29 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_151
private theorem winBackIIIb1_29_156 : Window 29 29 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_156
private theorem winBackIIIb1_29_161 : Window 29 29 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_161
private theorem winBackIIIb1_29_166 : Window 29 29 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_29_166
private theorem winBackIIIb1_30_131 : Window 30 30 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_131
private theorem winBackIIIb1_30_136 : Window 30 30 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_136
private theorem winBackIIIb1_30_141 : Window 30 30 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_141
private theorem winBackIIIb1_30_146 : Window 30 30 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_146
private theorem winBackIIIb1_30_151 : Window 30 30 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_151
private theorem winBackIIIb1_30_156 : Window 30 30 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_156
private theorem winBackIIIb1_30_161 : Window 30 30 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_161
private theorem winBackIIIb1_30_166 : Window 30 30 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_30_166
private theorem winBackIIIb1_31_131 : Window 31 31 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_131
private theorem winBackIIIb1_31_136 : Window 31 31 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_136
private theorem winBackIIIb1_31_141 : Window 31 31 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_141
private theorem winBackIIIb1_31_146 : Window 31 31 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_146
private theorem winBackIIIb1_31_151 : Window 31 31 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_151
private theorem winBackIIIb1_31_156 : Window 31 31 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_156
private theorem winBackIIIb1_31_161 : Window 31 31 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_161
private theorem winBackIIIb1_31_166 : Window 31 31 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_31_166
private theorem winBackIIIb1_32_131 : Window 32 32 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_131
private theorem winBackIIIb1_32_136 : Window 32 32 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_136
private theorem winBackIIIb1_32_141 : Window 32 32 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_141
private theorem winBackIIIb1_32_146 : Window 32 32 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_146
private theorem winBackIIIb1_32_151 : Window 32 32 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_151
private theorem winBackIIIb1_32_156 : Window 32 32 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_156
private theorem winBackIIIb1_32_161 : Window 32 32 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_161
private theorem winBackIIIb1_32_166 : Window 32 32 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_32_166
private theorem winBackIIIb1_33_131 : Window 33 33 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_131
private theorem winBackIIIb1_33_136 : Window 33 33 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_136
private theorem winBackIIIb1_33_141 : Window 33 33 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_141
private theorem winBackIIIb1_33_146 : Window 33 33 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_146
private theorem winBackIIIb1_33_151 : Window 33 33 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_151
private theorem winBackIIIb1_33_156 : Window 33 33 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_156
private theorem winBackIIIb1_33_161 : Window 33 33 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_161
private theorem winBackIIIb1_33_166 : Window 33 33 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_33_166
private theorem winBackIIIb1_34_131 : Window 34 34 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_131
private theorem winBackIIIb1_34_136 : Window 34 34 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_136
private theorem winBackIIIb1_34_141 : Window 34 34 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_141
private theorem winBackIIIb1_34_146 : Window 34 34 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_146
private theorem winBackIIIb1_34_151 : Window 34 34 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_151
private theorem winBackIIIb1_34_156 : Window 34 34 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_156
private theorem winBackIIIb1_34_161 : Window 34 34 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_161
private theorem winBackIIIb1_34_166 : Window 34 34 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_34_166
private theorem winBackIIIb1_35_131 : Window 35 35 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_131
private theorem winBackIIIb1_35_136 : Window 35 35 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_136
private theorem winBackIIIb1_35_141 : Window 35 35 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_141
private theorem winBackIIIb1_35_146 : Window 35 35 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_146
private theorem winBackIIIb1_35_151 : Window 35 35 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_151
private theorem winBackIIIb1_35_156 : Window 35 35 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_156
private theorem winBackIIIb1_35_161 : Window 35 35 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_161
private theorem winBackIIIb1_35_166 : Window 35 35 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_35_166
private theorem winBackIIIb1_36_131 : Window 36 36 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_131
private theorem winBackIIIb1_36_136 : Window 36 36 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_136
private theorem winBackIIIb1_36_141 : Window 36 36 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_141
private theorem winBackIIIb1_36_146 : Window 36 36 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_146
private theorem winBackIIIb1_36_151 : Window 36 36 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_151
private theorem winBackIIIb1_36_156 : Window 36 36 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_156
private theorem winBackIIIb1_36_161 : Window 36 36 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_161
private theorem winBackIIIb1_36_166 : Window 36 36 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_36_166
private theorem winBackIIIb1_37_131 : Window 37 37 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_131
private theorem winBackIIIb1_37_136 : Window 37 37 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_136
private theorem winBackIIIb1_37_141 : Window 37 37 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_141
private theorem winBackIIIb1_37_146 : Window 37 37 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_146
private theorem winBackIIIb1_37_151 : Window 37 37 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_151
private theorem winBackIIIb1_37_156 : Window 37 37 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_156
private theorem winBackIIIb1_37_161 : Window 37 37 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_161
private theorem winBackIIIb1_37_166 : Window 37 37 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_37_166
private theorem winBackIIIb1_38_131 : Window 38 38 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_131
private theorem winBackIIIb1_38_136 : Window 38 38 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_136
private theorem winBackIIIb1_38_141 : Window 38 38 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_141
private theorem winBackIIIb1_38_146 : Window 38 38 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_146
private theorem winBackIIIb1_38_151 : Window 38 38 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_151
private theorem winBackIIIb1_38_156 : Window 38 38 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_156
private theorem winBackIIIb1_38_161 : Window 38 38 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_161
private theorem winBackIIIb1_38_166 : Window 38 38 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_38_166
private theorem winBackIIIb1_39_131 : Window 39 39 10 131 135 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_131
private theorem winBackIIIb1_39_136 : Window 39 39 10 136 140 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_136
private theorem winBackIIIb1_39_141 : Window 39 39 10 141 145 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_141
private theorem winBackIIIb1_39_146 : Window 39 39 10 146 150 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_146
private theorem winBackIIIb1_39_151 : Window 39 39 10 151 155 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_151
private theorem winBackIIIb1_39_156 : Window 39 39 10 156 160 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_156
private theorem winBackIIIb1_39_161 : Window 39 39 10 161 165 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_161
private theorem winBackIIIb1_39_166 : Window 39 39 10 166 170 4880 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb1_39_166
private theorem wBackIIIb1 : Window 12 39 10 131 170 4880 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_12_131 winBackIIIb1_12_136) (windowJ winBackIIIb1_12_141 winBackIIIb1_12_146)) (windowJ (windowJ winBackIIIb1_12_151 winBackIIIb1_12_156) (windowJ winBackIIIb1_12_161 winBackIIIb1_12_166))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_13_131 winBackIIIb1_13_136) (windowJ winBackIIIb1_13_141 winBackIIIb1_13_146)) (windowJ (windowJ winBackIIIb1_13_151 winBackIIIb1_13_156) (windowJ winBackIIIb1_13_161 winBackIIIb1_13_166))) (windowJ (windowJ (windowJ winBackIIIb1_14_131 winBackIIIb1_14_136) (windowJ winBackIIIb1_14_141 winBackIIIb1_14_146)) (windowJ (windowJ winBackIIIb1_14_151 winBackIIIb1_14_156) (windowJ winBackIIIb1_14_161 winBackIIIb1_14_166))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_15_131 winBackIIIb1_15_136) (windowJ winBackIIIb1_15_141 winBackIIIb1_15_146)) (windowJ (windowJ winBackIIIb1_15_151 winBackIIIb1_15_156) (windowJ winBackIIIb1_15_161 winBackIIIb1_15_166))) (windowJ (windowJ (windowJ winBackIIIb1_16_131 winBackIIIb1_16_136) (windowJ winBackIIIb1_16_141 winBackIIIb1_16_146)) (windowJ (windowJ winBackIIIb1_16_151 winBackIIIb1_16_156) (windowJ winBackIIIb1_16_161 winBackIIIb1_16_166)))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_17_131 winBackIIIb1_17_136) (windowJ winBackIIIb1_17_141 winBackIIIb1_17_146)) (windowJ (windowJ winBackIIIb1_17_151 winBackIIIb1_17_156) (windowJ winBackIIIb1_17_161 winBackIIIb1_17_166))) (windowJ (windowJ (windowJ winBackIIIb1_18_131 winBackIIIb1_18_136) (windowJ winBackIIIb1_18_141 winBackIIIb1_18_146)) (windowJ (windowJ winBackIIIb1_18_151 winBackIIIb1_18_156) (windowJ winBackIIIb1_18_161 winBackIIIb1_18_166)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_19_131 winBackIIIb1_19_136) (windowJ winBackIIIb1_19_141 winBackIIIb1_19_146)) (windowJ (windowJ winBackIIIb1_19_151 winBackIIIb1_19_156) (windowJ winBackIIIb1_19_161 winBackIIIb1_19_166))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_20_131 winBackIIIb1_20_136) (windowJ winBackIIIb1_20_141 winBackIIIb1_20_146)) (windowJ (windowJ winBackIIIb1_20_151 winBackIIIb1_20_156) (windowJ winBackIIIb1_20_161 winBackIIIb1_20_166))) (windowJ (windowJ (windowJ winBackIIIb1_21_131 winBackIIIb1_21_136) (windowJ winBackIIIb1_21_141 winBackIIIb1_21_146)) (windowJ (windowJ winBackIIIb1_21_151 winBackIIIb1_21_156) (windowJ winBackIIIb1_21_161 winBackIIIb1_21_166))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_22_131 winBackIIIb1_22_136) (windowJ winBackIIIb1_22_141 winBackIIIb1_22_146)) (windowJ (windowJ winBackIIIb1_22_151 winBackIIIb1_22_156) (windowJ winBackIIIb1_22_161 winBackIIIb1_22_166))) (windowJ (windowJ (windowJ winBackIIIb1_23_131 winBackIIIb1_23_136) (windowJ winBackIIIb1_23_141 winBackIIIb1_23_146)) (windowJ (windowJ winBackIIIb1_23_151 winBackIIIb1_23_156) (windowJ winBackIIIb1_23_161 winBackIIIb1_23_166)))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_24_131 winBackIIIb1_24_136) (windowJ winBackIIIb1_24_141 winBackIIIb1_24_146)) (windowJ (windowJ winBackIIIb1_24_151 winBackIIIb1_24_156) (windowJ winBackIIIb1_24_161 winBackIIIb1_24_166))) (windowJ (windowJ (windowJ winBackIIIb1_25_131 winBackIIIb1_25_136) (windowJ winBackIIIb1_25_141 winBackIIIb1_25_146)) (windowJ (windowJ winBackIIIb1_25_151 winBackIIIb1_25_156) (windowJ winBackIIIb1_25_161 winBackIIIb1_25_166))))))) (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_26_131 winBackIIIb1_26_136) (windowJ winBackIIIb1_26_141 winBackIIIb1_26_146)) (windowJ (windowJ winBackIIIb1_26_151 winBackIIIb1_26_156) (windowJ winBackIIIb1_26_161 winBackIIIb1_26_166))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_27_131 winBackIIIb1_27_136) (windowJ winBackIIIb1_27_141 winBackIIIb1_27_146)) (windowJ (windowJ winBackIIIb1_27_151 winBackIIIb1_27_156) (windowJ winBackIIIb1_27_161 winBackIIIb1_27_166))) (windowJ (windowJ (windowJ winBackIIIb1_28_131 winBackIIIb1_28_136) (windowJ winBackIIIb1_28_141 winBackIIIb1_28_146)) (windowJ (windowJ winBackIIIb1_28_151 winBackIIIb1_28_156) (windowJ winBackIIIb1_28_161 winBackIIIb1_28_166))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_29_131 winBackIIIb1_29_136) (windowJ winBackIIIb1_29_141 winBackIIIb1_29_146)) (windowJ (windowJ winBackIIIb1_29_151 winBackIIIb1_29_156) (windowJ winBackIIIb1_29_161 winBackIIIb1_29_166))) (windowJ (windowJ (windowJ winBackIIIb1_30_131 winBackIIIb1_30_136) (windowJ winBackIIIb1_30_141 winBackIIIb1_30_146)) (windowJ (windowJ winBackIIIb1_30_151 winBackIIIb1_30_156) (windowJ winBackIIIb1_30_161 winBackIIIb1_30_166)))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_31_131 winBackIIIb1_31_136) (windowJ winBackIIIb1_31_141 winBackIIIb1_31_146)) (windowJ (windowJ winBackIIIb1_31_151 winBackIIIb1_31_156) (windowJ winBackIIIb1_31_161 winBackIIIb1_31_166))) (windowJ (windowJ (windowJ winBackIIIb1_32_131 winBackIIIb1_32_136) (windowJ winBackIIIb1_32_141 winBackIIIb1_32_146)) (windowJ (windowJ winBackIIIb1_32_151 winBackIIIb1_32_156) (windowJ winBackIIIb1_32_161 winBackIIIb1_32_166)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_33_131 winBackIIIb1_33_136) (windowJ winBackIIIb1_33_141 winBackIIIb1_33_146)) (windowJ (windowJ winBackIIIb1_33_151 winBackIIIb1_33_156) (windowJ winBackIIIb1_33_161 winBackIIIb1_33_166))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_34_131 winBackIIIb1_34_136) (windowJ winBackIIIb1_34_141 winBackIIIb1_34_146)) (windowJ (windowJ winBackIIIb1_34_151 winBackIIIb1_34_156) (windowJ winBackIIIb1_34_161 winBackIIIb1_34_166))) (windowJ (windowJ (windowJ winBackIIIb1_35_131 winBackIIIb1_35_136) (windowJ winBackIIIb1_35_141 winBackIIIb1_35_146)) (windowJ (windowJ winBackIIIb1_35_151 winBackIIIb1_35_156) (windowJ winBackIIIb1_35_161 winBackIIIb1_35_166))))) (windowS (windowS (windowJ (windowJ (windowJ winBackIIIb1_36_131 winBackIIIb1_36_136) (windowJ winBackIIIb1_36_141 winBackIIIb1_36_146)) (windowJ (windowJ winBackIIIb1_36_151 winBackIIIb1_36_156) (windowJ winBackIIIb1_36_161 winBackIIIb1_36_166))) (windowJ (windowJ (windowJ winBackIIIb1_37_131 winBackIIIb1_37_136) (windowJ winBackIIIb1_37_141 winBackIIIb1_37_146)) (windowJ (windowJ winBackIIIb1_37_151 winBackIIIb1_37_156) (windowJ winBackIIIb1_37_161 winBackIIIb1_37_166)))) (windowS (windowJ (windowJ (windowJ winBackIIIb1_38_131 winBackIIIb1_38_136) (windowJ winBackIIIb1_38_141 winBackIIIb1_38_146)) (windowJ (windowJ winBackIIIb1_38_151 winBackIIIb1_38_156) (windowJ winBackIIIb1_38_161 winBackIIIb1_38_166))) (windowJ (windowJ (windowJ winBackIIIb1_39_131 winBackIIIb1_39_136) (windowJ winBackIIIb1_39_141 winBackIIIb1_39_146)) (windowJ (windowJ winBackIIIb1_39_151 winBackIIIb1_39_156) (windowJ winBackIIIb1_39_161 winBackIIIb1_39_166))))))))
private theorem leafBackIIIb1_101 : Branch 12 131 10 4880 170 101 110 :=
  leaf (z:=53222) (d:=680) (g:=3340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb1_111 : Branch 12 131 10 4880 170 111 127 :=
  leaf (z:=53222) (d:=580) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb1_128 : Branch 12 131 10 4880 170 128 146 :=
  leaf (z:=53222) (d:=410) (g:=4690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb1_147 : Branch 12 131 10 4880 170 147 160 :=
  leaf (z:=53222) (d:=220) (g:=5640) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb1_161 : Branch 12 131 10 4880 170 161 169 :=
  leaf (z:=53222) (d:=80) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb1_170 : Branch 12 131 10 4880 170 170 170 :=
  leaf (z:=53222) (d:=0) (g:=6780) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIIb1 : Cover 12 39 10 131 170 0 := cover wBackIIIb1 (join (join leafBackIIIb1_101 (join leafBackIIIb1_111 leafBackIIIb1_128)) (join leafBackIIIb1_147 (join leafBackIIIb1_161 leafBackIIIb1_170)))
private theorem winBackIIIb2_12_171 : Window 12 12 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_12_171
private theorem winBackIIIb2_12_176 : Window 12 12 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_12_176
private theorem winBackIIIb2_12_181 : Window 12 12 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_12_181
private theorem winBackIIIb2_13_171 : Window 13 13 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_13_171
private theorem winBackIIIb2_13_176 : Window 13 13 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_13_176
private theorem winBackIIIb2_13_181 : Window 13 13 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_13_181
private theorem winBackIIIb2_14_171 : Window 14 14 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_14_171
private theorem winBackIIIb2_14_176 : Window 14 14 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_14_176
private theorem winBackIIIb2_14_181 : Window 14 14 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_14_181
private theorem winBackIIIb2_15_171 : Window 15 15 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_15_171
private theorem winBackIIIb2_15_176 : Window 15 15 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_15_176
private theorem winBackIIIb2_15_181 : Window 15 15 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_15_181
private theorem winBackIIIb2_16_171 : Window 16 16 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_16_171
private theorem winBackIIIb2_16_176 : Window 16 16 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_16_176
private theorem winBackIIIb2_16_181 : Window 16 16 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_16_181
private theorem winBackIIIb2_17_171 : Window 17 17 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_17_171
private theorem winBackIIIb2_17_176 : Window 17 17 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_17_176
private theorem winBackIIIb2_17_181 : Window 17 17 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_17_181
private theorem winBackIIIb2_18_171 : Window 18 18 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_18_171
private theorem winBackIIIb2_18_176 : Window 18 18 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_18_176
private theorem winBackIIIb2_18_181 : Window 18 18 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_18_181
private theorem winBackIIIb2_19_171 : Window 19 19 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_19_171
private theorem winBackIIIb2_19_176 : Window 19 19 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_19_176
private theorem winBackIIIb2_19_181 : Window 19 19 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_19_181
private theorem winBackIIIb2_20_171 : Window 20 20 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_20_171
private theorem winBackIIIb2_20_176 : Window 20 20 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_20_176
private theorem winBackIIIb2_20_181 : Window 20 20 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_20_181
private theorem winBackIIIb2_21_171 : Window 21 21 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_21_171
private theorem winBackIIIb2_21_176 : Window 21 21 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_21_176
private theorem winBackIIIb2_21_181 : Window 21 21 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_21_181
private theorem winBackIIIb2_22_171 : Window 22 22 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_22_171
private theorem winBackIIIb2_22_176 : Window 22 22 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_22_176
private theorem winBackIIIb2_22_181 : Window 22 22 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_22_181
private theorem winBackIIIb2_23_171 : Window 23 23 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_23_171
private theorem winBackIIIb2_23_176 : Window 23 23 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_23_176
private theorem winBackIIIb2_23_181 : Window 23 23 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_23_181
private theorem winBackIIIb2_24_171 : Window 24 24 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_24_171
private theorem winBackIIIb2_24_176 : Window 24 24 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_24_176
private theorem winBackIIIb2_24_181 : Window 24 24 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_24_181
private theorem winBackIIIb2_25_171 : Window 25 25 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_25_171
private theorem winBackIIIb2_25_176 : Window 25 25 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_25_176
private theorem winBackIIIb2_25_181 : Window 25 25 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_25_181
private theorem winBackIIIb2_26_171 : Window 26 26 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_26_171
private theorem winBackIIIb2_26_176 : Window 26 26 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_26_176
private theorem winBackIIIb2_26_181 : Window 26 26 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_26_181
private theorem winBackIIIb2_27_171 : Window 27 27 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_27_171
private theorem winBackIIIb2_27_176 : Window 27 27 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_27_176
private theorem winBackIIIb2_27_181 : Window 27 27 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_27_181
private theorem winBackIIIb2_28_171 : Window 28 28 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_28_171
private theorem winBackIIIb2_28_176 : Window 28 28 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_28_176
private theorem winBackIIIb2_28_181 : Window 28 28 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_28_181
private theorem winBackIIIb2_29_171 : Window 29 29 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_29_171
private theorem winBackIIIb2_29_176 : Window 29 29 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_29_176
private theorem winBackIIIb2_29_181 : Window 29 29 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_29_181
private theorem winBackIIIb2_30_171 : Window 30 30 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_30_171
private theorem winBackIIIb2_30_176 : Window 30 30 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_30_176
private theorem winBackIIIb2_30_181 : Window 30 30 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_30_181
private theorem winBackIIIb2_31_171 : Window 31 31 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_31_171
private theorem winBackIIIb2_31_176 : Window 31 31 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_31_176
private theorem winBackIIIb2_31_181 : Window 31 31 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_31_181
private theorem winBackIIIb2_32_171 : Window 32 32 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_32_171
private theorem winBackIIIb2_32_176 : Window 32 32 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_32_176
private theorem winBackIIIb2_32_181 : Window 32 32 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_32_181
private theorem winBackIIIb2_33_171 : Window 33 33 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_33_171
private theorem winBackIIIb2_33_176 : Window 33 33 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_33_176
private theorem winBackIIIb2_33_181 : Window 33 33 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_33_181
private theorem winBackIIIb2_34_171 : Window 34 34 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_34_171
private theorem winBackIIIb2_34_176 : Window 34 34 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_34_176
private theorem winBackIIIb2_34_181 : Window 34 34 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_34_181
private theorem winBackIIIb2_35_171 : Window 35 35 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_35_171
private theorem winBackIIIb2_35_176 : Window 35 35 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_35_176
private theorem winBackIIIb2_35_181 : Window 35 35 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_35_181
private theorem winBackIIIb2_36_171 : Window 36 36 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_36_171
private theorem winBackIIIb2_36_176 : Window 36 36 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_36_176
private theorem winBackIIIb2_36_181 : Window 36 36 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_36_181
private theorem winBackIIIb2_37_171 : Window 37 37 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_37_171
private theorem winBackIIIb2_37_176 : Window 37 37 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_37_176
private theorem winBackIIIb2_37_181 : Window 37 37 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_37_181
private theorem winBackIIIb2_38_171 : Window 38 38 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_38_171
private theorem winBackIIIb2_38_176 : Window 38 38 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_38_176
private theorem winBackIIIb2_38_181 : Window 38 38 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_38_181
private theorem winBackIIIb2_39_171 : Window 39 39 10 171 175 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_39_171
private theorem winBackIIIb2_39_176 : Window 39 39 10 176 180 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_39_176
private theorem winBackIIIb2_39_181 : Window 39 39 10 181 181 4457 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIIIb2_39_181
private theorem wBackIIIb2 : Window 12 39 10 171 181 4457 :=
  (windowS (windowS (windowS (windowS (windowJ winBackIIIb2_12_171 (windowJ winBackIIIb2_12_176 winBackIIIb2_12_181)) (windowS (windowJ winBackIIIb2_13_171 (windowJ winBackIIIb2_13_176 winBackIIIb2_13_181)) (windowJ winBackIIIb2_14_171 (windowJ winBackIIIb2_14_176 winBackIIIb2_14_181)))) (windowS (windowS (windowJ winBackIIIb2_15_171 (windowJ winBackIIIb2_15_176 winBackIIIb2_15_181)) (windowJ winBackIIIb2_16_171 (windowJ winBackIIIb2_16_176 winBackIIIb2_16_181))) (windowS (windowJ winBackIIIb2_17_171 (windowJ winBackIIIb2_17_176 winBackIIIb2_17_181)) (windowJ winBackIIIb2_18_171 (windowJ winBackIIIb2_18_176 winBackIIIb2_18_181))))) (windowS (windowS (windowJ winBackIIIb2_19_171 (windowJ winBackIIIb2_19_176 winBackIIIb2_19_181)) (windowS (windowJ winBackIIIb2_20_171 (windowJ winBackIIIb2_20_176 winBackIIIb2_20_181)) (windowJ winBackIIIb2_21_171 (windowJ winBackIIIb2_21_176 winBackIIIb2_21_181)))) (windowS (windowS (windowJ winBackIIIb2_22_171 (windowJ winBackIIIb2_22_176 winBackIIIb2_22_181)) (windowJ winBackIIIb2_23_171 (windowJ winBackIIIb2_23_176 winBackIIIb2_23_181))) (windowS (windowJ winBackIIIb2_24_171 (windowJ winBackIIIb2_24_176 winBackIIIb2_24_181)) (windowJ winBackIIIb2_25_171 (windowJ winBackIIIb2_25_176 winBackIIIb2_25_181)))))) (windowS (windowS (windowS (windowJ winBackIIIb2_26_171 (windowJ winBackIIIb2_26_176 winBackIIIb2_26_181)) (windowS (windowJ winBackIIIb2_27_171 (windowJ winBackIIIb2_27_176 winBackIIIb2_27_181)) (windowJ winBackIIIb2_28_171 (windowJ winBackIIIb2_28_176 winBackIIIb2_28_181)))) (windowS (windowS (windowJ winBackIIIb2_29_171 (windowJ winBackIIIb2_29_176 winBackIIIb2_29_181)) (windowJ winBackIIIb2_30_171 (windowJ winBackIIIb2_30_176 winBackIIIb2_30_181))) (windowS (windowJ winBackIIIb2_31_171 (windowJ winBackIIIb2_31_176 winBackIIIb2_31_181)) (windowJ winBackIIIb2_32_171 (windowJ winBackIIIb2_32_176 winBackIIIb2_32_181))))) (windowS (windowS (windowJ winBackIIIb2_33_171 (windowJ winBackIIIb2_33_176 winBackIIIb2_33_181)) (windowS (windowJ winBackIIIb2_34_171 (windowJ winBackIIIb2_34_176 winBackIIIb2_34_181)) (windowJ winBackIIIb2_35_171 (windowJ winBackIIIb2_35_176 winBackIIIb2_35_181)))) (windowS (windowS (windowJ winBackIIIb2_36_171 (windowJ winBackIIIb2_36_176 winBackIIIb2_36_181)) (windowJ winBackIIIb2_37_171 (windowJ winBackIIIb2_37_176 winBackIIIb2_37_181))) (windowS (windowJ winBackIIIb2_38_171 (windowJ winBackIIIb2_38_176 winBackIIIb2_38_181)) (windowJ winBackIIIb2_39_171 (windowJ winBackIIIb2_39_176 winBackIIIb2_39_181)))))))
private theorem leafBackIIIb2_101 : Branch 12 171 10 4457 181 101 131 :=
  leaf (z:=110729) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb2_132 : Branch 12 171 10 4457 181 132 164 :=
  leaf (z:=110729) (d:=480) (g:=4780) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIIIb2_165 : Branch 12 171 10 4457 181 165 181 :=
  leaf (z:=110729) (d:=150) (g:=6430) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIIIb2 : Cover 12 39 10 171 181 0 := cover wBackIIIb2 (join leafBackIIIb2_101 (join leafBackIIIb2_132 leafBackIIIb2_165))
theorem certifiedBackIIIb : Cover 12 39 10 101 181 0 := (merge cBackIIIb0 (merge cBackIIIb1 cBackIIIb2))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

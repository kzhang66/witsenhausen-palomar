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
theorem checkBackIII0_0_101 : ∀ u : Fin 5, Verify 0 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_0_106 : ∀ u : Fin 5, Verify 0 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_0_111 : ∀ u : Fin 5, Verify 0 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_1_101 : ∀ u : Fin 5, Verify 1 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_1_106 : ∀ u : Fin 5, Verify 1 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_1_111 : ∀ u : Fin 5, Verify 1 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_2_101 : ∀ u : Fin 5, Verify 2 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_2_106 : ∀ u : Fin 5, Verify 2 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_2_111 : ∀ u : Fin 5, Verify 2 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_3_101 : ∀ u : Fin 5, Verify 3 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_3_106 : ∀ u : Fin 5, Verify 3 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_3_111 : ∀ u : Fin 5, Verify 3 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_4_101 : ∀ u : Fin 5, Verify 4 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_4_106 : ∀ u : Fin 5, Verify 4 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 106 5 4874 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII0_4_111 : ∀ u : Fin 5, Verify 4 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_5_101 : ∀ u : Fin 5, Verify 5 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_5_106 : ∀ u : Fin 5, Verify 5 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_5_111 : ∀ u : Fin 5, Verify 5 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_6_101 : ∀ u : Fin 5, Verify 6 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_6_106 : ∀ u : Fin 5, Verify 6 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_6_111 : ∀ u : Fin 5, Verify 6 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_7_101 : ∀ u : Fin 5, Verify 7 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_7_106 : ∀ u : Fin 5, Verify 7 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_7_111 : ∀ u : Fin 5, Verify 7 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_8_101 : ∀ u : Fin 5, Verify 8 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_8_106 : ∀ u : Fin 5, Verify 8 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_8_111 : ∀ u : Fin 5, Verify 8 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_9_101 : ∀ u : Fin 5, Verify 9 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 101 5 4874 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII0_9_106 : ∀ u : Fin 5, Verify 9 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_9_111 : ∀ u : Fin 5, Verify 9 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_10_101 : ∀ u : Fin 5, Verify 10 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_10_106 : ∀ u : Fin 5, Verify 10 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_10_111 : ∀ u : Fin 5, Verify 10 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 111 5 4874 (by decide +kernel)
theorem checkBackIII0_11_101 : ∀ u : Fin 5, Verify 11 10 (101+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (101+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (101+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 101 5 4874 (by decide +kernel)
theorem checkBackIII0_11_106 : ∀ u : Fin 5, Verify 11 10 (106+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (106+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (106+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 106 5 4874 (by decide +kernel)
theorem checkBackIII0_11_111 : ∀ u : Fin 5, Verify 11 10 (111+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (111+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (111+u.val)) 4874 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 111 5 4874 (by decide +kernel)
theorem checkBackIII1_0_116 : ∀ u : Fin 5, Verify 0 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_0_121 : ∀ u : Fin 5, Verify 0 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_0_126 : ∀ u : Fin 5, Verify 0 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_0_131 : ∀ u : Fin 5, Verify 0 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_0_136 : ∀ u : Fin 5, Verify 0 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_1_116 : ∀ u : Fin 5, Verify 1 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 116 5 4750 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII1_1_121 : ∀ u : Fin 5, Verify 1 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_1_126 : ∀ u : Fin 5, Verify 1 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_1_131 : ∀ u : Fin 5, Verify 1 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_1_136 : ∀ u : Fin 5, Verify 1 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_2_116 : ∀ u : Fin 5, Verify 2 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_2_121 : ∀ u : Fin 5, Verify 2 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_2_126 : ∀ u : Fin 5, Verify 2 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_2_131 : ∀ u : Fin 5, Verify 2 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_2_136 : ∀ u : Fin 5, Verify 2 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_3_116 : ∀ u : Fin 5, Verify 3 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_3_121 : ∀ u : Fin 5, Verify 3 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_3_126 : ∀ u : Fin 5, Verify 3 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_3_131 : ∀ u : Fin 5, Verify 3 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_3_136 : ∀ u : Fin 5, Verify 3 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 136 5 4750 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII1_4_116 : ∀ u : Fin 5, Verify 4 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_4_121 : ∀ u : Fin 5, Verify 4 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_4_126 : ∀ u : Fin 5, Verify 4 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_4_131 : ∀ u : Fin 5, Verify 4 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_4_136 : ∀ u : Fin 5, Verify 4 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_5_116 : ∀ u : Fin 5, Verify 5 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_5_121 : ∀ u : Fin 5, Verify 5 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_5_126 : ∀ u : Fin 5, Verify 5 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_5_131 : ∀ u : Fin 5, Verify 5 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_5_136 : ∀ u : Fin 5, Verify 5 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_6_116 : ∀ u : Fin 5, Verify 6 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_6_121 : ∀ u : Fin 5, Verify 6 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_6_126 : ∀ u : Fin 5, Verify 6 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_6_131 : ∀ u : Fin 5, Verify 6 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 131 5 4750 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII1_6_136 : ∀ u : Fin 5, Verify 6 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_7_116 : ∀ u : Fin 5, Verify 7 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_7_121 : ∀ u : Fin 5, Verify 7 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_7_126 : ∀ u : Fin 5, Verify 7 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_7_131 : ∀ u : Fin 5, Verify 7 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_7_136 : ∀ u : Fin 5, Verify 7 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_8_116 : ∀ u : Fin 5, Verify 8 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_8_121 : ∀ u : Fin 5, Verify 8 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_8_126 : ∀ u : Fin 5, Verify 8 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_8_131 : ∀ u : Fin 5, Verify 8 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_8_136 : ∀ u : Fin 5, Verify 8 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_9_116 : ∀ u : Fin 5, Verify 9 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_9_121 : ∀ u : Fin 5, Verify 9 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_9_126 : ∀ u : Fin 5, Verify 9 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 126 5 4750 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII1_9_131 : ∀ u : Fin 5, Verify 9 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_9_136 : ∀ u : Fin 5, Verify 9 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_10_116 : ∀ u : Fin 5, Verify 10 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_10_121 : ∀ u : Fin 5, Verify 10 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_10_126 : ∀ u : Fin 5, Verify 10 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_10_131 : ∀ u : Fin 5, Verify 10 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_10_136 : ∀ u : Fin 5, Verify 10 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 136 5 4750 (by decide +kernel)
theorem checkBackIII1_11_116 : ∀ u : Fin 5, Verify 11 10 (116+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (116+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (116+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 116 5 4750 (by decide +kernel)
theorem checkBackIII1_11_121 : ∀ u : Fin 5, Verify 11 10 (121+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (121+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (121+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 121 5 4750 (by decide +kernel)
theorem checkBackIII1_11_126 : ∀ u : Fin 5, Verify 11 10 (126+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (126+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (126+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 126 5 4750 (by decide +kernel)
theorem checkBackIII1_11_131 : ∀ u : Fin 5, Verify 11 10 (131+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (131+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (131+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 131 5 4750 (by decide +kernel)
theorem checkBackIII1_11_136 : ∀ u : Fin 5, Verify 11 10 (136+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (136+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (136+u.val)) 4750 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 136 5 4750 (by decide +kernel)
theorem checkBackIII2_0_141 : ∀ u : Fin 5, Verify 0 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_0_146 : ∀ u : Fin 5, Verify 0 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 146 5 4588 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII2_0_151 : ∀ u : Fin 5, Verify 0 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_0_156 : ∀ u : Fin 5, Verify 0 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_0_161 : ∀ u : Fin 5, Verify 0 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_1_141 : ∀ u : Fin 5, Verify 1 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_1_146 : ∀ u : Fin 5, Verify 1 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_1_151 : ∀ u : Fin 5, Verify 1 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_1_156 : ∀ u : Fin 5, Verify 1 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_1_161 : ∀ u : Fin 5, Verify 1 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_2_141 : ∀ u : Fin 5, Verify 2 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_2_146 : ∀ u : Fin 5, Verify 2 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_2_151 : ∀ u : Fin 5, Verify 2 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_2_156 : ∀ u : Fin 5, Verify 2 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_2_161 : ∀ u : Fin 5, Verify 2 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_3_141 : ∀ u : Fin 5, Verify 3 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 141 5 4588 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII2_3_146 : ∀ u : Fin 5, Verify 3 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_3_151 : ∀ u : Fin 5, Verify 3 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_3_156 : ∀ u : Fin 5, Verify 3 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_3_161 : ∀ u : Fin 5, Verify 3 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_4_141 : ∀ u : Fin 5, Verify 4 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_4_146 : ∀ u : Fin 5, Verify 4 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_4_151 : ∀ u : Fin 5, Verify 4 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_4_156 : ∀ u : Fin 5, Verify 4 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_4_161 : ∀ u : Fin 5, Verify 4 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_5_141 : ∀ u : Fin 5, Verify 5 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_5_146 : ∀ u : Fin 5, Verify 5 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_5_151 : ∀ u : Fin 5, Verify 5 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_5_156 : ∀ u : Fin 5, Verify 5 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_5_161 : ∀ u : Fin 5, Verify 5 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 161 5 4588 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII2_6_141 : ∀ u : Fin 5, Verify 6 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_6_146 : ∀ u : Fin 5, Verify 6 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_6_151 : ∀ u : Fin 5, Verify 6 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_6_156 : ∀ u : Fin 5, Verify 6 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_6_161 : ∀ u : Fin 5, Verify 6 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_7_141 : ∀ u : Fin 5, Verify 7 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_7_146 : ∀ u : Fin 5, Verify 7 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_7_151 : ∀ u : Fin 5, Verify 7 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_7_156 : ∀ u : Fin 5, Verify 7 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_7_161 : ∀ u : Fin 5, Verify 7 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_8_141 : ∀ u : Fin 5, Verify 8 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_8_146 : ∀ u : Fin 5, Verify 8 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_8_151 : ∀ u : Fin 5, Verify 8 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_8_156 : ∀ u : Fin 5, Verify 8 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 156 5 4588 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII2_8_161 : ∀ u : Fin 5, Verify 8 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_9_141 : ∀ u : Fin 5, Verify 9 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_9_146 : ∀ u : Fin 5, Verify 9 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_9_151 : ∀ u : Fin 5, Verify 9 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_9_156 : ∀ u : Fin 5, Verify 9 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_9_161 : ∀ u : Fin 5, Verify 9 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_10_141 : ∀ u : Fin 5, Verify 10 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_10_146 : ∀ u : Fin 5, Verify 10 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_10_151 : ∀ u : Fin 5, Verify 10 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 151 5 4588 (by decide +kernel)
theorem checkBackIII2_10_156 : ∀ u : Fin 5, Verify 10 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_10_161 : ∀ u : Fin 5, Verify 10 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 161 5 4588 (by decide +kernel)
theorem checkBackIII2_11_141 : ∀ u : Fin 5, Verify 11 10 (141+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (141+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (141+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 141 5 4588 (by decide +kernel)
theorem checkBackIII2_11_146 : ∀ u : Fin 5, Verify 11 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (146+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 146 5 4588 (by decide +kernel)
theorem checkBackIII2_11_151 : ∀ u : Fin 5, Verify 11 10 (151+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (151+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 151 5 4588 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII2_11_156 : ∀ u : Fin 5, Verify 11 10 (156+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (156+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 156 5 4588 (by decide +kernel)
theorem checkBackIII2_11_161 : ∀ u : Fin 5, Verify 11 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (161+u.val)) 4588 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 161 5 4588 (by decide +kernel)
theorem checkBackIII3_0_166 : ∀ u : Fin 5, Verify 0 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_0_171 : ∀ u : Fin 5, Verify 0 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_0_176 : ∀ u : Fin 5, Verify 0 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_1_166 : ∀ u : Fin 5, Verify 1 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_1_171 : ∀ u : Fin 5, Verify 1 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_1_176 : ∀ u : Fin 5, Verify 1 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_2_166 : ∀ u : Fin 5, Verify 2 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_2_171 : ∀ u : Fin 5, Verify 2 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_2_176 : ∀ u : Fin 5, Verify 2 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_3_166 : ∀ u : Fin 5, Verify 3 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_3_171 : ∀ u : Fin 5, Verify 3 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_3_176 : ∀ u : Fin 5, Verify 3 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 176 5 4394 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII3_4_166 : ∀ u : Fin 5, Verify 4 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_4_171 : ∀ u : Fin 5, Verify 4 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_4_176 : ∀ u : Fin 5, Verify 4 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_5_166 : ∀ u : Fin 5, Verify 5 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_5_171 : ∀ u : Fin 5, Verify 5 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_5_176 : ∀ u : Fin 5, Verify 5 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_6_166 : ∀ u : Fin 5, Verify 6 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_6_171 : ∀ u : Fin 5, Verify 6 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_6_176 : ∀ u : Fin 5, Verify 6 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_7_166 : ∀ u : Fin 5, Verify 7 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_7_171 : ∀ u : Fin 5, Verify 7 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_7_176 : ∀ u : Fin 5, Verify 7 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_8_166 : ∀ u : Fin 5, Verify 8 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_8_171 : ∀ u : Fin 5, Verify 8 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 171 5 4394 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII3_8_176 : ∀ u : Fin 5, Verify 8 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_9_166 : ∀ u : Fin 5, Verify 9 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_9_171 : ∀ u : Fin 5, Verify 9 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_9_176 : ∀ u : Fin 5, Verify 9 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_10_166 : ∀ u : Fin 5, Verify 10 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_10_171 : ∀ u : Fin 5, Verify 10 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_10_176 : ∀ u : Fin 5, Verify 10 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 176 5 4394 (by decide +kernel)
theorem checkBackIII3_11_166 : ∀ u : Fin 5, Verify 11 10 (166+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (166+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (166+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 166 5 4394 (by decide +kernel)
theorem checkBackIII3_11_171 : ∀ u : Fin 5, Verify 11 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (171+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 171 5 4394 (by decide +kernel)
theorem checkBackIII3_11_176 : ∀ u : Fin 5, Verify 11 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (176+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 176 5 4394 (by decide +kernel)
theorem checkBackIII4_0_181 : ∀ u : Fin 1, Verify 0 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_1_181 : ∀ u : Fin 1, Verify 1 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_2_181 : ∀ u : Fin 1, Verify 2 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_3_181 : ∀ u : Fin 1, Verify 3 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 181 1 4210 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackIII4_4_181 : ∀ u : Fin 1, Verify 4 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_5_181 : ∀ u : Fin 1, Verify 5 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_6_181 : ∀ u : Fin 1, Verify 6 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_7_181 : ∀ u : Fin 1, Verify 7 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_8_181 : ∀ u : Fin 1, Verify 8 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_9_181 : ∀ u : Fin 1, Verify 9 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_10_181 : ∀ u : Fin 1, Verify 10 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 181 1 4210 (by decide +kernel)
theorem checkBackIII4_11_181 : ∀ u : Fin 1, Verify 11 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (181+u.val)) 4210 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 181 1 4210 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackIII0_0_101 : Window 0 0 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_0_101
private theorem winBackIII0_0_106 : Window 0 0 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_0_106
private theorem winBackIII0_0_111 : Window 0 0 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_0_111
private theorem winBackIII0_1_101 : Window 1 1 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_1_101
private theorem winBackIII0_1_106 : Window 1 1 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_1_106
private theorem winBackIII0_1_111 : Window 1 1 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_1_111
private theorem winBackIII0_2_101 : Window 2 2 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_2_101
private theorem winBackIII0_2_106 : Window 2 2 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_2_106
private theorem winBackIII0_2_111 : Window 2 2 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_2_111
private theorem winBackIII0_3_101 : Window 3 3 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_3_101
private theorem winBackIII0_3_106 : Window 3 3 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_3_106
private theorem winBackIII0_3_111 : Window 3 3 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_3_111
private theorem winBackIII0_4_101 : Window 4 4 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_4_101
private theorem winBackIII0_4_106 : Window 4 4 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_4_106
private theorem winBackIII0_4_111 : Window 4 4 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_4_111
private theorem winBackIII0_5_101 : Window 5 5 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_5_101
private theorem winBackIII0_5_106 : Window 5 5 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_5_106
private theorem winBackIII0_5_111 : Window 5 5 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_5_111
private theorem winBackIII0_6_101 : Window 6 6 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_6_101
private theorem winBackIII0_6_106 : Window 6 6 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_6_106
private theorem winBackIII0_6_111 : Window 6 6 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_6_111
private theorem winBackIII0_7_101 : Window 7 7 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_7_101
private theorem winBackIII0_7_106 : Window 7 7 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_7_106
private theorem winBackIII0_7_111 : Window 7 7 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_7_111
private theorem winBackIII0_8_101 : Window 8 8 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_8_101
private theorem winBackIII0_8_106 : Window 8 8 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_8_106
private theorem winBackIII0_8_111 : Window 8 8 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_8_111
private theorem winBackIII0_9_101 : Window 9 9 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_9_101
private theorem winBackIII0_9_106 : Window 9 9 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_9_106
private theorem winBackIII0_9_111 : Window 9 9 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_9_111
private theorem winBackIII0_10_101 : Window 10 10 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_10_101
private theorem winBackIII0_10_106 : Window 10 10 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_10_106
private theorem winBackIII0_10_111 : Window 10 10 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_10_111
private theorem winBackIII0_11_101 : Window 11 11 10 101 105 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_11_101
private theorem winBackIII0_11_106 : Window 11 11 10 106 110 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_11_106
private theorem winBackIII0_11_111 : Window 11 11 10 111 115 4874 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII0_11_111
private theorem wBackIII0 : Window 0 11 10 101 115 4874 :=
  (windowS (windowS (windowS (windowJ winBackIII0_0_101 (windowJ winBackIII0_0_106 winBackIII0_0_111)) (windowS (windowJ winBackIII0_1_101 (windowJ winBackIII0_1_106 winBackIII0_1_111)) (windowJ winBackIII0_2_101 (windowJ winBackIII0_2_106 winBackIII0_2_111)))) (windowS (windowJ winBackIII0_3_101 (windowJ winBackIII0_3_106 winBackIII0_3_111)) (windowS (windowJ winBackIII0_4_101 (windowJ winBackIII0_4_106 winBackIII0_4_111)) (windowJ winBackIII0_5_101 (windowJ winBackIII0_5_106 winBackIII0_5_111))))) (windowS (windowS (windowJ winBackIII0_6_101 (windowJ winBackIII0_6_106 winBackIII0_6_111)) (windowS (windowJ winBackIII0_7_101 (windowJ winBackIII0_7_106 winBackIII0_7_111)) (windowJ winBackIII0_8_101 (windowJ winBackIII0_8_106 winBackIII0_8_111)))) (windowS (windowJ winBackIII0_9_101 (windowJ winBackIII0_9_106 winBackIII0_9_111)) (windowS (windowJ winBackIII0_10_101 (windowJ winBackIII0_10_106 winBackIII0_10_111)) (windowJ winBackIII0_11_101 (windowJ winBackIII0_11_106 winBackIII0_11_111))))))
private theorem leafBackIII0_101 : Branch 0 101 10 4874 115 101 104 :=
  leaf (z:=15666) (d:=130) (g:=3992) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII0_105 : Branch 0 101 10 4874 115 105 110 :=
  leaf (z:=15666) (d:=90) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII0_111 : Branch 0 101 10 4874 115 111 115 :=
  leaf (z:=15666) (d:=30) (g:=4492) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIII0 : Cover 0 11 10 101 115 0 := cover wBackIII0 (join leafBackIII0_101 (join leafBackIII0_105 leafBackIII0_111))
private theorem winBackIII1_0_116 : Window 0 0 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_0_116
private theorem winBackIII1_0_121 : Window 0 0 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_0_121
private theorem winBackIII1_0_126 : Window 0 0 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_0_126
private theorem winBackIII1_0_131 : Window 0 0 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_0_131
private theorem winBackIII1_0_136 : Window 0 0 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_0_136
private theorem winBackIII1_1_116 : Window 1 1 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_1_116
private theorem winBackIII1_1_121 : Window 1 1 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_1_121
private theorem winBackIII1_1_126 : Window 1 1 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_1_126
private theorem winBackIII1_1_131 : Window 1 1 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_1_131
private theorem winBackIII1_1_136 : Window 1 1 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_1_136
private theorem winBackIII1_2_116 : Window 2 2 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_2_116
private theorem winBackIII1_2_121 : Window 2 2 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_2_121
private theorem winBackIII1_2_126 : Window 2 2 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_2_126
private theorem winBackIII1_2_131 : Window 2 2 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_2_131
private theorem winBackIII1_2_136 : Window 2 2 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_2_136
private theorem winBackIII1_3_116 : Window 3 3 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_3_116
private theorem winBackIII1_3_121 : Window 3 3 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_3_121
private theorem winBackIII1_3_126 : Window 3 3 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_3_126
private theorem winBackIII1_3_131 : Window 3 3 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_3_131
private theorem winBackIII1_3_136 : Window 3 3 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_3_136
private theorem winBackIII1_4_116 : Window 4 4 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_4_116
private theorem winBackIII1_4_121 : Window 4 4 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_4_121
private theorem winBackIII1_4_126 : Window 4 4 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_4_126
private theorem winBackIII1_4_131 : Window 4 4 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_4_131
private theorem winBackIII1_4_136 : Window 4 4 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_4_136
private theorem winBackIII1_5_116 : Window 5 5 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_5_116
private theorem winBackIII1_5_121 : Window 5 5 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_5_121
private theorem winBackIII1_5_126 : Window 5 5 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_5_126
private theorem winBackIII1_5_131 : Window 5 5 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_5_131
private theorem winBackIII1_5_136 : Window 5 5 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_5_136
private theorem winBackIII1_6_116 : Window 6 6 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_6_116
private theorem winBackIII1_6_121 : Window 6 6 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_6_121
private theorem winBackIII1_6_126 : Window 6 6 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_6_126
private theorem winBackIII1_6_131 : Window 6 6 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_6_131
private theorem winBackIII1_6_136 : Window 6 6 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_6_136
private theorem winBackIII1_7_116 : Window 7 7 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_7_116
private theorem winBackIII1_7_121 : Window 7 7 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_7_121
private theorem winBackIII1_7_126 : Window 7 7 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_7_126
private theorem winBackIII1_7_131 : Window 7 7 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_7_131
private theorem winBackIII1_7_136 : Window 7 7 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_7_136
private theorem winBackIII1_8_116 : Window 8 8 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_8_116
private theorem winBackIII1_8_121 : Window 8 8 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_8_121
private theorem winBackIII1_8_126 : Window 8 8 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_8_126
private theorem winBackIII1_8_131 : Window 8 8 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_8_131
private theorem winBackIII1_8_136 : Window 8 8 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_8_136
private theorem winBackIII1_9_116 : Window 9 9 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_9_116
private theorem winBackIII1_9_121 : Window 9 9 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_9_121
private theorem winBackIII1_9_126 : Window 9 9 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_9_126
private theorem winBackIII1_9_131 : Window 9 9 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_9_131
private theorem winBackIII1_9_136 : Window 9 9 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_9_136
private theorem winBackIII1_10_116 : Window 10 10 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_10_116
private theorem winBackIII1_10_121 : Window 10 10 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_10_121
private theorem winBackIII1_10_126 : Window 10 10 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_10_126
private theorem winBackIII1_10_131 : Window 10 10 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_10_131
private theorem winBackIII1_10_136 : Window 10 10 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_10_136
private theorem winBackIII1_11_116 : Window 11 11 10 116 120 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_11_116
private theorem winBackIII1_11_121 : Window 11 11 10 121 125 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_11_121
private theorem winBackIII1_11_126 : Window 11 11 10 126 130 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_11_126
private theorem winBackIII1_11_131 : Window 11 11 10 131 135 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_11_131
private theorem winBackIII1_11_136 : Window 11 11 10 136 140 4750 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII1_11_136
private theorem wBackIII1 : Window 0 11 10 116 140 4750 :=
  (windowS (windowS (windowS (windowJ (windowJ winBackIII1_0_116 winBackIII1_0_121) (windowJ winBackIII1_0_126 (windowJ winBackIII1_0_131 winBackIII1_0_136))) (windowS (windowJ (windowJ winBackIII1_1_116 winBackIII1_1_121) (windowJ winBackIII1_1_126 (windowJ winBackIII1_1_131 winBackIII1_1_136))) (windowJ (windowJ winBackIII1_2_116 winBackIII1_2_121) (windowJ winBackIII1_2_126 (windowJ winBackIII1_2_131 winBackIII1_2_136))))) (windowS (windowJ (windowJ winBackIII1_3_116 winBackIII1_3_121) (windowJ winBackIII1_3_126 (windowJ winBackIII1_3_131 winBackIII1_3_136))) (windowS (windowJ (windowJ winBackIII1_4_116 winBackIII1_4_121) (windowJ winBackIII1_4_126 (windowJ winBackIII1_4_131 winBackIII1_4_136))) (windowJ (windowJ winBackIII1_5_116 winBackIII1_5_121) (windowJ winBackIII1_5_126 (windowJ winBackIII1_5_131 winBackIII1_5_136)))))) (windowS (windowS (windowJ (windowJ winBackIII1_6_116 winBackIII1_6_121) (windowJ winBackIII1_6_126 (windowJ winBackIII1_6_131 winBackIII1_6_136))) (windowS (windowJ (windowJ winBackIII1_7_116 winBackIII1_7_121) (windowJ winBackIII1_7_126 (windowJ winBackIII1_7_131 winBackIII1_7_136))) (windowJ (windowJ winBackIII1_8_116 winBackIII1_8_121) (windowJ winBackIII1_8_126 (windowJ winBackIII1_8_131 winBackIII1_8_136))))) (windowS (windowJ (windowJ winBackIII1_9_116 winBackIII1_9_121) (windowJ winBackIII1_9_126 (windowJ winBackIII1_9_131 winBackIII1_9_136))) (windowS (windowJ (windowJ winBackIII1_10_116 winBackIII1_10_121) (windowJ winBackIII1_10_126 (windowJ winBackIII1_10_131 winBackIII1_10_136))) (windowJ (windowJ winBackIII1_11_116 winBackIII1_11_121) (windowJ winBackIII1_11_126 (windowJ winBackIII1_11_131 winBackIII1_11_136)))))))
private theorem leafBackIII1_101 : Branch 0 116 10 4750 140 101 102 :=
  leaf (z:=19656) (d:=380) (g:=3640) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII1_103 : Branch 0 116 10 4750 140 103 106 :=
  leaf (z:=19656) (d:=360) (g:=3740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII1_107 : Branch 0 116 10 4750 140 107 113 :=
  leaf (z:=19656) (d:=320) (g:=3940) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII1_114 : Branch 0 116 10 4750 140 114 122 :=
  leaf (z:=19656) (d:=250) (g:=4290) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII1_123 : Branch 0 116 10 4750 140 123 133 :=
  leaf (z:=19656) (d:=160) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII1_134 : Branch 0 116 10 4750 140 134 140 :=
  leaf (z:=19656) (d:=50) (g:=5290) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIII1 : Cover 0 11 10 116 140 0 := cover wBackIII1 (join (join leafBackIII1_101 (join leafBackIII1_103 leafBackIII1_107)) (join leafBackIII1_114 (join leafBackIII1_123 leafBackIII1_134)))
private theorem winBackIII2_0_141 : Window 0 0 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_0_141
private theorem winBackIII2_0_146 : Window 0 0 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_0_146
private theorem winBackIII2_0_151 : Window 0 0 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_0_151
private theorem winBackIII2_0_156 : Window 0 0 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_0_156
private theorem winBackIII2_0_161 : Window 0 0 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_0_161
private theorem winBackIII2_1_141 : Window 1 1 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_1_141
private theorem winBackIII2_1_146 : Window 1 1 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_1_146
private theorem winBackIII2_1_151 : Window 1 1 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_1_151
private theorem winBackIII2_1_156 : Window 1 1 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_1_156
private theorem winBackIII2_1_161 : Window 1 1 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_1_161
private theorem winBackIII2_2_141 : Window 2 2 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_2_141
private theorem winBackIII2_2_146 : Window 2 2 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_2_146
private theorem winBackIII2_2_151 : Window 2 2 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_2_151
private theorem winBackIII2_2_156 : Window 2 2 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_2_156
private theorem winBackIII2_2_161 : Window 2 2 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_2_161
private theorem winBackIII2_3_141 : Window 3 3 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_3_141
private theorem winBackIII2_3_146 : Window 3 3 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_3_146
private theorem winBackIII2_3_151 : Window 3 3 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_3_151
private theorem winBackIII2_3_156 : Window 3 3 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_3_156
private theorem winBackIII2_3_161 : Window 3 3 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_3_161
private theorem winBackIII2_4_141 : Window 4 4 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_4_141
private theorem winBackIII2_4_146 : Window 4 4 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_4_146
private theorem winBackIII2_4_151 : Window 4 4 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_4_151
private theorem winBackIII2_4_156 : Window 4 4 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_4_156
private theorem winBackIII2_4_161 : Window 4 4 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_4_161
private theorem winBackIII2_5_141 : Window 5 5 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_5_141
private theorem winBackIII2_5_146 : Window 5 5 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_5_146
private theorem winBackIII2_5_151 : Window 5 5 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_5_151
private theorem winBackIII2_5_156 : Window 5 5 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_5_156
private theorem winBackIII2_5_161 : Window 5 5 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_5_161
private theorem winBackIII2_6_141 : Window 6 6 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_6_141
private theorem winBackIII2_6_146 : Window 6 6 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_6_146
private theorem winBackIII2_6_151 : Window 6 6 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_6_151
private theorem winBackIII2_6_156 : Window 6 6 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_6_156
private theorem winBackIII2_6_161 : Window 6 6 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_6_161
private theorem winBackIII2_7_141 : Window 7 7 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_7_141
private theorem winBackIII2_7_146 : Window 7 7 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_7_146
private theorem winBackIII2_7_151 : Window 7 7 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_7_151
private theorem winBackIII2_7_156 : Window 7 7 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_7_156
private theorem winBackIII2_7_161 : Window 7 7 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_7_161
private theorem winBackIII2_8_141 : Window 8 8 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_8_141
private theorem winBackIII2_8_146 : Window 8 8 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_8_146
private theorem winBackIII2_8_151 : Window 8 8 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_8_151
private theorem winBackIII2_8_156 : Window 8 8 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_8_156
private theorem winBackIII2_8_161 : Window 8 8 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_8_161
private theorem winBackIII2_9_141 : Window 9 9 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_9_141
private theorem winBackIII2_9_146 : Window 9 9 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_9_146
private theorem winBackIII2_9_151 : Window 9 9 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_9_151
private theorem winBackIII2_9_156 : Window 9 9 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_9_156
private theorem winBackIII2_9_161 : Window 9 9 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_9_161
private theorem winBackIII2_10_141 : Window 10 10 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_10_141
private theorem winBackIII2_10_146 : Window 10 10 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_10_146
private theorem winBackIII2_10_151 : Window 10 10 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_10_151
private theorem winBackIII2_10_156 : Window 10 10 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_10_156
private theorem winBackIII2_10_161 : Window 10 10 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_10_161
private theorem winBackIII2_11_141 : Window 11 11 10 141 145 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_11_141
private theorem winBackIII2_11_146 : Window 11 11 10 146 150 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_11_146
private theorem winBackIII2_11_151 : Window 11 11 10 151 155 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_11_151
private theorem winBackIII2_11_156 : Window 11 11 10 156 160 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_11_156
private theorem winBackIII2_11_161 : Window 11 11 10 161 165 4588 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII2_11_161
private theorem wBackIII2 : Window 0 11 10 141 165 4588 :=
  (windowS (windowS (windowS (windowJ (windowJ winBackIII2_0_141 winBackIII2_0_146) (windowJ winBackIII2_0_151 (windowJ winBackIII2_0_156 winBackIII2_0_161))) (windowS (windowJ (windowJ winBackIII2_1_141 winBackIII2_1_146) (windowJ winBackIII2_1_151 (windowJ winBackIII2_1_156 winBackIII2_1_161))) (windowJ (windowJ winBackIII2_2_141 winBackIII2_2_146) (windowJ winBackIII2_2_151 (windowJ winBackIII2_2_156 winBackIII2_2_161))))) (windowS (windowJ (windowJ winBackIII2_3_141 winBackIII2_3_146) (windowJ winBackIII2_3_151 (windowJ winBackIII2_3_156 winBackIII2_3_161))) (windowS (windowJ (windowJ winBackIII2_4_141 winBackIII2_4_146) (windowJ winBackIII2_4_151 (windowJ winBackIII2_4_156 winBackIII2_4_161))) (windowJ (windowJ winBackIII2_5_141 winBackIII2_5_146) (windowJ winBackIII2_5_151 (windowJ winBackIII2_5_156 winBackIII2_5_161)))))) (windowS (windowS (windowJ (windowJ winBackIII2_6_141 winBackIII2_6_146) (windowJ winBackIII2_6_151 (windowJ winBackIII2_6_156 winBackIII2_6_161))) (windowS (windowJ (windowJ winBackIII2_7_141 winBackIII2_7_146) (windowJ winBackIII2_7_151 (windowJ winBackIII2_7_156 winBackIII2_7_161))) (windowJ (windowJ winBackIII2_8_141 winBackIII2_8_146) (windowJ winBackIII2_8_151 (windowJ winBackIII2_8_156 winBackIII2_8_161))))) (windowS (windowJ (windowJ winBackIII2_9_141 winBackIII2_9_146) (windowJ winBackIII2_9_151 (windowJ winBackIII2_9_156 winBackIII2_9_161))) (windowS (windowJ (windowJ winBackIII2_10_141 winBackIII2_10_146) (windowJ winBackIII2_10_151 (windowJ winBackIII2_10_156 winBackIII2_10_161))) (windowJ (windowJ winBackIII2_11_141 winBackIII2_11_146) (windowJ winBackIII2_11_151 (windowJ winBackIII2_11_156 winBackIII2_11_161)))))))
private theorem leafBackIII2_101 : Branch 0 141 10 4588 165 101 109 :=
  leaf (z:=28878) (d:=630) (g:=3390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII2_110 : Branch 0 141 10 4588 165 110 123 :=
  leaf (z:=28878) (d:=540) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII2_124 : Branch 0 141 10 4588 165 124 139 :=
  leaf (z:=28878) (d:=400) (g:=4540) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII2_140 : Branch 0 141 10 4588 165 140 152 :=
  leaf (z:=28878) (d:=240) (g:=5340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII2_153 : Branch 0 141 10 4588 165 153 161 :=
  leaf (z:=28878) (d:=110) (g:=5990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII2_162 : Branch 0 141 10 4588 165 162 165 :=
  leaf (z:=28878) (d:=20) (g:=6440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIII2 : Cover 0 11 10 141 165 0 := cover wBackIII2 (join (join leafBackIII2_101 (join leafBackIII2_110 leafBackIII2_124)) (join leafBackIII2_140 (join leafBackIII2_153 leafBackIII2_162)))
private theorem winBackIII3_0_166 : Window 0 0 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_0_166
private theorem winBackIII3_0_171 : Window 0 0 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_0_171
private theorem winBackIII3_0_176 : Window 0 0 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_0_176
private theorem winBackIII3_1_166 : Window 1 1 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_1_166
private theorem winBackIII3_1_171 : Window 1 1 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_1_171
private theorem winBackIII3_1_176 : Window 1 1 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_1_176
private theorem winBackIII3_2_166 : Window 2 2 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_2_166
private theorem winBackIII3_2_171 : Window 2 2 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_2_171
private theorem winBackIII3_2_176 : Window 2 2 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_2_176
private theorem winBackIII3_3_166 : Window 3 3 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_3_166
private theorem winBackIII3_3_171 : Window 3 3 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_3_171
private theorem winBackIII3_3_176 : Window 3 3 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_3_176
private theorem winBackIII3_4_166 : Window 4 4 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_4_166
private theorem winBackIII3_4_171 : Window 4 4 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_4_171
private theorem winBackIII3_4_176 : Window 4 4 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_4_176
private theorem winBackIII3_5_166 : Window 5 5 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_5_166
private theorem winBackIII3_5_171 : Window 5 5 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_5_171
private theorem winBackIII3_5_176 : Window 5 5 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_5_176
private theorem winBackIII3_6_166 : Window 6 6 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_6_166
private theorem winBackIII3_6_171 : Window 6 6 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_6_171
private theorem winBackIII3_6_176 : Window 6 6 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_6_176
private theorem winBackIII3_7_166 : Window 7 7 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_7_166
private theorem winBackIII3_7_171 : Window 7 7 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_7_171
private theorem winBackIII3_7_176 : Window 7 7 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_7_176
private theorem winBackIII3_8_166 : Window 8 8 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_8_166
private theorem winBackIII3_8_171 : Window 8 8 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_8_171
private theorem winBackIII3_8_176 : Window 8 8 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_8_176
private theorem winBackIII3_9_166 : Window 9 9 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_9_166
private theorem winBackIII3_9_171 : Window 9 9 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_9_171
private theorem winBackIII3_9_176 : Window 9 9 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_9_176
private theorem winBackIII3_10_166 : Window 10 10 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_10_166
private theorem winBackIII3_10_171 : Window 10 10 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_10_171
private theorem winBackIII3_10_176 : Window 10 10 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_10_176
private theorem winBackIII3_11_166 : Window 11 11 10 166 170 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_11_166
private theorem winBackIII3_11_171 : Window 11 11 10 171 175 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_11_171
private theorem winBackIII3_11_176 : Window 11 11 10 176 180 4394 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII3_11_176
private theorem wBackIII3 : Window 0 11 10 166 180 4394 :=
  (windowS (windowS (windowS (windowJ winBackIII3_0_166 (windowJ winBackIII3_0_171 winBackIII3_0_176)) (windowS (windowJ winBackIII3_1_166 (windowJ winBackIII3_1_171 winBackIII3_1_176)) (windowJ winBackIII3_2_166 (windowJ winBackIII3_2_171 winBackIII3_2_176)))) (windowS (windowJ winBackIII3_3_166 (windowJ winBackIII3_3_171 winBackIII3_3_176)) (windowS (windowJ winBackIII3_4_166 (windowJ winBackIII3_4_171 winBackIII3_4_176)) (windowJ winBackIII3_5_166 (windowJ winBackIII3_5_171 winBackIII3_5_176))))) (windowS (windowS (windowJ winBackIII3_6_166 (windowJ winBackIII3_6_171 winBackIII3_6_176)) (windowS (windowJ winBackIII3_7_166 (windowJ winBackIII3_7_171 winBackIII3_7_176)) (windowJ winBackIII3_8_166 (windowJ winBackIII3_8_171 winBackIII3_8_176)))) (windowS (windowJ winBackIII3_9_166 (windowJ winBackIII3_9_171 winBackIII3_9_176)) (windowS (windowJ winBackIII3_10_166 (windowJ winBackIII3_10_171 winBackIII3_10_176)) (windowJ winBackIII3_11_166 (windowJ winBackIII3_11_171 winBackIII3_11_176))))))
private theorem leafBackIII3_101 : Branch 0 166 10 4394 180 101 119 :=
  leaf (z:=42843) (d:=780) (g:=3240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII3_120 : Branch 0 166 10 4394 180 120 143 :=
  leaf (z:=42843) (d:=590) (g:=4190) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII3_144 : Branch 0 166 10 4394 180 144 162 :=
  leaf (z:=42843) (d:=350) (g:=5390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII3_163 : Branch 0 166 10 4394 180 163 173 :=
  leaf (z:=42843) (d:=160) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII3_174 : Branch 0 166 10 4394 180 174 178 :=
  leaf (z:=42843) (d:=50) (g:=6890) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII3_179 : Branch 0 166 10 4394 180 179 180 :=
  leaf (z:=42843) (d:=0) (g:=7140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIII3 : Cover 0 11 10 166 180 0 := cover wBackIII3 (join (join leafBackIII3_101 (join leafBackIII3_120 leafBackIII3_144)) (join leafBackIII3_163 (join leafBackIII3_174 leafBackIII3_179)))
private theorem winBackIII4_0_181 : Window 0 0 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_0_181
private theorem winBackIII4_1_181 : Window 1 1 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_1_181
private theorem winBackIII4_2_181 : Window 2 2 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_2_181
private theorem winBackIII4_3_181 : Window 3 3 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_3_181
private theorem winBackIII4_4_181 : Window 4 4 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_4_181
private theorem winBackIII4_5_181 : Window 5 5 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_5_181
private theorem winBackIII4_6_181 : Window 6 6 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_6_181
private theorem winBackIII4_7_181 : Window 7 7 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_7_181
private theorem winBackIII4_8_181 : Window 8 8 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_8_181
private theorem winBackIII4_9_181 : Window 9 9 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_9_181
private theorem winBackIII4_10_181 : Window 10 10 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_10_181
private theorem winBackIII4_11_181 : Window 11 11 10 181 181 4210 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) Calc.Quick.checkBackIII4_11_181
private theorem wBackIII4 : Window 0 11 10 181 181 4210 :=
  (windowS (windowS (windowS winBackIII4_0_181 (windowS winBackIII4_1_181 winBackIII4_2_181)) (windowS winBackIII4_3_181 (windowS winBackIII4_4_181 winBackIII4_5_181))) (windowS (windowS winBackIII4_6_181 (windowS winBackIII4_7_181 winBackIII4_8_181)) (windowS winBackIII4_9_181 (windowS winBackIII4_10_181 winBackIII4_11_181))))
private theorem leafBackIII4_101 : Branch 0 181 10 4210 181 101 127 :=
  leaf (z:=54570) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII4_128 : Branch 0 181 10 4210 181 128 156 :=
  leaf (z:=54570) (d:=520) (g:=4580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII4_157 : Branch 0 181 10 4210 181 157 175 :=
  leaf (z:=54570) (d:=230) (g:=6030) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackIII4_176 : Branch 0 181 10 4210 181 176 181 :=
  leaf (z:=54570) (d:=40) (g:=6980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackIII4 : Cover 0 11 10 181 181 0 := cover wBackIII4 (join (join leafBackIII4_101 leafBackIII4_128) (join leafBackIII4_157 leafBackIII4_176))
theorem certifiedBackIII : Cover 0 11 10 101 181 0 := (merge (merge cBackIII0 cBackIII1) (merge cBackIII2 (merge cBackIII3 cBackIII4)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

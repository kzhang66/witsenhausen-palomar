/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWVerify
public import WitsBenchmark.V14NewAtlasSpeed

@[expose] public section

/-! ### BWNewAtlasQuickBaseP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase0_0_111 : ∀ u : Fin 5, Verify 0 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 0 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 0 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 0 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_0_116 : ∀ u : Fin 5, Verify 0 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 0 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 0 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 0 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_1_111 : ∀ u : Fin 5, Verify 1 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 1 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 1 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 1 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_1_116 : ∀ u : Fin 5, Verify 1 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 1 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 1 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 1 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_2_111 : ∀ u : Fin 5, Verify 2 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 2 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 2 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 2 5 111 5 4431 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase0_2_116 : ∀ u : Fin 5, Verify 2 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 2 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 2 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 2 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_3_111 : ∀ u : Fin 5, Verify 3 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 3 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 3 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 3 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_3_116 : ∀ u : Fin 5, Verify 3 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 3 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 3 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 3 5 116 5 4431 (by decide +kernel)
theorem checkBackBase0_4_111 : ∀ u : Fin 5, Verify 4 5 (111+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 4 (111+u.val)) ((fun s j => 258+(15*s+7*j)/10) 4 (111+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 4 5 111 5 4431 (by decide +kernel)
theorem checkBackBase0_4_116 : ∀ u : Fin 5, Verify 4 5 (116+u.val)
    ((fun s j => 68+(15*s+7*j)/10) 4 (116+u.val)) ((fun s j => 258+(15*s+7*j)/10) 4 (116+u.val)) 4431 := 
  @BW.Verify.strip_ok (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) 4 5 116 5 4431 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_0_121 : ∀ u : Fin 5, Verify 0 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_0_126 : ∀ u : Fin 5, Verify 0 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_0_131 : ∀ u : Fin 5, Verify 0 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_0_136 : ∀ u : Fin 5, Verify 0 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_1_121 : ∀ u : Fin 5, Verify 1 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 121 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_1_126 : ∀ u : Fin 5, Verify 1 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_1_131 : ∀ u : Fin 5, Verify 1 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_1_136 : ∀ u : Fin 5, Verify 1 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_2_121 : ∀ u : Fin 5, Verify 2 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_2_126 : ∀ u : Fin 5, Verify 2 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 126 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_2_131 : ∀ u : Fin 5, Verify 2 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_2_136 : ∀ u : Fin 5, Verify 2 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_3_121 : ∀ u : Fin 5, Verify 3 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_3_126 : ∀ u : Fin 5, Verify 3 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_3_131 : ∀ u : Fin 5, Verify 3 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 131 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase1_3_136 : ∀ u : Fin 5, Verify 3 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 136 5 4396 (by decide +kernel)
theorem checkBackBase1_4_121 : ∀ u : Fin 5, Verify 4 5 (121+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (121+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (121+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 121 5 4396 (by decide +kernel)
theorem checkBackBase1_4_126 : ∀ u : Fin 5, Verify 4 5 (126+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (126+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (126+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 126 5 4396 (by decide +kernel)
theorem checkBackBase1_4_131 : ∀ u : Fin 5, Verify 4 5 (131+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (131+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (131+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 131 5 4396 (by decide +kernel)
theorem checkBackBase1_4_136 : ∀ u : Fin 5, Verify 4 5 (136+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (136+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (136+u.val)) 4396 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 136 5 4396 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_0_141 : ∀ u : Fin 5, Verify 0 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_0_146 : ∀ u : Fin 5, Verify 0 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_0_151 : ∀ u : Fin 5, Verify 0 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_0_156 : ∀ u : Fin 5, Verify 0 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_0_161 : ∀ u : Fin 5, Verify 0 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_1_141 : ∀ u : Fin 5, Verify 1 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_1_146 : ∀ u : Fin 5, Verify 1 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_1_151 : ∀ u : Fin 5, Verify 1 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_1_156 : ∀ u : Fin 5, Verify 1 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_1_161 : ∀ u : Fin 5, Verify 1 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP8 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_2_141 : ∀ u : Fin 5, Verify 2 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_2_146 : ∀ u : Fin 5, Verify 2 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_2_151 : ∀ u : Fin 5, Verify 2 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_2_156 : ∀ u : Fin 5, Verify 2 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_2_161 : ∀ u : Fin 5, Verify 2 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP9 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_3_141 : ∀ u : Fin 5, Verify 3 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_3_146 : ∀ u : Fin 5, Verify 3 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_3_151 : ∀ u : Fin 5, Verify 3 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_3_156 : ∀ u : Fin 5, Verify 3 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_3_161 : ∀ u : Fin 5, Verify 3 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP10 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase2_4_141 : ∀ u : Fin 5, Verify 4 5 (141+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (141+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (141+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 141 5 4462 (by decide +kernel)
theorem checkBackBase2_4_146 : ∀ u : Fin 5, Verify 4 5 (146+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (146+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (146+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 146 5 4462 (by decide +kernel)
theorem checkBackBase2_4_151 : ∀ u : Fin 5, Verify 4 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (151+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (151+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 151 5 4462 (by decide +kernel)
theorem checkBackBase2_4_156 : ∀ u : Fin 5, Verify 4 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (156+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (156+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 156 5 4462 (by decide +kernel)
theorem checkBackBase2_4_161 : ∀ u : Fin 5, Verify 4 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (161+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (161+u.val)) 4462 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 161 5 4462 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP11 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_0_166 : ∀ u : Fin 5, Verify 0 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_0_171 : ∀ u : Fin 5, Verify 0 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_0_176 : ∀ u : Fin 5, Verify 0 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 0 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 0 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 0 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_1_166 : ∀ u : Fin 5, Verify 1 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_1_171 : ∀ u : Fin 5, Verify 1 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 171 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP12 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_1_176 : ∀ u : Fin 5, Verify 1 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 1 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 1 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 1 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_2_166 : ∀ u : Fin 5, Verify 2 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_2_171 : ∀ u : Fin 5, Verify 2 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_2_176 : ∀ u : Fin 5, Verify 2 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 2 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 2 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 2 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_3_166 : ∀ u : Fin 5, Verify 3 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 166 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP13 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase3_3_171 : ∀ u : Fin 5, Verify 3 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_3_176 : ∀ u : Fin 5, Verify 3 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 3 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 3 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 3 5 176 5 4197 (by decide +kernel)
theorem checkBackBase3_4_166 : ∀ u : Fin 5, Verify 4 5 (166+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (166+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (166+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 166 5 4197 (by decide +kernel)
theorem checkBackBase3_4_171 : ∀ u : Fin 5, Verify 4 5 (171+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (171+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (171+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 171 5 4197 (by decide +kernel)
theorem checkBackBase3_4_176 : ∀ u : Fin 5, Verify 4 5 (176+u.val)
    ((fun s j => 123+(15*s+7*j)/10) 4 (176+u.val)) ((fun s j => 203+(15*s+7*j)/10) 4 (176+u.val)) 4197 := 
  @BW.Verify.strip_ok (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) 4 5 176 5 4197 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickBaseP14 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackBase4_0_181 : ∀ u : Fin 1, Verify 0 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 0 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 0 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 0 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_1_181 : ∀ u : Fin 1, Verify 1 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 1 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 1 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 1 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_2_181 : ∀ u : Fin 1, Verify 2 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 2 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 2 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 2 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_3_181 : ∀ u : Fin 1, Verify 3 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 3 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 3 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 3 5 181 1 4183 (by decide +kernel)
theorem checkBackBase4_4_181 : ∀ u : Fin 1, Verify 4 5 (181+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 4 (181+u.val)) ((fun s j => 178+(15*s+7*j)/10) 4 (181+u.val)) 4183 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) 4 5 181 1 4183 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII0_0_101 : ∀ u : Fin 5, Verify 0 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_0_106 : ∀ u : Fin 2, Verify 0 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_1_101 : ∀ u : Fin 5, Verify 1 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_1_106 : ∀ u : Fin 2, Verify 1 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_2_101 : ∀ u : Fin 5, Verify 2 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_2_106 : ∀ u : Fin 2, Verify 2 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_3_101 : ∀ u : Fin 5, Verify 3 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_3_106 : ∀ u : Fin 2, Verify 3 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_4_101 : ∀ u : Fin 5, Verify 4 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_4_106 : ∀ u : Fin 2, Verify 4 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_5_101 : ∀ u : Fin 5, Verify 5 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_5_106 : ∀ u : Fin 2, Verify 5 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 106 2 4814 (by decide +kernel)
theorem checkBackII0_6_101 : ∀ u : Fin 5, Verify 6 7 (101+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (101+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (101+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 101 5 4814 (by decide +kernel)
theorem checkBackII0_6_106 : ∀ u : Fin 2, Verify 6 7 (106+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (106+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (106+u.val)) 4814 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 106 2 4814 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

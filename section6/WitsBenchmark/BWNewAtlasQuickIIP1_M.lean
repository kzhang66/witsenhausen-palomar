/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWVerify
public import WitsBenchmark.V14NewAtlasSpeed

@[expose] public section

/-! ### BWNewAtlasQuickIIP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII1_0_108 : ∀ u : Fin 5, Verify 0 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_0_113 : ∀ u : Fin 5, Verify 0 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_0_118 : ∀ u : Fin 2, Verify 0 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_1_108 : ∀ u : Fin 5, Verify 1 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_1_113 : ∀ u : Fin 5, Verify 1 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_1_118 : ∀ u : Fin 2, Verify 1 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_2_108 : ∀ u : Fin 5, Verify 2 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_2_113 : ∀ u : Fin 5, Verify 2 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_2_118 : ∀ u : Fin 2, Verify 2 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_3_108 : ∀ u : Fin 5, Verify 3 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_3_113 : ∀ u : Fin 5, Verify 3 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_3_118 : ∀ u : Fin 2, Verify 3 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_4_108 : ∀ u : Fin 5, Verify 4 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_4_113 : ∀ u : Fin 5, Verify 4 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 113 5 4760 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII1_4_118 : ∀ u : Fin 2, Verify 4 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_5_108 : ∀ u : Fin 5, Verify 5 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_5_113 : ∀ u : Fin 5, Verify 5 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_5_118 : ∀ u : Fin 2, Verify 5 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 118 2 4760 (by decide +kernel)
theorem checkBackII1_6_108 : ∀ u : Fin 5, Verify 6 7 (108+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (108+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (108+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 108 5 4760 (by decide +kernel)
theorem checkBackII1_6_113 : ∀ u : Fin 5, Verify 6 7 (113+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (113+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (113+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 113 5 4760 (by decide +kernel)
theorem checkBackII1_6_118 : ∀ u : Fin 2, Verify 6 7 (118+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (118+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (118+u.val)) 4760 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 118 2 4760 (by decide +kernel)
theorem checkBackII2_0_120 : ∀ u : Fin 5, Verify 0 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_0_125 : ∀ u : Fin 5, Verify 0 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_0_130 : ∀ u : Fin 5, Verify 0 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_1_120 : ∀ u : Fin 5, Verify 1 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_1_125 : ∀ u : Fin 5, Verify 1 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_1_130 : ∀ u : Fin 5, Verify 1 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_2_120 : ∀ u : Fin 5, Verify 2 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 120 5 4679 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII2_2_125 : ∀ u : Fin 5, Verify 2 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_2_130 : ∀ u : Fin 5, Verify 2 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_3_120 : ∀ u : Fin 5, Verify 3 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_3_125 : ∀ u : Fin 5, Verify 3 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_3_130 : ∀ u : Fin 5, Verify 3 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_4_120 : ∀ u : Fin 5, Verify 4 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_4_125 : ∀ u : Fin 5, Verify 4 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_4_130 : ∀ u : Fin 5, Verify 4 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_5_120 : ∀ u : Fin 5, Verify 5 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_5_125 : ∀ u : Fin 5, Verify 5 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_5_130 : ∀ u : Fin 5, Verify 5 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 130 5 4679 (by decide +kernel)
theorem checkBackII2_6_120 : ∀ u : Fin 5, Verify 6 7 (120+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (120+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (120+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 120 5 4679 (by decide +kernel)
theorem checkBackII2_6_125 : ∀ u : Fin 5, Verify 6 7 (125+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (125+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (125+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 125 5 4679 (by decide +kernel)
theorem checkBackII2_6_130 : ∀ u : Fin 5, Verify 6 7 (130+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (130+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (130+u.val)) 4679 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 130 5 4679 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_0_135 : ∀ u : Fin 5, Verify 0 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_0_140 : ∀ u : Fin 5, Verify 0 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_0_145 : ∀ u : Fin 5, Verify 0 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_0_150 : ∀ u : Fin 5, Verify 0 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_0_155 : ∀ u : Fin 5, Verify 0 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_1_135 : ∀ u : Fin 5, Verify 1 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_1_140 : ∀ u : Fin 5, Verify 1 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_1_145 : ∀ u : Fin 5, Verify 1 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_1_150 : ∀ u : Fin 5, Verify 1 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_1_155 : ∀ u : Fin 5, Verify 1 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_2_135 : ∀ u : Fin 5, Verify 2 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_2_140 : ∀ u : Fin 5, Verify 2 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_2_145 : ∀ u : Fin 5, Verify 2 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_2_150 : ∀ u : Fin 5, Verify 2 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 150 5 4613 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_2_155 : ∀ u : Fin 5, Verify 2 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_3_135 : ∀ u : Fin 5, Verify 3 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_3_140 : ∀ u : Fin 5, Verify 3 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_3_145 : ∀ u : Fin 5, Verify 3 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_3_150 : ∀ u : Fin 5, Verify 3 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_3_155 : ∀ u : Fin 5, Verify 3 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_4_135 : ∀ u : Fin 5, Verify 4 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_4_140 : ∀ u : Fin 5, Verify 4 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_4_145 : ∀ u : Fin 5, Verify 4 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_4_150 : ∀ u : Fin 5, Verify 4 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_4_155 : ∀ u : Fin 5, Verify 4 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_5_135 : ∀ u : Fin 5, Verify 5 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_5_140 : ∀ u : Fin 5, Verify 5 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_5_145 : ∀ u : Fin 5, Verify 5 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 145 5 4613 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII3_5_150 : ∀ u : Fin 5, Verify 5 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_5_155 : ∀ u : Fin 5, Verify 5 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 155 5 4613 (by decide +kernel)
theorem checkBackII3_6_135 : ∀ u : Fin 5, Verify 6 7 (135+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (135+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (135+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 135 5 4613 (by decide +kernel)
theorem checkBackII3_6_140 : ∀ u : Fin 5, Verify 6 7 (140+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (140+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (140+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 140 5 4613 (by decide +kernel)
theorem checkBackII3_6_145 : ∀ u : Fin 5, Verify 6 7 (145+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (145+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (145+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 145 5 4613 (by decide +kernel)
theorem checkBackII3_6_150 : ∀ u : Fin 5, Verify 6 7 (150+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (150+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (150+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 150 5 4613 (by decide +kernel)
theorem checkBackII3_6_155 : ∀ u : Fin 5, Verify 6 7 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (155+u.val)) 4613 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 155 5 4613 (by decide +kernel)
theorem checkBackII4_0_160 : ∀ u : Fin 5, Verify 0 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_0_165 : ∀ u : Fin 5, Verify 0 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_0_170 : ∀ u : Fin 5, Verify 0 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_1_160 : ∀ u : Fin 5, Verify 1 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_1_165 : ∀ u : Fin 5, Verify 1 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_1_170 : ∀ u : Fin 5, Verify 1 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_2_160 : ∀ u : Fin 5, Verify 2 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 160 5 4546 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII4_2_165 : ∀ u : Fin 5, Verify 2 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_2_170 : ∀ u : Fin 5, Verify 2 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_3_160 : ∀ u : Fin 5, Verify 3 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_3_165 : ∀ u : Fin 5, Verify 3 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_3_170 : ∀ u : Fin 5, Verify 3 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_4_160 : ∀ u : Fin 5, Verify 4 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_4_165 : ∀ u : Fin 5, Verify 4 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_4_170 : ∀ u : Fin 5, Verify 4 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_5_160 : ∀ u : Fin 5, Verify 5 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_5_165 : ∀ u : Fin 5, Verify 5 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_5_170 : ∀ u : Fin 5, Verify 5 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 170 5 4546 (by decide +kernel)
theorem checkBackII4_6_160 : ∀ u : Fin 5, Verify 6 7 (160+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (160+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 160 5 4546 (by decide +kernel)
theorem checkBackII4_6_165 : ∀ u : Fin 5, Verify 6 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (165+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 165 5 4546 (by decide +kernel)
theorem checkBackII4_6_170 : ∀ u : Fin 5, Verify 6 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (170+u.val)) 4546 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 170 5 4546 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickIIP8 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackII5_0_175 : ∀ u : Fin 5, Verify 0 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_0_180 : ∀ u : Fin 2, Verify 0 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 0 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 0 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 0 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_1_175 : ∀ u : Fin 5, Verify 1 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_1_180 : ∀ u : Fin 2, Verify 1 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 1 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 1 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 1 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_2_175 : ∀ u : Fin 5, Verify 2 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_2_180 : ∀ u : Fin 2, Verify 2 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 2 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 2 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 2 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_3_175 : ∀ u : Fin 5, Verify 3 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_3_180 : ∀ u : Fin 2, Verify 3 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 3 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 3 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 3 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_4_175 : ∀ u : Fin 5, Verify 4 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_4_180 : ∀ u : Fin 2, Verify 4 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 4 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 4 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 4 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_5_175 : ∀ u : Fin 5, Verify 5 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_5_180 : ∀ u : Fin 2, Verify 5 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 180 2 4393 (by decide +kernel)
theorem checkBackII5_6_175 : ∀ u : Fin 5, Verify 6 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (175+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 175 5 4393 (by decide +kernel)
theorem checkBackII5_6_180 : ∀ u : Fin 2, Verify 6 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (180+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 180 2 4393 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext0_5_101 : ∀ u : Fin 4, Verify 5 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (101+u.val)) 4768 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 101 4 4768 (by decide +kernel)
theorem checkBackNext0_6_101 : ∀ u : Fin 4, Verify 6 5 (101+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (101+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (101+u.val)) 4768 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 101 4 4768 (by decide +kernel)
theorem checkBackNext1_5_105 : ∀ u : Fin 5, Verify 5 5 (105+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (105+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (105+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 105 5 4738 (by decide +kernel)
theorem checkBackNext1_5_110 : ∀ u : Fin 2, Verify 5 5 (110+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 5 (110+u.val)) ((fun s j => 162+(15*s+7*j)/10) 5 (110+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 5 5 110 2 4738 (by decide +kernel)
theorem checkBackNext1_6_105 : ∀ u : Fin 5, Verify 6 5 (105+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (105+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (105+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 105 5 4738 (by decide +kernel)
theorem checkBackNext1_6_110 : ∀ u : Fin 2, Verify 6 5 (110+u.val)
    ((fun s j => 154+(15*s+7*j)/10) 6 (110+u.val)) ((fun s j => 162+(15*s+7*j)/10) 6 (110+u.val)) 4738 := 
  @BW.Verify.strip_ok (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) 6 5 110 2 4738 (by decide +kernel)
theorem checkBackNext2_5_112 : ∀ u : Fin 5, Verify 5 5 (112+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (112+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (112+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 112 5 4757 (by decide +kernel)
theorem checkBackNext2_5_117 : ∀ u : Fin 2, Verify 5 5 (117+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (117+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (117+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 117 2 4757 (by decide +kernel)
theorem checkBackNext2_6_112 : ∀ u : Fin 5, Verify 6 5 (112+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (112+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (112+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 112 5 4757 (by decide +kernel)
theorem checkBackNext2_6_117 : ∀ u : Fin 2, Verify 6 5 (117+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (117+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (117+u.val)) 4757 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 117 2 4757 (by decide +kernel)
theorem checkBackNext3_5_119 : ∀ u : Fin 5, Verify 5 5 (119+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (119+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (119+u.val)) 4710 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 119 5 4710 (by decide +kernel)
theorem checkBackNext3_6_119 : ∀ u : Fin 5, Verify 6 5 (119+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (119+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (119+u.val)) 4710 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 119 5 4710 (by decide +kernel)
theorem checkBackNext4_5_124 : ∀ u : Fin 5, Verify 5 5 (124+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (124+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (124+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 124 5 4682 (by decide +kernel)
theorem checkBackNext4_5_129 : ∀ u : Fin 5, Verify 5 5 (129+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (129+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (129+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 129 5 4682 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext4_6_124 : ∀ u : Fin 5, Verify 6 5 (124+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (124+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (124+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 124 5 4682 (by decide +kernel)
theorem checkBackNext4_6_129 : ∀ u : Fin 5, Verify 6 5 (129+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (129+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (129+u.val)) 4682 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 129 5 4682 (by decide +kernel)
theorem checkBackNext5_5_134 : ∀ u : Fin 5, Verify 5 5 (134+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (134+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (134+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 134 5 4636 (by decide +kernel)
theorem checkBackNext5_5_139 : ∀ u : Fin 5, Verify 5 5 (139+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (139+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (139+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 139 5 4636 (by decide +kernel)
theorem checkBackNext5_5_144 : ∀ u : Fin 5, Verify 5 5 (144+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (144+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (144+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 144 5 4636 (by decide +kernel)
theorem checkBackNext5_5_149 : ∀ u : Fin 5, Verify 5 5 (149+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (149+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (149+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 149 5 4636 (by decide +kernel)
theorem checkBackNext5_5_154 : ∀ u : Fin 5, Verify 5 5 (154+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (154+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 154 5 4636 (by decide +kernel)
theorem checkBackNext5_6_134 : ∀ u : Fin 5, Verify 6 5 (134+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (134+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (134+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 134 5 4636 (by decide +kernel)
theorem checkBackNext5_6_139 : ∀ u : Fin 5, Verify 6 5 (139+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (139+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (139+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 139 5 4636 (by decide +kernel)
theorem checkBackNext5_6_144 : ∀ u : Fin 5, Verify 6 5 (144+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (144+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (144+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 144 5 4636 (by decide +kernel)
theorem checkBackNext5_6_149 : ∀ u : Fin 5, Verify 6 5 (149+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (149+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (149+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 149 5 4636 (by decide +kernel)
theorem checkBackNext5_6_154 : ∀ u : Fin 5, Verify 6 5 (154+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (154+u.val)) 4636 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 154 5 4636 (by decide +kernel)
theorem checkBackNext6_5_159 : ∀ u : Fin 5, Verify 5 5 (159+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (159+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (159+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 159 5 4558 (by decide +kernel)
theorem checkBackNext6_5_164 : ∀ u : Fin 5, Verify 5 5 (164+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (164+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 164 5 4558 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickNextP2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackNext6_5_169 : ∀ u : Fin 5, Verify 5 5 (169+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (169+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 169 5 4558 (by decide +kernel)
theorem checkBackNext6_6_159 : ∀ u : Fin 5, Verify 6 5 (159+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (159+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (159+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 159 5 4558 (by decide +kernel)
theorem checkBackNext6_6_164 : ∀ u : Fin 5, Verify 6 5 (164+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (164+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 164 5 4558 (by decide +kernel)
theorem checkBackNext6_6_169 : ∀ u : Fin 5, Verify 6 5 (169+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (169+u.val)) 4558 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 169 5 4558 (by decide +kernel)
theorem checkBackNext7_5_174 : ∀ u : Fin 5, Verify 5 5 (174+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 174 5 4409 (by decide +kernel)
theorem checkBackNext7_5_179 : ∀ u : Fin 1, Verify 5 5 (179+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 5 (179+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (179+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 179 1 4409 (by decide +kernel)
theorem checkBackNext7_6_174 : ∀ u : Fin 5, Verify 6 5 (174+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 174 5 4409 (by decide +kernel)
theorem checkBackNext7_6_179 : ∀ u : Fin 1, Verify 6 5 (179+u.val)
    ((fun s j => 158+(15*s+7*j)/10) 6 (179+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (179+u.val)) 4409 := 
  @BW.Verify.strip_ok (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 179 1 4409 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickStartP0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackStart0_0_101 : ∀ u : Fin 5, Verify 0 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_0_106 : ∀ u : Fin 5, Verify 0 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 0 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 0 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 0 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_1_101 : ∀ u : Fin 5, Verify 1 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_1_106 : ∀ u : Fin 5, Verify 1 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 1 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 1 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 1 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_2_101 : ∀ u : Fin 5, Verify 2 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 101 5 4496 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

/-! ### BWNewAtlasQuickStartP1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackStart0_2_106 : ∀ u : Fin 5, Verify 2 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 2 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 2 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 2 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_3_101 : ∀ u : Fin 5, Verify 3 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_3_106 : ∀ u : Fin 5, Verify 3 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 3 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 3 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 3 5 106 5 4496 (by decide +kernel)
theorem checkBackStart0_4_101 : ∀ u : Fin 5, Verify 4 5 (101+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (101+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (101+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 101 5 4496 (by decide +kernel)
theorem checkBackStart0_4_106 : ∀ u : Fin 5, Verify 4 5 (106+u.val)
    ((fun s j => 98+(15*s+7*j)/10) 4 (106+u.val)) ((fun s j => 228+(15*s+7*j)/10) 4 (106+u.val)) 4496 := 
  @BW.Verify.strip_ok (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) 4 5 106 5 4496 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
end

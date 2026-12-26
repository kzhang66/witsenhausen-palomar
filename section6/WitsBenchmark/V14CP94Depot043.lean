/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot040
public import WitsBenchmark.V14CP94Depot042_T

@[expose] public section

/- V14NewAtlasCheckAsh -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT0V0_12600 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12600 13075 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V0_13100 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13100 13850 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V0_13875 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 15000 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V0_15025 (h : Good p94_785_HitAshT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15025 16425 76 79 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V0 checkTailAshT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT0V0 (hfare24 : Good p94_785_HitAshT0quotefare24) : Block 0 4 76 79 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13075 (by decide) (p94_785_localAshT0V0_12600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13850 (by decide) (p94_785_localAshT0V0_13100 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_785_localAshT0V0_13875 hfare24) ?_
  exact p94_785_localAshT0V0_15025 hfare24
def p94_785_HitAshT0quotefare23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
private theorem p94_785_localAshT0V1_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12950 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V1_12975 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12975 13500 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V1_13525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13525 14300 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V1_14325 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14325 15400 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V1_15425 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15425 16425 80 85 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V1 checkTailAshT0V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT0V1 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 80 85 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT0V1_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_785_localAshT0V1_12975 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_785_localAshT0V1_13525 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15400 (by decide) (p94_785_localAshT0V1_14325 hfare23) ?_
  exact p94_785_localAshT0V1_15425 hfare23
private theorem p94_785_localAshT0V2_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12800 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_12825 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12825 13100 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_13125 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13125 13500 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_13525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13525 14025 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_14050 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14050 14700 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_14725 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14725 15500 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V2_15525 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15525 16425 86 88 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V2 checkTailAshT0V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT0V2 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 86 88 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_785_localAshT0V2_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_785_localAshT0V2_12825 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_785_localAshT0V2_13125 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_785_localAshT0V2_13525 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_785_localAshT0V2_14050 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15500 (by decide) (p94_785_localAshT0V2_14725 hfare23) ?_
  exact p94_785_localAshT0V2_15525 hfare23
private theorem p94_785_localAshT0V3_12600 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12875 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_12900 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12900 13275 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_13300 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13300 13775 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_13800 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13800 14400 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_14425 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14425 15150 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_15175 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15175 15950 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT0V3_15975 (h : Good p94_785_HitAshT0quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15975 16425 89 89 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT0V3 checkTailAshT0V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT0V3 (hfare23 : Good p94_785_HitAshT0quotefare23) : Block 0 4 89 89 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_785_localAshT0V3_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13275 (by decide) (p94_785_localAshT0V3_12900 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13775 (by decide) (p94_785_localAshT0V3_13300 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT0V3_13800 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_785_localAshT0V3_14425 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_785_localAshT0V3_15175 hfare23) ?_
  exact p94_785_localAshT0V3_15975 hfare23
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT1quotefare23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
private theorem p94_785_localAshT1V0_12600 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12600 12700 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_12725 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12725 12850 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_12875 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 12875 13050 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_13075 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13075 13300 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_13325 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13325 13600 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_13625 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 13625 13975 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_14000 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14000 14400 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_14425 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14425 14875 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_14900 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 14900 15400 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_15425 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15425 15925 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V0_15950 (h : Good p94_785_HitAshT1quotefare23) :
    Gain.Rapid.FareGrid.After.Clear 15950 16425 90 90 23 23 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V0 checkTailAshT1V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT1V0 (hfare23 : Good p94_785_HitAshT1quotefare23) : Block 0 4 90 90 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_785_localAshT1V0_12600 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V0_12725 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_785_localAshT1V0_12875 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_785_localAshT1V0_13075 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13600 (by decide) (p94_785_localAshT1V0_13325 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 13975 (by decide) (p94_785_localAshT1V0_13625 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT1V0_14000 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_785_localAshT1V0_14425 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15400 (by decide) (p94_785_localAshT1V0_14900 hfare23) ?_
  refine Gain.Rapid.FareGrid.After.partition 15925 (by decide) (p94_785_localAshT1V0_15425 hfare23) ?_
  exact p94_785_localAshT1V0_15950 hfare23
def p94_785_HitAshT1quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT1V1_12625 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12625 13050 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V1_13075 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13075 13675 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V1_13700 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13700 14500 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT1quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT1V1_14525 (h : Good p94_785_HitAshT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14525 15625 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V1_15650 (h : Good p94_785_HitAshT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15650 16425 91 93 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V1 checkTailAshT1V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT1V1 (hafterQ4423 : Good p94_785_HitAshT1quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT1quoteafterQ4424) : Block 0 4 91 93 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_785_localAshT1V1_12625 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_785_localAshT1V1_13075 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 14500 (by decide) (p94_785_localAshT1V1_13700 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15625 (by decide) (p94_785_localAshT1V1_14525 hafterQ4424) ?_
  exact p94_785_localAshT1V1_15650 hafterQ4424
private theorem p94_785_localAshT1V2_12675 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12675 12850 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V2_12875 (h : Good p94_785_HitAshT1quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 12875 13125 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT1quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT1V2_13150 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13150 13775 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V2_13800 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13800 15350 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V2_15375 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 15375 16425 94 95 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V2 checkTailAshT1V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT1V2 (hafterQ4423 : Good p94_785_HitAshT1quoteafterQ4423) (hmint4523 : Good p94_785_HitAshT1quotemint4523) : Block 0 4 94 95 23 23 := by
  refine Fence.use_block_bound (J:=107) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V2_12675 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13125 (by decide) (p94_785_localAshT1V2_12875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 13775 (by decide) (p94_785_localAshT1V2_13150 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_785_localAshT1V2_13800 hmint4523) ?_
  exact p94_785_localAshT1V2_15375 hmint4523
private theorem p94_785_localAshT1V3_12725 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12725 12850 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V3_12875 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12875 13200 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V3_13225 (h : Good p94_785_HitAshT1quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13225 14025 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT1quotemint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
private theorem p94_785_localAshT1V3_14050 (h : Good p94_785_HitAshT1quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 14050 16350 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT1V3_16375 (h : Good p94_785_HitAshT1quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 16375 16425 96 96 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT1V3 checkTailAshT1V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT1V3 (hmint4523 : Good p94_785_HitAshT1quotemint4523) (hmint4623 : Good p94_785_HitAshT1quotemint4623) : Block 0 4 96 96 23 23 := by
  refine Fence.use_block_bound (J:=109) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12850 (by decide) (p94_785_localAshT1V3_12725 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13200 (by decide) (p94_785_localAshT1V3_12875 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_785_localAshT1V3_13225 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 16350 (by decide) (p94_785_localAshT1V3_14050 hmint4623) ?_
  exact p94_785_localAshT1V3_16375 hmint4623
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT2quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT2V0_12750 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12750 12775 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V0_12800 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12800 12900 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V0_12925 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 12925 13200 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V0_13225 (h : Good p94_785_HitAshT2quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13225 13875 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT2quotemint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
private theorem p94_785_localAshT2V0_13900 (h : Good p94_785_HitAshT2quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 13900 15750 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V0_15775 (h : Good p94_785_HitAshT2quotemint4623) :
    Gain.Rapid.FareGrid.After.Clear 15775 16425 97 97 23 23 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V0 checkTailAshT2V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT2V0 (hmint4523 : Good p94_785_HitAshT2quotemint4523) (hmint4623 : Good p94_785_HitAshT2quotemint4623) : Block 0 4 97 97 23 23 := by
  refine Fence.use_block_bound (J:=110) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12775 (by decide) (p94_785_localAshT2V0_12750 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_785_localAshT2V0_12800 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13200 (by decide) (p94_785_localAshT2V0_12925 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 13875 (by decide) (p94_785_localAshT2V0_13225 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15750 (by decide) (p94_785_localAshT2V0_13900 hmint4623) ?_
  exact p94_785_localAshT2V0_15775 hmint4623
def p94_785_HitAshT2quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT2V1_12775 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12775 12950 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V1_12975 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12975 13400 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V1_13425 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13425 14450 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V1_14475 (h : Good p94_785_HitAshT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14475 16425 98 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V1 checkTailAshT2V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT2V1 (hmint4723 : Good p94_785_HitAshT2quotemint4723) : Block 0 4 98 104 23 23 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT2V1_12775 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_785_localAshT2V1_12975 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_785_localAshT2V1_13425 hmint4723) ?_
  exact p94_785_localAshT2V1_14475 hmint4723
def p94_785_HitAshT2quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT2V2_13875 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 14625 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V2_14650 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14650 15675 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V2_15700 (h : Good p94_785_HitAshT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15700 16925 76 80 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V2 checkTailAshT2V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT2V2 (hfare24 : Good p94_785_HitAshT2quotefare24) : Block 5 6 76 80 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14625 (by decide) (p94_785_localAshT2V2_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15675 (by decide) (p94_785_localAshT2V2_14650 hfare24) ?_
  exact p94_785_localAshT2V2_15700 hfare24
def p94_785_HitAshT2quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT2V3_13875 (h : Good p94_785_HitAshT2quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13875 14400 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V3_14425 (h : Good p94_785_HitAshT2quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 14425 15200 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT2quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT2V3_15225 (h : Good p94_785_HitAshT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15225 16325 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT2V3_16350 (h : Good p94_785_HitAshT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16350 16925 81 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT2V3 checkTailAshT2V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT2V3 (hafterQ4423 : Good p94_785_HitAshT2quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT2quoteafterQ4424) : Block 5 6 81 90 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT2V3_13875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15200 (by decide) (p94_785_localAshT2V3_14425 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_785_localAshT2V3_15225 hafterQ4424) ?_
  exact p94_785_localAshT2V3_16350 hafterQ4424
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT3quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT3V0_13875 (h : Good p94_785_HitAshT3quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 13875 14375 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT3quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT3V0_14400 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14400 15075 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V0_15100 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15100 16000 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V0_16025 (h : Good p94_785_HitAshT3quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16025 16925 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V0 checkTailAshT3V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT3V0 (hafterQ4423 : Good p94_785_HitAshT3quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT3quoteafterQ4424) : Block 5 6 91 94 23 23 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_785_localAshT3V0_13875 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_785_localAshT3V0_14400 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_785_localAshT3V0_15100 hafterQ4424) ?_
  exact p94_785_localAshT3V0_16025 hafterQ4424
def p94_785_HitAshT3quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT3V1_13900 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 13900 14175 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V1_14200 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14200 14800 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V1_14825 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14825 16125 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V1_16150 (h : Good p94_785_HitAshT3quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 16150 16925 95 99 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V1 checkTailAshT3V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT3V1 (hmint4523 : Good p94_785_HitAshT3quotemint4523) : Block 5 6 95 99 23 23 := by
  refine Fence.use_block_bound (J:=106) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14175 (by decide) (p94_785_localAshT3V1_13900 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 14800 (by decide) (p94_785_localAshT3V1_14200 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 16125 (by decide) (p94_785_localAshT3V1_14825 hmint4523) ?_
  exact p94_785_localAshT3V1_16150 hmint4523
def p94_785_HitAshT3quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT3V2_14025 (h : Good p94_785_HitAshT3quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14025 16325 100 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V2 checkTailAshT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V2_16350 (h : Good p94_785_HitAshT3quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 16350 16925 100 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V2 checkTailAshT3V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT3V2 (hmint4723 : Good p94_785_HitAshT3quotemint4723) : Block 5 6 100 104 23 23 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_785_localAshT3V2_14025 hmint4723) ?_
  exact p94_785_localAshT3V2_16350 hmint4723
def p94_785_HitAshT3quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_785_localAshT3V3_14275 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14825 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_14850 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14850 15575 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_15600 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15600 16500 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_16525 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16525 17575 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_17600 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17600 18750 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_18775 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18775 19875 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT3V3_19900 (h : Good p94_785_HitAshT3quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19900 20675 76 81 23 23 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT3V3 checkTailAshT3V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT3V3 (hfare24 : Good p94_785_HitAshT3quotefare24) : Block 7 21 76 81 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14825 (by decide) (p94_785_localAshT3V3_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15575 (by decide) (p94_785_localAshT3V3_14850 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_785_localAshT3V3_15600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17575 (by decide) (p94_785_localAshT3V3_16525 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18750 (by decide) (p94_785_localAshT3V3_17600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19875 (by decide) (p94_785_localAshT3V3_18775 hfare24) ?_
  exact p94_785_localAshT3V3_19900 hfare24
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT4quoteafterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
private theorem p94_785_localAshT4V0_14275 (h : Good p94_785_HitAshT4quoteafterQ4423) :
    Gain.Rapid.FareGrid.After.Clear 14275 15225 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT4quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_785_localAshT4V0_15250 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15250 16625 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V0_16650 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16650 18675 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V0_18700 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 82 90 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V0 checkTailAshT4V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT4V0 (hafterQ4423 : Good p94_785_HitAshT4quoteafterQ4423) (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 82 90 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_785_localAshT4V0_14275 hafterQ4423) ?_
  refine Gain.Rapid.FareGrid.After.partition 16625 (by decide) (p94_785_localAshT4V0_15250 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_785_localAshT4V0_16650 hafterQ4424) ?_
  exact p94_785_localAshT4V0_18700 hafterQ4424
private theorem p94_785_localAshT4V1_14275 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14975 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V1_15000 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15000 15950 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V1_15975 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15975 17200 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V1_17225 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17225 18675 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V1_18700 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18700 20200 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V1_20225 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20225 20675 91 94 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V1 checkTailAshT4V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT4V1 (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 91 94 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_785_localAshT4V1_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_785_localAshT4V1_15000 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 17200 (by decide) (p94_785_localAshT4V1_15975 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_785_localAshT4V1_17225 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 20200 (by decide) (p94_785_localAshT4V1_18700 hafterQ4424) ?_
  exact p94_785_localAshT4V1_20225 hafterQ4424
private theorem p94_785_localAshT4V2_14275 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14725 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_14750 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14750 15350 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_15375 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15375 16100 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_16125 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16125 16975 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_17000 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17000 17900 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_17925 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 17925 18775 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_18800 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18800 19575 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_19600 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 19600 20225 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V2_20250 (h : Good p94_785_HitAshT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20250 20675 95 96 23 23 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V2 checkTailAshT4V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT4V2 (hafterQ4424 : Good p94_785_HitAshT4quoteafterQ4424) : Block 7 21 95 96 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14725 (by decide) (p94_785_localAshT4V2_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_785_localAshT4V2_14750 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16100 (by decide) (p94_785_localAshT4V2_15375 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT4V2_16125 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 17900 (by decide) (p94_785_localAshT4V2_17000 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT4V2_17925 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 19575 (by decide) (p94_785_localAshT4V2_18800 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 20225 (by decide) (p94_785_localAshT4V2_19600 hafterQ4424) ?_
  exact p94_785_localAshT4V2_20250 hafterQ4424
def p94_785_HitAshT4quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_785_localAshT4V3_14275 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14275 14675 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V3_14700 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14700 15500 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V3_15525 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 15525 17100 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V3_17125 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 17125 20075 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT4V3_20100 (h : Good p94_785_HitAshT4quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 20100 20675 99 102 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT4V3 checkTailAshT4V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT4V3 (hmint4523 : Good p94_785_HitAshT4quotemint4523) : Block 7 21 99 102 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_785_localAshT4V3_14275 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 15500 (by decide) (p94_785_localAshT4V3_14700 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 17100 (by decide) (p94_785_localAshT4V3_15525 hmint4523) ?_
  refine Gain.Rapid.FareGrid.After.partition 20075 (by decide) (p94_785_localAshT4V3_17125 hmint4523) ?_
  exact p94_785_localAshT4V3_20100 hmint4523
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT5quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_785_localAshT5V0_14350 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14350 18025 103 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V0 checkTailAshT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V0_18050 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 18050 20675 103 104 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V0 checkTailAshT5V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT5V0 (hmint4723 : Good p94_785_HitAshT5quotemint4723) : Block 7 21 103 104 23 23 := by
  refine Fence.use_block_bound (J:=104) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 18025 (by decide) (p94_785_localAshT5V0_14350 hmint4723) ?_
  exact p94_785_localAshT5V0_18050 hmint4723
private theorem p94_785_localAshT5V1_12650 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12650 12725 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_12750 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12750 12925 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_12950 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12950 13350 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_13375 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13375 14225 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_14250 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 14250 16075 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_16100 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 16100 19825 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V1_19850 (h : Good p94_785_HitAshT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 19850 20675 105 108 23 23 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V1 checkTailAshT5V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT5V1 (hmint4723 : Good p94_785_HitAshT5quotemint4723) : Block 0 21 105 108 23 23 := by
  refine Fence.use_block_bound (J:=106) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_785_localAshT5V1_12650 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_785_localAshT5V1_12750 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13350 (by decide) (p94_785_localAshT5V1_12950 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_785_localAshT5V1_13375 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 16075 (by decide) (p94_785_localAshT5V1_14250 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 19825 (by decide) (p94_785_localAshT5V1_16100 hmint4723) ?_
  exact p94_785_localAshT5V1_19850 hmint4723
def p94_785_HitAshT5quotemint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
private theorem p94_785_localAshT5V2_12750 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12750 12950 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V2_12975 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12975 13475 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V2_13500 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 13500 14675 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V2_14700 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 14700 17400 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V2_17425 (h : Good p94_785_HitAshT5quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 17425 20675 109 114 23 23 9800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V2 checkTailAshT5V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT5V2 (hmint4923 : Good p94_785_HitAshT5quotemint4923) : Block 0 21 109 114 23 23 := by
  refine Fence.use_block_bound (J:=110) (M:=9800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_785_localAshT5V2_12750 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_785_localAshT5V2_12975 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_785_localAshT5V2_13500 hmint4923) ?_
  refine Gain.Rapid.FareGrid.After.partition 17400 (by decide) (p94_785_localAshT5V2_14700 hmint4923) ?_
  exact p94_785_localAshT5V2_17425 hmint4923
def p94_785_HitAshT5quotemint5123 : Quote := ⟨51,23,14,2375018299490104832,123574894933511729,620,378,56,170285527927451418624⟩
private theorem p94_785_localAshT5V3_12900 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 12900 13225 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V3_13250 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 13250 14050 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V3_14075 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 14075 16075 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT5V3_16100 (h : Good p94_785_HitAshT5quotemint5123) :
    Gain.Rapid.FareGrid.After.Clear 16100 20675 115 121 23 23 10400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT5V3 checkTailAshT5V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT5V3 (hmint5123 : Good p94_785_HitAshT5quotemint5123) : Block 0 21 115 121 23 23 := by
  refine Fence.use_block_bound (J:=116) (M:=10400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13225 (by decide) (p94_785_localAshT5V3_12900 hmint5123) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_785_localAshT5V3_13250 hmint5123) ?_
  refine Gain.Rapid.FareGrid.After.partition 16075 (by decide) (p94_785_localAshT5V3_14075 hmint5123) ?_
  exact p94_785_localAshT5V3_16100 hmint5123
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT6quotemint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
private theorem p94_785_localAshT6V0_13075 (h : Good p94_785_HitAshT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13075 13475 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V0_13500 (h : Good p94_785_HitAshT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13500 14400 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT6quotemint5423 : Quote := ⟨54,23,12,2605602600411473920,92026514594780924,608,377,54,166081163262603788288⟩
private theorem p94_785_localAshT6V0_14425 (h : Good p94_785_HitAshT6quotemint5423) :
    Gain.Rapid.FareGrid.After.Clear 14425 16650 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V0_16675 (h : Good p94_785_HitAshT6quotemint5423) :
    Gain.Rapid.FareGrid.After.Clear 16675 20675 122 130 23 23 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V0 checkTailAshT6V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT6V0 (hmint5323 : Good p94_785_HitAshT6quotemint5323) (hmint5423 : Good p94_785_HitAshT6quotemint5423) : Block 0 21 122 130 23 23 := by
  refine Fence.use_block_bound (J:=123) (M:=11000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_785_localAshT6V0_13075 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_785_localAshT6V0_13500 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 16650 (by decide) (p94_785_localAshT6V0_14425 hmint5423) ?_
  exact p94_785_localAshT6V0_16675 hmint5423
def p94_785_HitAshT6quotemint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
private theorem p94_785_localAshT6V1_13300 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13300 13600 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V1_13625 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13625 14275 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V1_14300 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 14300 15650 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V1_15675 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 15675 18425 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V1_18450 (h : Good p94_785_HitAshT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 18450 20675 131 141 23 23 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V1 checkTailAshT6V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT6V1 (hmint5623 : Good p94_785_HitAshT6quotemint5623) : Block 0 21 131 141 23 23 := by
  refine Fence.use_block_bound (J:=132) (M:=11800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13600 (by decide) (p94_785_localAshT6V1_13300 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 14275 (by decide) (p94_785_localAshT6V1_13625 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_785_localAshT6V1_14300 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 18425 (by decide) (p94_785_localAshT6V1_15675 hmint5623) ?_
  exact p94_785_localAshT6V1_18450 hmint5623
def p94_785_HitAshT6quotemint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
private theorem p94_785_localAshT6V2_13575 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13575 13800 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V2_13825 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13825 14375 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V2_14400 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14400 15700 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V2_15725 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 15725 18775 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V2_18800 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 18800 20675 142 151 23 23 12800 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V2 checkTailAshT6V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT6V2 (hmint6023 : Good p94_785_HitAshT6quotemint6023) : Block 0 21 142 151 23 23 := by
  refine Fence.use_block_bound (J:=143) (M:=12800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13800 (by decide) (p94_785_localAshT6V2_13575 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_785_localAshT6V2_13825 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 15700 (by decide) (p94_785_localAshT6V2_14400 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT6V2_15725 hmint6023) ?_
  exact p94_785_localAshT6V2_18800 hmint6023
private theorem p94_785_localAshT6V3_13825 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13825 14250 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V3_14275 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14275 15150 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V3_15175 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 15175 16975 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V3_17000 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 17000 20600 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT6V3_20625 (h : Good p94_785_HitAshT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 20625 20675 152 155 23 23 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT6V3 checkTailAshT6V3 h (by decide +kernel) (by decide +kernel)
theorem removeAshT6V3 (hmint6023 : Good p94_785_HitAshT6quotemint6023) : Block 0 21 152 155 23 23 := by
  refine Fence.use_block_bound (J:=153) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14250 (by decide) (p94_785_localAshT6V3_13825 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_785_localAshT6V3_14275 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT6V3_15175 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 20600 (by decide) (p94_785_localAshT6V3_17000 hmint6023) ?_
  exact p94_785_localAshT6V3_20625 hmint6023
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_785_HitAshT7quotemint6923 : Quote := ⟨69,23,10,2605602600411473920,57373191395761381,549,388,44,218650945952879378432⟩
private theorem p94_785_localAshT7V0_13925 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 13925 14875 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V0_14900 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 14900 16975 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V0_17000 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 17000 20675 156 171 23 23 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V0 checkTailAshT7V0 h (by decide +kernel) (by decide +kernel)
theorem removeAshT7V0 (hmint6923 : Good p94_785_HitAshT7quotemint6923) : Block 0 21 156 171 23 23 := by
  refine Fence.use_block_bound (J:=157) (M:=14000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_785_localAshT7V0_13925 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 16975 (by decide) (p94_785_localAshT7V0_14900 hmint6923) ?_
  exact p94_785_localAshT7V0_17000 hmint6923
private theorem p94_785_localAshT7V1_14325 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 14325 15100 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V1_15125 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 15125 16475 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V1_16500 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 16500 18775 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V1_18800 (h : Good p94_785_HitAshT7quotemint6923) :
    Gain.Rapid.FareGrid.After.Clear 18800 20675 172 177 23 23 15400 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V1 checkTailAshT7V1 h (by decide +kernel) (by decide +kernel)
theorem removeAshT7V1 (hmint6923 : Good p94_785_HitAshT7quotemint6923) : Block 0 21 172 177 23 23 := by
  refine Fence.use_block_bound (J:=173) (M:=15400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_785_localAshT7V1_14325 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 16475 (by decide) (p94_785_localAshT7V1_15125 hmint6923) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_785_localAshT7V1_16500 hmint6923) ?_
  exact p94_785_localAshT7V1_18800 hmint6923
def p94_785_HitAshT7quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_785_localAshT7V2_14475 (h : Good p94_785_HitAshT7quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14475 15825 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (by decide +kernel) (by decide +kernel)
def p94_785_HitAshT7quotemint7823 : Quote := ⟨78,23,8,2836186901332843520,44812514721933019,517,411,38,388571270791590117376⟩
private theorem p94_785_localAshT7V2_15850 (h : Good p94_785_HitAshT7quotemint7823) :
    Gain.Rapid.FareGrid.After.Clear 15850 18450 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_785_localAshT7V2_18475 (h : Good p94_785_HitAshT7quotemint7823) :
    Gain.Rapid.FareGrid.After.Clear 18475 20675 178 187 23 23 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPayAshT7V2 checkTailAshT7V2 h (by decide +kernel) (by decide +kernel)
theorem removeAshT7V2 (hmint7823 : Good p94_785_HitAshT7quotemint7823) (hmint8026 : Good p94_785_HitAshT7quotemint8026) : Block 0 21 178 187 23 23 := by
  refine Fence.use_block_bound (J:=179) (M:=16000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15825 (by decide) (p94_785_localAshT7V2_14475 hmint8026) ?_
  refine Gain.Rapid.FareGrid.After.partition 18450 (by decide) (p94_785_localAshT7V2_15850 hmint7823) ?_
  exact p94_785_localAshT7V2_18475 hmint7823
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

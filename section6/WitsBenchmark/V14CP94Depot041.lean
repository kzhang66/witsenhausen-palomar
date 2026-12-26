/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot040

@[expose] public section

/- V14NewAtlasCheckGold -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT0V0_12600 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12600 12875 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V0_12900 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12900 13300 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V0_13325 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13325 13950 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V0_13975 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13975 14850 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V0_14875 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14875 16100 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V0_16125 (h : Good p94_769_HitGoldT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16125 16425 76 77 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V0 checkTailGoldT0V0 checkDiscountGoldT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT0V0 (hfare24 : Good p94_769_HitGoldT0quotefare24) : Block 0 4 76 77 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_769_localGoldT0V0_12600 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_769_localGoldT0V0_12900 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13950 (by decide) (p94_769_localGoldT0V0_13325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT0V0_13975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16100 (by decide) (p94_769_localGoldT0V0_14875 hfare24) ?_
  exact p94_769_localGoldT0V0_16125 hfare24
def p94_769_HitGoldT0quotefare22 : Quote := ⟨43,22,33,1106804644422573056,219065917600666963,692,342,69,69232929148192743424⟩
private theorem p94_769_localGoldT0V1_12600 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 12600 13000 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V1_13025 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 13025 13700 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V1_13725 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 13725 14850 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V1_14875 (h : Good p94_769_HitGoldT0quotefare22) :
    Gain.Rapid.FareGrid.After.Clear 14875 16425 78 83 22 22 8600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V1 checkTailGoldT0V1 checkDiscountGoldT0V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT0V1 (hfare22 : Good p94_769_HitGoldT0quotefare22) : Block 0 4 78 83 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13000 (by decide) (p94_769_localGoldT0V1_12600 hfare22) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_769_localGoldT0V1_13025 hfare22) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT0V1_13725 hfare22) ?_
  exact p94_769_localGoldT0V1_14875 hfare22
def p94_769_HitGoldT0quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT0V2_12600 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12600 12750 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_12775 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12775 13025 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_13050 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13050 13425 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_13450 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13450 14000 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_14025 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14025 14825 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_14850 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14850 15950 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V2_15975 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15975 16425 84 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V2 checkTailGoldT0V2 checkDiscountGoldT0V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT0V2 (hafterQ4422 : Good p94_769_HitGoldT0quoteafterQ4422) : Block 0 4 84 89 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12750 (by decide) (p94_769_localGoldT0V2_12600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT0V2_12775 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13425 (by decide) (p94_769_localGoldT0V2_13050 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_769_localGoldT0V2_13450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14825 (by decide) (p94_769_localGoldT0V2_14025 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15950 (by decide) (p94_769_localGoldT0V2_14850 hafterQ4422) ?_
  exact p94_769_localGoldT0V2_15975 hafterQ4422
private theorem p94_769_localGoldT0V3_12600 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12600 12675 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_12700 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12700 12825 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_12850 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12850 13025 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13050 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13050 13300 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13325 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13325 13675 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_13700 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13700 14150 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_14175 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14175 14750 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_14775 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14775 15475 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_15500 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15500 16300 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT0V3_16325 (h : Good p94_769_HitGoldT0quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16325 16425 90 92 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT0V3 checkTailGoldT0V3 checkDiscountGoldT0V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT0V3 (hafterQ4422 : Good p94_769_HitGoldT0quoteafterQ4422) : Block 0 4 90 92 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12675 (by decide) (p94_769_localGoldT0V3_12600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 12825 (by decide) (p94_769_localGoldT0V3_12700 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT0V3_12850 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13300 (by decide) (p94_769_localGoldT0V3_13050 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_769_localGoldT0V3_13325 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT0V3_13700 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_769_localGoldT0V3_14175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT0V3_14775 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16300 (by decide) (p94_769_localGoldT0V3_15500 hafterQ4422) ?_
  exact p94_769_localGoldT0V3_16325 hafterQ4422
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT1quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT1V0_12625 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12625 12800 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_12825 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 12825 13075 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13100 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13100 13425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13450 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13450 13875 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_13900 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13900 14425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_14450 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14450 15075 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_15100 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15100 15800 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V0_15825 (h : Good p94_769_HitGoldT1quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15825 16425 93 93 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V0 checkTailGoldT1V0 checkDiscountGoldT1V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT1V0 (hafterQ4422 : Good p94_769_HitGoldT1quoteafterQ4422) : Block 0 4 93 93 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT1V0_12625 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13075 (by decide) (p94_769_localGoldT1V0_12825 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13425 (by decide) (p94_769_localGoldT1V0_13100 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 13875 (by decide) (p94_769_localGoldT1V0_13450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14425 (by decide) (p94_769_localGoldT1V0_13900 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_769_localGoldT1V0_14450 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15800 (by decide) (p94_769_localGoldT1V0_15100 hafterQ4422) ?_
  exact p94_769_localGoldT1V0_15825 hafterQ4422
def p94_769_HitGoldT1quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT1V1_12650 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12650 12875 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V1_12900 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12900 13450 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V1_13475 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13475 14800 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V1_14825 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14825 16425 94 95 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V1 checkTailGoldT1V1 checkDiscountGoldT1V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT1V1 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) : Block 0 4 94 95 22 22 := by
  refine Fence.use_block_bound (J:=106) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_769_localGoldT1V1_12650 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13450 (by decide) (p94_769_localGoldT1V1_12900 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14800 (by decide) (p94_769_localGoldT1V1_13475 hmint4522) ?_
  exact p94_769_localGoldT1V1_14825 hmint4522
private theorem p94_769_localGoldT1V2_12675 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12675 12700 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V2_12725 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12725 12800 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V2_12825 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12825 13025 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V2_13050 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13050 13525 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V2_13550 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13550 14625 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V2_14650 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14650 16425 96 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V2 checkTailGoldT1V2 checkDiscountGoldT1V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT1V2 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) : Block 0 4 96 97 22 22 := by
  refine Fence.use_block_bound (J:=107) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_769_localGoldT1V2_12675 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT1V2_12725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT1V2_12825 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_769_localGoldT1V2_13050 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14625 (by decide) (p94_769_localGoldT1V2_13550 hmint4522) ?_
  exact p94_769_localGoldT1V2_14650 hmint4522
private theorem p94_769_localGoldT1V3_12725 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12725 12900 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V3_12925 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT1V3_13350 (h : Good p94_769_HitGoldT1quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13350 14250 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (by decide +kernel) (by decide +kernel)
def p94_769_HitGoldT1quotemint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
private theorem p94_769_localGoldT1V3_14275 (h : Good p94_769_HitGoldT1quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14275 16425 98 98 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT1V3 checkTailGoldT1V3 checkDiscountGoldT1V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT1V3 (hmint4522 : Good p94_769_HitGoldT1quotemint4522) (hmint4622 : Good p94_769_HitGoldT1quotemint4622) : Block 0 4 98 98 22 22 := by
  refine Fence.use_block_bound (J:=109) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_769_localGoldT1V3_12725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_769_localGoldT1V3_12925 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14250 (by decide) (p94_769_localGoldT1V3_13350 hmint4522) ?_
  exact p94_769_localGoldT1V3_14275 hmint4622
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT2quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_769_localGoldT2V0_12750 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12750 13025 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V0_13050 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13050 13725 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V0_13750 (h : Good p94_769_HitGoldT2quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 13750 15325 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (by decide +kernel) (by decide +kernel)
def p94_769_HitGoldT2quotemint4722 : Quote := ⟨47,22,15,2375018299490104832,141946195342185708,643,369,60,135975755870056759296⟩
private theorem p94_769_localGoldT2V0_15350 (h : Good p94_769_HitGoldT2quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 15350 16425 99 102 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V0 checkTailGoldT2V0 checkDiscountGoldT2V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT2V0 (hmint4722 : Good p94_769_HitGoldT2quotemint4722) (hmint4723 : Good p94_769_HitGoldT2quotemint4723) : Block 0 4 99 102 22 22 := by
  refine Fence.use_block_bound (J:=110) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13025 (by decide) (p94_769_localGoldT2V0_12750 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13725 (by decide) (p94_769_localGoldT2V0_13050 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_769_localGoldT2V0_13750 hmint4723) ?_
  exact p94_769_localGoldT2V0_15350 hmint4722
def p94_769_HitGoldT2quotemint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
private theorem p94_769_localGoldT2V1_12850 (h : Good p94_769_HitGoldT2quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 12850 14975 103 104 22 22 9800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V1 checkTailGoldT2V1 checkDiscountGoldT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V1_15000 (h : Good p94_769_HitGoldT2quotemint4923) :
    Gain.Rapid.FareGrid.After.Clear 15000 16425 103 104 22 22 9800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V1 checkTailGoldT2V1 checkDiscountGoldT2V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT2V1 (hmint4923 : Good p94_769_HitGoldT2quotemint4923) : Block 0 4 103 104 22 22 := by
  refine Fence.use_block_bound (J:=114) (M:=9800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_769_localGoldT2V1_12850 hmint4923) ?_
  exact p94_769_localGoldT2V1_15000 hmint4923
def p94_769_HitGoldT2quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT2V2_13875 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 13975 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14000 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14000 14150 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14175 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14175 14375 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14400 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14400 14675 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_14700 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14700 15025 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_15050 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15050 15475 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_15500 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15500 16000 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_16025 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16025 16600 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V2_16625 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16625 16925 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V2 checkTailGoldT2V2 checkDiscountGoldT2V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT2V2 (hfare24 : Good p94_769_HitGoldT2quotefare24) : Block 5 6 76 79 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13975 (by decide) (p94_769_localGoldT2V2_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT2V2_14000 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_769_localGoldT2V2_14175 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14675 (by decide) (p94_769_localGoldT2V2_14400 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15025 (by decide) (p94_769_localGoldT2V2_14700 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT2V2_15050 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_769_localGoldT2V2_15500 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16600 (by decide) (p94_769_localGoldT2V2_16025 hfare24) ?_
  exact p94_769_localGoldT2V2_16625 hfare24
private theorem p94_769_localGoldT2V3_13875 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13875 14175 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V3_14200 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14200 14600 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V3_14625 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14625 15100 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V3_15125 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15125 15700 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V3_15725 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15725 16375 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT2V3_16400 (h : Good p94_769_HitGoldT2quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16400 16925 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT2V3 checkTailGoldT2V3 checkDiscountGoldT2V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT2V3 (hfare24 : Good p94_769_HitGoldT2quotefare24) : Block 5 6 80 80 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14175 (by decide) (p94_769_localGoldT2V3_13875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14600 (by decide) (p94_769_localGoldT2V3_14200 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_769_localGoldT2V3_14625 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15700 (by decide) (p94_769_localGoldT2V3_15125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16375 (by decide) (p94_769_localGoldT2V3_15725 hfare24) ?_
  exact p94_769_localGoldT2V3_16400 hfare24
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT3quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT3V0_13875 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 13875 14150 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V0_14175 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14175 14575 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V0_14600 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14600 15150 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V0_15175 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15175 15900 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V0_15925 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15925 16850 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V0_16875 (h : Good p94_769_HitGoldT3quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16875 16925 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V0 checkTailGoldT3V0 checkDiscountGoldT3V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT3V0 (hafterQ4422 : Good p94_769_HitGoldT3quoteafterQ4422) : Block 5 6 81 89 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_769_localGoldT3V0_13875 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 14575 (by decide) (p94_769_localGoldT3V0_14175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_769_localGoldT3V0_14600 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15900 (by decide) (p94_769_localGoldT3V0_15175 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16850 (by decide) (p94_769_localGoldT3V0_15925 hafterQ4422) ?_
  exact p94_769_localGoldT3V0_16875 hafterQ4422
def p94_769_HitGoldT3quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT3V1_13875 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 13875 14000 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V1_14025 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14025 14325 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V1_14350 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14350 15000 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V1_15025 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15025 16450 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V1_16475 (h : Good p94_769_HitGoldT3quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16475 16925 90 97 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V1 checkTailGoldT3V1 checkDiscountGoldT3V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT3V1 (hmint4522 : Good p94_769_HitGoldT3quotemint4522) : Block 5 6 90 97 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_769_localGoldT3V1_13875 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT3V1_14025 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_769_localGoldT3V1_14350 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16450 (by decide) (p94_769_localGoldT3V1_15025 hmint4522) ?_
  exact p94_769_localGoldT3V1_16475 hmint4522
def p94_769_HitGoldT3quotemint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
private theorem p94_769_localGoldT3V2_13925 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 13925 14025 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V2_14050 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14050 14325 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V2_14350 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 14350 15050 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V2_15075 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 15075 16825 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT3V2_16850 (h : Good p94_769_HitGoldT3quotemint4622) :
    Gain.Rapid.FareGrid.After.Clear 16850 16925 98 102 22 22 9200 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V2 checkTailGoldT3V2 checkDiscountGoldT3V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT3V2 (hmint4622 : Good p94_769_HitGoldT3quotemint4622) : Block 5 6 98 102 22 22 := by
  refine Fence.use_block_bound (J:=107) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14025 (by decide) (p94_769_localGoldT3V2_13925 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT3V2_14050 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 15050 (by decide) (p94_769_localGoldT3V2_14350 hmint4622) ?_
  refine Gain.Rapid.FareGrid.After.partition 16825 (by decide) (p94_769_localGoldT3V2_15075 hmint4622) ?_
  exact p94_769_localGoldT3V2_16850 hmint4622
def p94_769_HitGoldT3quotemint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
private theorem p94_769_localGoldT3V3_14050 (h : Good p94_769_HitGoldT3quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 14050 16925 103 104 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT3V3 checkTailGoldT3V3 checkDiscountGoldT3V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT3V3 (hmint4823 : Good p94_769_HitGoldT3quotemint4823) : Block 5 6 103 104 22 22 := by
  refine Fence.use_block_bound (J:=112) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_769_localGoldT3V3_14050 hmint4823
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT4quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_769_localGoldT4V0_14275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14525 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_14550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14550 14900 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_14925 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14925 15350 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_15375 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15375 15900 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_15925 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15925 16525 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_16550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16550 17225 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_17250 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17250 17950 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_17975 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17975 18650 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_18675 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18675 19300 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_19325 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19325 19850 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_19875 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19875 20275 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_20300 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20300 20600 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V0_20625 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20625 20675 76 79 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V0 checkTailGoldT4V0 checkDiscountGoldT4V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT4V0 (hfare24 : Good p94_769_HitGoldT4quotefare24) : Block 7 21 76 79 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_769_localGoldT4V0_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14900 (by decide) (p94_769_localGoldT4V0_14550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_769_localGoldT4V0_14925 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15900 (by decide) (p94_769_localGoldT4V0_15375 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16525 (by decide) (p94_769_localGoldT4V0_15925 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17225 (by decide) (p94_769_localGoldT4V0_16550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17950 (by decide) (p94_769_localGoldT4V0_17250 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18650 (by decide) (p94_769_localGoldT4V0_17975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19300 (by decide) (p94_769_localGoldT4V0_18675 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19850 (by decide) (p94_769_localGoldT4V0_19325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20275 (by decide) (p94_769_localGoldT4V0_19875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20600 (by decide) (p94_769_localGoldT4V0_20300 hfare24) ?_
  exact p94_769_localGoldT4V0_20625 hfare24
private theorem p94_769_localGoldT4V1_14275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 14725 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_14750 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14750 15325 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_15350 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15350 16000 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_16025 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16025 16750 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_16775 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16775 17525 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_17550 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 17550 18250 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_18275 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18275 18875 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_18900 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18900 19400 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_19425 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19425 19800 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_19825 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 19825 20100 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20125 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20125 20300 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20325 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20325 20450 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20475 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20475 20550 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20575 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20575 20625 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V1_20650 (h : Good p94_769_HitGoldT4quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 20650 20675 80 80 22 22 8400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V1 checkTailGoldT4V1 checkDiscountGoldT4V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT4V1 (hfare24 : Good p94_769_HitGoldT4quotefare24) : Block 7 21 80 80 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14725 (by decide) (p94_769_localGoldT4V1_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_769_localGoldT4V1_14750 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16000 (by decide) (p94_769_localGoldT4V1_15350 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16750 (by decide) (p94_769_localGoldT4V1_16025 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 17525 (by decide) (p94_769_localGoldT4V1_16775 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18250 (by decide) (p94_769_localGoldT4V1_17550 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18875 (by decide) (p94_769_localGoldT4V1_18275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19400 (by decide) (p94_769_localGoldT4V1_18900 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 19800 (by decide) (p94_769_localGoldT4V1_19425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20100 (by decide) (p94_769_localGoldT4V1_19825 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20300 (by decide) (p94_769_localGoldT4V1_20125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20450 (by decide) (p94_769_localGoldT4V1_20325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20550 (by decide) (p94_769_localGoldT4V1_20475 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 20625 (by decide) (p94_769_localGoldT4V1_20575 hfare24) ?_
  exact p94_769_localGoldT4V1_20650 hfare24
def p94_769_HitGoldT4quoteafterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
private theorem p94_769_localGoldT4V2_14275 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14275 14775 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V2_14800 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 14800 15475 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V2_15500 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 15500 16400 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V2_16425 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 16425 17525 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V2_17550 (h : Good p94_769_HitGoldT4quoteafterQ4422) :
    Gain.Rapid.FareGrid.After.Clear 17550 18775 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
def p94_769_HitGoldT4quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_769_localGoldT4V2_18800 (h : Good p94_769_HitGoldT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18800 20050 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V2_20075 (h : Good p94_769_HitGoldT4quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 20075 20675 81 89 22 22 8800 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V2 checkTailGoldT4V2 checkDiscountGoldT4V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT4V2 (hafterQ4422 : Good p94_769_HitGoldT4quoteafterQ4422) (hafterQ4424 : Good p94_769_HitGoldT4quoteafterQ4424) : Block 7 21 81 89 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14775 (by decide) (p94_769_localGoldT4V2_14275 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 15475 (by decide) (p94_769_localGoldT4V2_14800 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 16400 (by decide) (p94_769_localGoldT4V2_15500 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 17525 (by decide) (p94_769_localGoldT4V2_16425 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 18775 (by decide) (p94_769_localGoldT4V2_17550 hafterQ4422) ?_
  refine Gain.Rapid.FareGrid.After.partition 20050 (by decide) (p94_769_localGoldT4V2_18800 hafterQ4424) ?_
  exact p94_769_localGoldT4V2_20075 hafterQ4424
def p94_769_HitGoldT4quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT4V3_14275 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14275 14525 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V3_14550 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14550 15100 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V3_15125 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15125 16275 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V3_16300 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16300 18675 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT4V3_18700 (h : Good p94_769_HitGoldT4quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 90 98 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT4V3 checkTailGoldT4V3 checkDiscountGoldT4V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT4V3 (hmint4522 : Good p94_769_HitGoldT4quotemint4522) : Block 7 21 90 98 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_769_localGoldT4V3_14275 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15100 (by decide) (p94_769_localGoldT4V3_14550 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16275 (by decide) (p94_769_localGoldT4V3_15125 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_769_localGoldT4V3_16300 hmint4522) ?_
  exact p94_769_localGoldT4V3_18700 hmint4522
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT5quotemint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
private theorem p94_769_localGoldT5V0_14275 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14275 14400 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_14425 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14425 14700 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_14725 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 14725 15225 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_15250 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 15250 16150 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_16175 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 16175 17725 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_17750 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 17750 20250 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V0_20275 (h : Good p94_769_HitGoldT5quotemint4522) :
    Gain.Rapid.FareGrid.After.Clear 20275 20675 99 103 22 22 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V0 checkTailGoldT5V0 checkDiscountGoldT5V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT5V0 (hmint4522 : Good p94_769_HitGoldT5quotemint4522) : Block 7 21 99 103 22 22 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_769_localGoldT5V0_14275 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_769_localGoldT5V0_14425 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_769_localGoldT5V0_14725 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 16150 (by decide) (p94_769_localGoldT5V0_15250 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 17725 (by decide) (p94_769_localGoldT5V0_16175 hmint4522) ?_
  refine Gain.Rapid.FareGrid.After.partition 20250 (by decide) (p94_769_localGoldT5V0_17750 hmint4522) ?_
  exact p94_769_localGoldT5V0_20275 hmint4522
def p94_769_HitGoldT5quotemint4722 : Quote := ⟨47,22,15,2375018299490104832,141946195342185708,643,369,60,135975755870056759296⟩
private theorem p94_769_localGoldT5V1_14350 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 14350 17275 104 104 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V1 checkTailGoldT5V1 checkDiscountGoldT5V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V1_17300 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 17300 20675 104 104 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V1 checkTailGoldT5V1 checkDiscountGoldT5V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT5V1 (hmint4722 : Good p94_769_HitGoldT5quotemint4722) : Block 7 21 104 104 22 22 := by
  refine Fence.use_block_bound (J:=104) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 17275 (by decide) (p94_769_localGoldT5V1_14350 hmint4722) ?_
  exact p94_769_localGoldT5V1_17300 hmint4722
def p94_769_HitGoldT5quotemint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
private theorem p94_769_localGoldT5V2_12625 (h : Good p94_769_HitGoldT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12625 12950 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V2_12975 (h : Good p94_769_HitGoldT5quotemint4723) :
    Gain.Rapid.FareGrid.After.Clear 12975 13700 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V2_13725 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 13725 15300 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V2_15325 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 15325 19450 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V2_19475 (h : Good p94_769_HitGoldT5quotemint4722) :
    Gain.Rapid.FareGrid.After.Clear 19475 20675 105 105 22 22 9400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V2 checkTailGoldT5V2 checkDiscountGoldT5V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT5V2 (hmint4722 : Good p94_769_HitGoldT5quotemint4722) (hmint4723 : Good p94_769_HitGoldT5quotemint4723) : Block 0 21 105 105 22 22 := by
  refine Fence.use_block_bound (J:=105) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_769_localGoldT5V2_12625 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_769_localGoldT5V2_12975 hmint4723) ?_
  refine Gain.Rapid.FareGrid.After.partition 15300 (by decide) (p94_769_localGoldT5V2_13725 hmint4722) ?_
  refine Gain.Rapid.FareGrid.After.partition 19450 (by decide) (p94_769_localGoldT5V2_15325 hmint4722) ?_
  exact p94_769_localGoldT5V2_19475 hmint4722
def p94_769_HitGoldT5quotemint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
private theorem p94_769_localGoldT5V3_12650 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 12650 12925 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V3_12950 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 12950 13550 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V3_13575 (h : Good p94_769_HitGoldT5quotemint4823) :
    Gain.Rapid.FareGrid.After.Clear 13575 14850 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (by decide +kernel) (by decide +kernel)
def p94_769_HitGoldT5quotemint4822 : Quote := ⟨48,22,15,2375018299490104832,130677047580597661,642,364,60,119998183381895413760⟩
private theorem p94_769_localGoldT5V3_14875 (h : Good p94_769_HitGoldT5quotemint4822) :
    Gain.Rapid.FareGrid.After.Clear 14875 17950 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT5V3_17975 (h : Good p94_769_HitGoldT5quotemint4822) :
    Gain.Rapid.FareGrid.After.Clear 17975 20675 106 109 22 22 9600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT5V3 checkTailGoldT5V3 checkDiscountGoldT5V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT5V3 (hmint4822 : Good p94_769_HitGoldT5quotemint4822) (hmint4823 : Good p94_769_HitGoldT5quotemint4823) : Block 0 21 106 109 22 22 := by
  refine Fence.use_block_bound (J:=106) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_769_localGoldT5V3_12650 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 13550 (by decide) (p94_769_localGoldT5V3_12950 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_769_localGoldT5V3_13575 hmint4823) ?_
  refine Gain.Rapid.FareGrid.After.partition 17950 (by decide) (p94_769_localGoldT5V3_14875 hmint4822) ?_
  exact p94_769_localGoldT5V3_17975 hmint4822
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT6quotemint5022 : Quote := ⟨50,22,14,2375018299490104832,127371969328614109,620,379,56,174596326590449942528⟩
private theorem p94_769_localGoldT6V0_12750 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 12750 12800 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V0_12825 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 12825 13000 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V0_13025 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 13025 13500 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V0_13525 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 13525 14750 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V0_14775 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 14775 18000 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V0_18025 (h : Good p94_769_HitGoldT6quotemint5022) :
    Gain.Rapid.FareGrid.After.Clear 18025 20675 110 116 22 22 10000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V0 checkTailGoldT6V0 checkDiscountGoldT6V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT6V0 (hmint5022 : Good p94_769_HitGoldT6quotemint5022) : Block 0 21 110 116 22 22 := by
  refine Fence.use_block_bound (J:=110) (M:=10000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12800 (by decide) (p94_769_localGoldT6V0_12750 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 13000 (by decide) (p94_769_localGoldT6V0_12825 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_769_localGoldT6V0_13025 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_769_localGoldT6V0_13525 hmint5022) ?_
  refine Gain.Rapid.FareGrid.After.partition 18000 (by decide) (p94_769_localGoldT6V0_14775 hmint5022) ?_
  exact p94_769_localGoldT6V0_18025 hmint5022
def p94_769_HitGoldT6quotemint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
private theorem p94_769_localGoldT6V1_12925 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V1_13350 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 13350 14325 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V1_14350 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 14350 16700 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V1_16725 (h : Good p94_769_HitGoldT6quotemint5323) :
    Gain.Rapid.FareGrid.After.Clear 16725 20675 117 126 22 22 10600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V1 checkTailGoldT6V1 checkDiscountGoldT6V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT6V1 (hmint5323 : Good p94_769_HitGoldT6quotemint5323) : Block 0 21 117 126 22 22 := by
  refine Fence.use_block_bound (J:=117) (M:=10600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_769_localGoldT6V1_12925 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_769_localGoldT6V1_13350 hmint5323) ?_
  refine Gain.Rapid.FareGrid.After.partition 16700 (by decide) (p94_769_localGoldT6V1_14350 hmint5323) ?_
  exact p94_769_localGoldT6V1_16725 hmint5323
def p94_769_HitGoldT6quotemint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
private theorem p94_769_localGoldT6V2_13175 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13175 13725 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V2_13750 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 13750 14975 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V2_15000 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 15000 17750 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V2_17775 (h : Good p94_769_HitGoldT6quotemint5623) :
    Gain.Rapid.FareGrid.After.Clear 17775 20675 127 138 22 22 11400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V2 checkTailGoldT6V2 checkDiscountGoldT6V2 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT6V2 (hmint5623 : Good p94_769_HitGoldT6quotemint5623) : Block 0 21 127 138 22 22 := by
  refine Fence.use_block_bound (J:=127) (M:=11400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13725 (by decide) (p94_769_localGoldT6V2_13175 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 14975 (by decide) (p94_769_localGoldT6V2_13750 hmint5623) ?_
  refine Gain.Rapid.FareGrid.After.partition 17750 (by decide) (p94_769_localGoldT6V2_15000 hmint5623) ?_
  exact p94_769_localGoldT6V2_17775 hmint5623
def p94_769_HitGoldT6quotemint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
private theorem p94_769_localGoldT6V3_13475 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13475 13750 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V3_13775 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 13775 14450 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V3_14475 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 14475 16125 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V3_16150 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 16150 20225 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT6V3_20250 (h : Good p94_769_HitGoldT6quotemint6023) :
    Gain.Rapid.FareGrid.After.Clear 20250 20675 139 151 22 22 12400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT6V3 checkTailGoldT6V3 checkDiscountGoldT6V3 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT6V3 (hmint6023 : Good p94_769_HitGoldT6quotemint6023) : Block 0 21 139 151 22 22 := by
  refine Fence.use_block_bound (J:=139) (M:=12400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_769_localGoldT6V3_13475 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_769_localGoldT6V3_13775 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 16125 (by decide) (p94_769_localGoldT6V3_14475 hmint6023) ?_
  refine Gain.Rapid.FareGrid.After.partition 20225 (by decide) (p94_769_localGoldT6V3_16150 hmint6023) ?_
  exact p94_769_localGoldT6V3_20250 hmint6023
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_769_HitGoldT7quotemint6722 : Quote := ⟨67,22,10,2605602600411473920,61466902826438593,550,391,44,235680389218582495232⟩
private theorem p94_769_localGoldT7V0_13800 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 13800 14700 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT7V0_14725 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 14725 16725 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT7V0_16750 (h : Good p94_769_HitGoldT7quotemint6722) :
    Gain.Rapid.FareGrid.After.Clear 16750 20675 152 171 22 22 13600 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V0 checkTailGoldT7V0 checkDiscountGoldT7V0 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT7V0 (hmint6722 : Good p94_769_HitGoldT7quotemint6722) : Block 0 21 152 171 22 22 := by
  refine Fence.use_block_bound (J:=152) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_769_localGoldT7V0_13800 hmint6722) ?_
  refine Gain.Rapid.FareGrid.After.partition 16725 (by decide) (p94_769_localGoldT7V0_14725 hmint6722) ?_
  exact p94_769_localGoldT7V0_16750 hmint6722
def p94_769_HitGoldT7quotemint7622 : Quote := ⟨76,22,7,3066771202254213120,31567055741948719,527,390,40,229861419675547598848⟩
private theorem p94_769_localGoldT7V1_14300 (h : Good p94_769_HitGoldT7quotemint7622) :
    Gain.Rapid.FareGrid.After.Clear 14300 16225 172 187 22 22 15400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V1 checkTailGoldT7V1 checkDiscountGoldT7V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_769_localGoldT7V1_16250 (h : Good p94_769_HitGoldT7quotemint7622) :
    Gain.Rapid.FareGrid.After.Clear 16250 20675 172 187 22 22 15400 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGoldT7V1 checkTailGoldT7V1 checkDiscountGoldT7V1 h (by decide +kernel) (by decide +kernel)
theorem removeGoldT7V1 (hmint7622 : Good p94_769_HitGoldT7quotemint7622) : Block 0 21 172 187 22 22 := by
  refine Fence.use_block_bound (J:=172) (M:=15400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16225 (by decide) (p94_769_localGoldT7V1_14300 hmint7622) ?_
  exact p94_769_localGoldT7V1_16250 hmint7622
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

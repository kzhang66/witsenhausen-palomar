/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot044
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasCheckSage -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT0quotefare25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
private theorem p94_797_localSageT0V0_12350 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12350 12775 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V0_12800 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12800 13500 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V0_13525 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 13525 14650 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V0_14675 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14675 16400 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V0_16425 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 16425 16925 76 84 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V0 checkTailSageT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeSageT0V0 (hfare25 : Good p94_797_HitSageT0quotefare25) : Block 0 6 76 84 25 25 := by
  refine Fence.use_block_bound (J:=94) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12775 (by decide) (p94_797_localSageT0V0_12350 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 13500 (by decide) (p94_797_localSageT0V0_12800 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14650 (by decide) (p94_797_localSageT0V0_13525 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 16400 (by decide) (p94_797_localSageT0V0_14675 hfare25) ?_
  exact p94_797_localSageT0V0_16425 hfare25
private theorem p94_797_localSageT0V1_12550 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12550 12875 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V1_12900 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 12900 13350 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V1_13375 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 13375 14000 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V1_14025 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14025 14850 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V1_14875 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14875 15925 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V1_15950 (h : Good p94_797_HitSageT0quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 15950 16925 85 89 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V1 checkTailSageT0V1 h (by decide +kernel) (by decide +kernel)
theorem removeSageT0V1 (hfare25 : Good p94_797_HitSageT0quotefare25) : Block 0 6 85 89 25 25 := by
  refine Fence.use_block_bound (J:=102) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_797_localSageT0V1_12550 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 13350 (by decide) (p94_797_localSageT0V1_12900 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_797_localSageT0V1_13375 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_797_localSageT0V1_14025 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 15925 (by decide) (p94_797_localSageT0V1_14875 hfare25) ?_
  exact p94_797_localSageT0V1_15950 hfare25
def p94_797_HitSageT0quoteafterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
private theorem p94_797_localSageT0V2_12650 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 12650 12975 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V2_13000 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 13000 13525 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V2_13550 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 13550 14375 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V2_14400 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 14400 15625 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT0V2_15650 (h : Good p94_797_HitSageT0quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 15650 16925 90 98 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V2 checkTailSageT0V2 h (by decide +kernel) (by decide +kernel)
theorem removeSageT0V2 (hafterQ4425 : Good p94_797_HitSageT0quoteafterQ4425) : Block 0 6 90 98 25 25 := by
  refine Fence.use_block_bound (J:=106) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12975 (by decide) (p94_797_localSageT0V2_12650 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_797_localSageT0V2_13000 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_797_localSageT0V2_13550 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 15625 (by decide) (p94_797_localSageT0V2_14400 hafterQ4425) ?_
  exact p94_797_localSageT0V2_15650 hafterQ4425
def p94_797_HitSageT0quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_797_localSageT0V3_12850 (h : Good p94_797_HitSageT0quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12850 16925 99 104 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT0V3 checkTailSageT0V3 h (by decide +kernel) (by decide +kernel)
theorem removeSageT0V3 (hmint4826 : Good p94_797_HitSageT0quotemint4826) : Block 0 6 99 104 25 25 := by
  refine Fence.use_block_bound (J:=114) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_797_localSageT0V3_12850 hmint4826
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT1quotefare25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
private theorem p94_797_localSageT1V0_14275 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 14275 15000 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V0_15025 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 15025 16025 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V0_16050 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 16050 17375 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V0_17400 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 17400 18975 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V0_19000 (h : Good p94_797_HitSageT1quotefare25) :
    Gain.Rapid.FareGrid.After.Clear 19000 20675 76 86 25 25 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V0 checkTailSageT1V0 h (by decide +kernel) (by decide +kernel)
theorem removeSageT1V0 (hfare25 : Good p94_797_HitSageT1quotefare25) : Block 7 21 76 86 25 25 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15000 (by decide) (p94_797_localSageT1V0_14275 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_797_localSageT1V0_15025 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 17375 (by decide) (p94_797_localSageT1V0_16050 hfare25) ?_
  refine Gain.Rapid.FareGrid.After.partition 18975 (by decide) (p94_797_localSageT1V0_17400 hfare25) ?_
  exact p94_797_localSageT1V0_19000 hfare25
def p94_797_HitSageT1quoteafterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
private theorem p94_797_localSageT1V1_14275 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 14275 15800 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V1_15825 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 15825 18075 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V1_18100 (h : Good p94_797_HitSageT1quoteafterQ4425) :
    Gain.Rapid.FareGrid.After.Clear 18100 20675 87 96 25 25 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V1 checkTailSageT1V1 h (by decide +kernel) (by decide +kernel)
theorem removeSageT1V1 (hafterQ4425 : Good p94_797_HitSageT1quoteafterQ4425) : Block 7 21 87 96 25 25 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15800 (by decide) (p94_797_localSageT1V1_14275 hafterQ4425) ?_
  refine Gain.Rapid.FareGrid.After.partition 18075 (by decide) (p94_797_localSageT1V1_15825 hafterQ4425) ?_
  exact p94_797_localSageT1V1_18100 hafterQ4425
def p94_797_HitSageT1quotemint4526 : Quote := ⟨45,26,21,1913849697647365888,204904792633838815,675,360,66,108578846420293140480⟩
private theorem p94_797_localSageT1V2_14325 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 14325 15600 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V2_15625 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 15625 18075 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V2_18100 (h : Good p94_797_HitSageT1quotemint4526) :
    Gain.Rapid.FareGrid.After.Clear 18100 20675 97 104 25 25 9000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V2 checkTailSageT1V2 h (by decide +kernel) (by decide +kernel)
theorem removeSageT1V2 (hmint4526 : Good p94_797_HitSageT1quotemint4526) : Block 7 21 97 104 25 25 := by
  refine Fence.use_block_bound (J:=103) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15600 (by decide) (p94_797_localSageT1V2_14325 hmint4526) ?_
  refine Gain.Rapid.FareGrid.After.partition 18075 (by decide) (p94_797_localSageT1V2_15625 hmint4526) ?_
  exact p94_797_localSageT1V2_18100 hmint4526
def p94_797_HitSageT1quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_797_localSageT1V3_12750 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V3_13425 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 13425 14700 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V3_14725 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 14725 17175 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT1V3_17200 (h : Good p94_797_HitSageT1quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 17200 20675 105 115 25 25 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT1V3 checkTailSageT1V3 h (by decide +kernel) (by decide +kernel)
theorem removeSageT1V3 (hmint4826 : Good p94_797_HitSageT1quotemint4826) : Block 0 21 105 115 25 25 := by
  refine Fence.use_block_bound (J:=110) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_797_localSageT1V3_12750 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 14700 (by decide) (p94_797_localSageT1V3_13425 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 17175 (by decide) (p94_797_localSageT1V3_14725 hmint4826) ?_
  exact p94_797_localSageT1V3_17200 hmint4826
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_797_HitSageT2quotemint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
private theorem p94_797_localSageT2V0_13025 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13025 14150 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT2V0_14175 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 14175 16600 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT2V0_16625 (h : Good p94_797_HitSageT2quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 16625 20675 116 132 25 25 10600 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V0 checkTailSageT2V0 h (by decide +kernel) (by decide +kernel)
theorem removeSageT2V0 (hmint5326 : Good p94_797_HitSageT2quotemint5326) : Block 0 21 116 132 25 25 := by
  refine Fence.use_block_bound (J:=121) (M:=10600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14150 (by decide) (p94_797_localSageT2V0_13025 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 16600 (by decide) (p94_797_localSageT2V0_14175 hmint5326) ?_
  exact p94_797_localSageT2V0_16625 hmint5326
def p94_797_HitSageT2quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_797_localSageT2V1_13425 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13425 14325 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT2V1_14350 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14350 16575 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT2V1_16600 (h : Good p94_797_HitSageT2quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 16600 20675 133 154 25 25 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V1 checkTailSageT2V1 h (by decide +kernel) (by decide +kernel)
theorem removeSageT2V1 (hmint6026 : Good p94_797_HitSageT2quotemint6026) : Block 0 21 133 154 25 25 := by
  refine Fence.use_block_bound (J:=137) (M:=12000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14325 (by decide) (p94_797_localSageT2V1_13425 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 16575 (by decide) (p94_797_localSageT2V1_14350 hmint6026) ?_
  exact p94_797_localSageT2V1_16600 hmint6026
def p94_797_HitSageT2quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_797_localSageT2V2_13950 (h : Good p94_797_HitSageT2quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 13950 16025 155 177 25 25 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V2 checkTailSageT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_797_localSageT2V2_16050 (h : Good p94_797_HitSageT2quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16050 20675 155 177 25 25 14000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V2 checkTailSageT2V2 h (by decide +kernel) (by decide +kernel)
theorem removeSageT2V2 (hmint6926 : Good p94_797_HitSageT2quotemint6926) : Block 0 21 155 177 25 25 := by
  refine Fence.use_block_bound (J:=158) (M:=14000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_797_localSageT2V2_13950 hmint6926) ?_
  exact p94_797_localSageT2V2_16050 hmint6926
def p94_797_HitSageT2quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_797_localSageT2V3_14525 (h : Good p94_797_HitSageT2quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14525 20675 178 187 25 25 16000 :=
  Gain.Rapid.FareGrid.After.cover checkPaySageT2V3 checkTailSageT2V3 h (by decide +kernel) (by decide +kernel)
theorem removeSageT2V3 (hmint8026 : Good p94_797_HitSageT2quotemint8026) : Block 0 21 178 187 25 25 := by
  refine Fence.use_block_bound (J:=181) (M:=16000) ?_ (by decide +kernel) (by decide +kernel)
  exact p94_797_localSageT2V3_14525 hmint8026
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planIceT0V0 : Plan := ⟨76,27⟩
def hatIceT0V0 : Strip := [(0,301799),
   (10,258201),
   (30,28361),
   (40,394283),
   (50,511033),
   (60,2866067),
   (70,4200256),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V0 : Gain.Fare.After.Paid planIceT0V0 (86+1) hatIceT0V0 := by decide +kernel
theorem checkTailIceT0V0 : Tail planIceT0V0 hatIceT0V0 := by decide +kernel
def planIceT0V1 : Plan := ⟨87,27⟩
def hatIceT0V1 : Strip := [(0,299208),
   (10,223344),
   (20,37448),
   (40,124356),
   (50,599371),
   (60,477938),
   (70,5287052),
   (80,1511283),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V1 : Gain.Fare.After.Paid planIceT0V1 (91+1) hatIceT0V1 := by decide +kernel
theorem checkTailIceT0V1 : Tail planIceT0V1 hatIceT0V1 := by decide +kernel
def planIceT0V2 : Plan := ⟨92,27⟩
def hatIceT0V2 : Strip := [(0,298743),
   (10,298077),
   (20,3180),
   (40,16677),
   (50,570013),
   (60,468133),
   (70,3381649),
   (80,3523528),
   (90,4515825),
   (100,6065680),
   (110,458495),
   (120,694859),
   (130,706369),
   (140,838389),
   (150,1240167),
   (160,1968695),
   (180,3791521),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V2 : Gain.Fare.After.Paid planIceT0V2 (98+1) hatIceT0V2 := by decide +kernel
theorem checkTailIceT0V2 : Tail planIceT0V2 hatIceT0V2 := by decide +kernel
def planIceT0V3 : Plan := ⟨99,27⟩
def hatIceT0V3 : Strip := [(0,297406),
   (10,361346),
   (20,21248),
   (40,26242),
   (50,314486),
   (60,544403),
   (70,452086),
   (80,6525532),
   (90,1103516),
   (100,9080679),
   (110,853177),
   (120,451439),
   (130,681644),
   (140,781736),
   (150,1061183),
   (160,1996387),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT0V3 : Gain.Fare.After.Paid planIceT0V3 (109+1) hatIceT0V3 := by decide +kernel
theorem checkTailIceT0V3 : Tail planIceT0V3 hatIceT0V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT0 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_799_quoteafterQ4226 : Quote := ⟨42,26,37,991512493961888384,264134881209659798,713,341,73,67523562036997439488⟩
private theorem p94_799_localIceT0V0_12325 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12325 12725 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V0_12750 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V0_13425 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 13425 14500 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V0_14525 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 14525 16225 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V0_16250 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 16250 18750 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V0_18775 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 18775 20675 76 86 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V0 checkTailIceT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeIceT0V0 (hafterQ4226 : Good p94_799_quoteafterQ4226) : Block 0 21 76 86 26 26 := by
  refine use_block (J:=93) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_799_localIceT0V0_12325 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_799_localIceT0V0_12750 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 14500 (by decide) (p94_799_localIceT0V0_13425 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 16225 (by decide) (p94_799_localIceT0V0_14525 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 18750 (by decide) (p94_799_localIceT0V0_16250 hafterQ4226) ?_
  exact p94_799_localIceT0V0_18775 hafterQ4226
private theorem p94_799_localIceT0V1_12375 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12375 12925 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_12950 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 12950 13750 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_13775 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 13775 14875 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_14900 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 14900 16325 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_16350 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 16350 18000 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_18025 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 18025 19700 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V1_19725 (h : Good p94_799_quoteafterQ4226) :
    Gain.Rapid.FareGrid.After.Clear 19725 20675 87 91 26 26 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V1 checkTailIceT0V1 h (by decide +kernel) (by decide +kernel)
theorem removeIceT0V1 (hafterQ4226 : Good p94_799_quoteafterQ4226) : Block 0 21 87 91 26 26 := by
  refine use_block (J:=95) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12925 (by decide) (p94_799_localIceT0V1_12375 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_799_localIceT0V1_12950 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 14875 (by decide) (p94_799_localIceT0V1_13775 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 16325 (by decide) (p94_799_localIceT0V1_14900 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 18000 (by decide) (p94_799_localIceT0V1_16350 hafterQ4226) ?_
  refine Gain.Rapid.FareGrid.After.partition 19700 (by decide) (p94_799_localIceT0V1_18025 hafterQ4226) ?_
  exact p94_799_localIceT0V1_19725 hafterQ4226
def p94_799_quoteafterQ4326 : Quote := ⟨43,26,32,1222096794883257856,246575695794587414,702,345,71,74625077048150999040⟩
private theorem p94_799_localIceT0V2_12500 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 12500 12875 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_12900 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 12900 13475 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_13500 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 13500 14375 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_14400 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 14400 15650 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_15675 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 15675 17325 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_17350 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 17350 19300 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V2_19325 (h : Good p94_799_quoteafterQ4326) :
    Gain.Rapid.FareGrid.After.Clear 19325 20675 92 98 26 26 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V2 checkTailIceT0V2 h (by decide +kernel) (by decide +kernel)
theorem removeIceT0V2 (hafterQ4326 : Good p94_799_quoteafterQ4326) : Block 0 21 92 98 26 26 := by
  refine use_block (J:=100) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12875 (by decide) (p94_799_localIceT0V2_12500 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 13475 (by decide) (p94_799_localIceT0V2_12900 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 14375 (by decide) (p94_799_localIceT0V2_13500 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_799_localIceT0V2_14400 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 17325 (by decide) (p94_799_localIceT0V2_15675 hafterQ4326) ?_
  refine Gain.Rapid.FareGrid.After.partition 19300 (by decide) (p94_799_localIceT0V2_17350 hafterQ4326) ?_
  exact p94_799_localIceT0V2_19325 hafterQ4326
def p94_799_quotemint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
private theorem p94_799_localIceT0V3_12650 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 12650 13050 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V3_13075 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 13075 14050 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V3_14075 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 14075 16425 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_799_localIceT0V3_16450 (h : Good p94_799_quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 16450 20675 99 109 26 26 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT0V3 checkTailIceT0V3 h (by decide +kernel) (by decide +kernel)
theorem removeIceT0V3 (hmint4626 : Good p94_799_quotemint4626) : Block 0 21 99 109 26 26 := by
  refine use_block (J:=106) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13050 (by decide) (p94_799_localIceT0V3_12650 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_799_localIceT0V3_13075 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 16425 (by decide) (p94_799_localIceT0V3_14075 hmint4626) ?_
  exact p94_799_localIceT0V3_16450 hmint4626
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planIceT1V0 : Plan := ⟨110,27⟩
def hatIceT1V0 : Strip := [(0,295751),
   (10,437542),
   (20,106707),
   (30,8396),
   (40,31604),
   (50,6400),
   (60,536831),
   (70,421992),
   (80,1884708),
   (90,4830069),
   (100,5547825),
   (110,5105680),
   (120,444055),
   (130,681738),
   (140,755931),
   (150,810972),
   (160,1897878),
   (180,3235921),
   (200,3864800),
   (220,3790400),
   (240,4304800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V0 : Gain.Fare.After.Paid planIceT1V0 (128+1) hatIceT1V0 := by decide +kernel
theorem checkTailIceT1V0 : Tail planIceT1V0 hatIceT1V0 := by decide +kernel
def planIceT1V1 : Plan := ⟨129,27⟩
def hatIceT1V1 : Strip := [(0,292895),
   (10,440833),
   (20,260177),
   (30,6095),
   (60,34112),
   (70,570937),
   (80,403348),
   (90,381793),
   (100,6059759),
   (110,6173876),
   (120,4625680),
   (130,442055),
   (140,681644),
   (150,752119),
   (160,1520057),
   (180,2624620),
   (200,3870000),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V1 : Gain.Fare.After.Paid planIceT1V1 (150+1) hatIceT1V1 := by decide +kernel
theorem checkTailIceT1V1 : Tail planIceT1V1 hatIceT1V1 := by decide +kernel
def planIceT1V2 : Plan := ⟨151,27⟩
def hatIceT1V2 : Strip := [(0,289588),
   (10,427162),
   (20,298232),
   (30,25018),
   (60,30040),
   (70,9960),
   (80,535747),
   (90,454003),
   (100,350863),
   (110,3878142),
   (120,7293070),
   (130,5585680),
   (140,446055),
   (150,685739),
   (160,1156124),
   (180,2271148),
   (200,3203429),
   (220,3889600),
   (240,3700849),
   (260,4369551),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V2 : Gain.Fare.After.Paid planIceT1V2 (167+1) hatIceT1V2 := by decide +kernel
theorem checkTailIceT1V2 : Tail planIceT1V2 hatIceT1V2 := by decide +kernel
def planIceT1V3 : Plan := ⟨168,27⟩
def hatIceT1V3 : Strip := [(0,287033),
   (10,417966),
   (20,345298),
   (30,109703),
   (40,39831),
   (50,169),
   (80,400),
   (90,649365),
   (100,401285),
   (110,319458),
   (120,2569834),
   (130,9999483),
   (140,4145680),
   (150,440055),
   (160,1055704),
   (180,1929115),
   (200,2635421),
   (220,3894200),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayIceT1V3 : Gain.Fare.After.Paid planIceT1V3 (187+1) hatIceT1V3 := by decide +kernel
theorem checkTailIceT1V3 : Tail planIceT1V3 hatIceT1V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitIceT1 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_801_quotemint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
private theorem p94_801_localIceT1V0_12925 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 12925 13750 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V0_13775 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13775 15875 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V0_15900 (h : Good p94_801_quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 15900 20675 110 128 26 26 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V0 checkTailIceT1V0 h (by decide +kernel) (by decide +kernel)
theorem removeIceT1V0 (hmint5126 : Good p94_801_quotemint5126) : Block 0 21 110 128 26 26 := by
  refine use_block (J:=117) (M:=10200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13750 (by decide) (p94_801_localIceT1V0_12925 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 15875 (by decide) (p94_801_localIceT1V0_13775 hmint5126) ?_
  exact p94_801_localIceT1V0_15900 hmint5126
def p94_801_quotemint5626 : Quote := ⟨56,26,15,2144433998568735488,126348306019882293,606,380,54,179016253641247195136⟩
private theorem p94_801_localIceT1V1_13375 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 13375 14600 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V1_14625 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 14625 17200 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V1_17225 (h : Good p94_801_quotemint5626) :
    Gain.Rapid.FareGrid.After.Clear 17225 20675 129 150 26 26 11800 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V1 checkTailIceT1V1 h (by decide +kernel) (by decide +kernel)
theorem removeIceT1V1 (hmint5626 : Good p94_801_quotemint5626) : Block 0 21 129 150 26 26 := by
  refine use_block (J:=135) (M:=11800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14600 (by decide) (p94_801_localIceT1V1_13375 hmint5626) ?_
  refine Gain.Rapid.FareGrid.After.partition 17200 (by decide) (p94_801_localIceT1V1_14625 hmint5626) ?_
  exact p94_801_localIceT1V1_17225 hmint5626
def p94_801_quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_801_localIceT1V2_13900 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13900 15175 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V2_15200 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 15200 17725 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V2_17750 (h : Good p94_801_quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 17750 20675 151 167 26 26 13600 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V2 checkTailIceT1V2 h (by decide +kernel) (by decide +kernel)
theorem removeIceT1V2 (hmint6026 : Good p94_801_quotemint6026) : Block 0 21 151 167 26 26 := by
  refine use_block (J:=156) (M:=13600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15175 (by decide) (p94_801_localIceT1V2_13900 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 17725 (by decide) (p94_801_localIceT1V2_15200 hmint6026) ?_
  exact p94_801_localIceT1V2_17750 hmint6026
def p94_801_quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_801_localIceT1V3_14300 (h : Good p94_801_quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14300 16625 168 187 26 26 15200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V3 checkTailIceT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_801_localIceT1V3_16650 (h : Good p94_801_quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16650 20675 168 187 26 26 15200 :=
  Gain.Rapid.FareGrid.After.cover checkPayIceT1V3 checkTailIceT1V3 h (by decide +kernel) (by decide +kernel)
theorem removeIceT1V3 (hmint6926 : Good p94_801_quotemint6926) : Block 0 21 168 187 26 26 := by
  refine use_block (J:=172) (M:=15200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16625 (by decide) (p94_801_localIceT1V3_14300 hmint6926) ?_
  exact p94_801_localIceT1V3_16650 hmint6926
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasAfterQ4226Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4226
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_807_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4226
end

/- V14NewAtlasAfterQ4226 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_808_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4226 : Quote := ⟨42,26,37,991512493961888384,264134881209659798,713,341,73,67523562036997439488⟩
theorem afterQ4226_ok : Good afterQ4226 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_808_use_entries (q:=afterQ4226) (h:=665) (by decide +kernel) Acc.AfterQ4226.trialOK_here Acc.AfterQ4226.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasAfterQ4326Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4326
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_814_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4326
end

/- V14NewAtlasAfterQ4326 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_815_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4326 : Quote := ⟨43,26,32,1222096794883257856,246575695794587414,702,345,71,74625077048150999040⟩
theorem afterQ4326_ok : Good afterQ4326 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_815_use_entries (q:=afterQ4326) (h:=655) (by decide +kernel) Acc.AfterQ4326.trialOK_here Acc.AfterQ4326.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasHitIceProved -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneIceT0V0 : Block 0 21 76 86 26 26 := removeIceT0V0 afterQ4226_ok
theorem doneIceT0V1 : Block 0 21 87 91 26 26 := removeIceT0V1 afterQ4226_ok
theorem doneIceT0V2 : Block 0 21 92 98 26 26 := removeIceT0V2 afterQ4326_ok
theorem doneIceT0V3 : Block 0 21 99 109 26 26 := removeIceT0V3 Gain.Second.Risk27.mint4626_ok
theorem doneIceT1V0 : Block 0 21 110 128 26 26 := removeIceT1V0 Gain.Second.Risk27.mint5126_ok
theorem doneIceT1V1 : Block 0 21 129 150 26 26 := removeIceT1V1 Gain.Second.Risk27.mint5626_ok
theorem doneIceT1V2 : Block 0 21 151 167 26 26 := removeIceT1V2 Gain.Second.Risk27.mint6026_ok
theorem doneIceT1V3 : Block 0 21 168 187 26 26 := removeIceT1V3 Gain.Second.Risk27.mint6926_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude26 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 26) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h1 : i-j ≤ 109
  · by_cases h2 : i-j ≤ 91
    · by_cases h3 : i-j ≤ 86
      · exact doneIceT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneIceT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 98
    · exact doneIceT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneIceT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 150
  · by_cases h2 : i-j ≤ 128
    · exact doneIceT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneIceT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 167
  · exact doneIceT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneIceT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce26 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 26 := by
  have hu := below hg
  exact lt_of_not_ge fun h => exclude26 hp he hg hn (by omega)

def Left26 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 4),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left26 (hp : p.σ=5) : Remaining p true ↔ Left26 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce26 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
end

/- V14NewAtlasAfterQ4425Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4425
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_822_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4425
end

/- V14NewAtlasAfterQ4425 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_823_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4425 : Quote := ⟨44,25,31,1222096794883257856,229325610748785171,691,347,69,78451186565583519744⟩
theorem afterQ4425_ok : Good afterQ4425 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_823_use_entries (q:=afterQ4425) (h:=645) (by decide +kernel) Acc.AfterQ4425.trialOK_here Acc.AfterQ4425.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

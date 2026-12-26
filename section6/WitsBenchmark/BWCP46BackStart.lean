/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.BWNewAtlasQuickIIP1_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackStart0_0_101 : Window 0 0 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_0_101
private theorem winBackStart0_0_106 : Window 0 0 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_0_106
private theorem winBackStart0_1_101 : Window 1 1 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_1_101
private theorem winBackStart0_1_106 : Window 1 1 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_1_106
private theorem winBackStart0_2_101 : Window 2 2 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_2_101
private theorem winBackStart0_2_106 : Window 2 2 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_2_106
private theorem winBackStart0_3_101 : Window 3 3 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_3_101
private theorem winBackStart0_3_106 : Window 3 3 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_3_106
private theorem winBackStart0_4_101 : Window 4 4 5 101 105 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_4_101
private theorem winBackStart0_4_106 : Window 4 4 5 106 110 4496 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackStart0_4_106
private theorem wBackStart0 : Window 0 4 5 101 110 4496 :=
  (windowS (windowS (windowJ winBackStart0_0_101 winBackStart0_0_106) (windowJ winBackStart0_1_101 winBackStart0_1_106)) (windowS (windowJ winBackStart0_2_101 winBackStart0_2_106) (windowS (windowJ winBackStart0_3_101 winBackStart0_3_106) (windowJ winBackStart0_4_101 winBackStart0_4_106))))
private theorem leafBackStart0_101 : Branch 0 101 5 4496 110 101 101 :=
  leaf (z:=7593) (d:=80) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_102 : Branch 0 101 5 4496 110 102 103 :=
  leaf (z:=7593) (d:=70) (g:=4092) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_104 : Branch 0 101 5 4496 110 104 106 :=
  leaf (z:=7593) (d:=50) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackStart0_107 : Branch 0 101 5 4496 110 107 110 :=
  leaf (z:=7593) (d:=20) (g:=4342) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackStart0 : Cover 0 4 5 101 110 0 := cover wBackStart0 (join (join leafBackStart0_101 leafBackStart0_102) (join leafBackStart0_104 leafBackStart0_107))
theorem certifiedBackStart : Cover 0 4 5 101 110 0 := cBackStart0
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

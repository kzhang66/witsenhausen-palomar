/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.BWNewAtlasQuickBaseP0_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackBase0_0_111 : Window 0 0 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_0_111
private theorem winBackBase0_0_116 : Window 0 0 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_0_116
private theorem winBackBase0_1_111 : Window 1 1 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_1_111
private theorem winBackBase0_1_116 : Window 1 1 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_1_116
private theorem winBackBase0_2_111 : Window 2 2 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_2_111
private theorem winBackBase0_2_116 : Window 2 2 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_2_116
private theorem winBackBase0_3_111 : Window 3 3 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_3_111
private theorem winBackBase0_3_116 : Window 3 3 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_3_116
private theorem winBackBase0_4_111 : Window 4 4 5 111 115 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_4_111
private theorem winBackBase0_4_116 : Window 4 4 5 116 120 4431 :=
  stripe (fun s j => 68+(15*s+7*j)/10) (fun s j => 258+(15*s+7*j)/10) Calc.Quick.checkBackBase0_4_116
private theorem wBackBase0 : Window 0 4 5 111 120 4431 :=
  (windowS (windowS (windowJ winBackBase0_0_111 winBackBase0_0_116) (windowJ winBackBase0_1_111 winBackBase0_1_116)) (windowS (windowJ winBackBase0_2_111 winBackBase0_2_116) (windowS (windowJ winBackBase0_3_111 winBackBase0_3_116) (windowJ winBackBase0_4_111 winBackBase0_4_116))))
private theorem leafBackBase0_101 : Branch 0 111 5 4431 120 101 101 :=
  leaf (z:=8910) (d:=180) (g:=3840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_102 : Branch 0 111 5 4431 120 102 103 :=
  leaf (z:=8910) (d:=170) (g:=3890) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_104 : Branch 0 111 5 4431 120 104 106 :=
  leaf (z:=8910) (d:=150) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_107 : Branch 0 111 5 4431 120 107 111 :=
  leaf (z:=8910) (d:=120) (g:=4140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_112 : Branch 0 111 5 4431 120 112 118 :=
  leaf (z:=8910) (d:=70) (g:=4390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase0_119 : Branch 0 111 5 4431 120 119 120 :=
  leaf (z:=8910) (d:=0) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase0 : Cover 0 4 5 111 120 0 := cover wBackBase0 (join (join leafBackBase0_101 (join leafBackBase0_102 leafBackBase0_104)) (join leafBackBase0_107 (join leafBackBase0_112 leafBackBase0_119)))
private theorem winBackBase1_0_121 : Window 0 0 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_121
private theorem winBackBase1_0_126 : Window 0 0 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_126
private theorem winBackBase1_0_131 : Window 0 0 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_131
private theorem winBackBase1_0_136 : Window 0 0 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_0_136
private theorem winBackBase1_1_121 : Window 1 1 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_121
private theorem winBackBase1_1_126 : Window 1 1 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_126
private theorem winBackBase1_1_131 : Window 1 1 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_131
private theorem winBackBase1_1_136 : Window 1 1 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_1_136
private theorem winBackBase1_2_121 : Window 2 2 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_121
private theorem winBackBase1_2_126 : Window 2 2 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_126
private theorem winBackBase1_2_131 : Window 2 2 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_131
private theorem winBackBase1_2_136 : Window 2 2 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_2_136
private theorem winBackBase1_3_121 : Window 3 3 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_121
private theorem winBackBase1_3_126 : Window 3 3 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_126
private theorem winBackBase1_3_131 : Window 3 3 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_131
private theorem winBackBase1_3_136 : Window 3 3 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_3_136
private theorem winBackBase1_4_121 : Window 4 4 5 121 125 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_121
private theorem winBackBase1_4_126 : Window 4 4 5 126 130 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_126
private theorem winBackBase1_4_131 : Window 4 4 5 131 135 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_131
private theorem winBackBase1_4_136 : Window 4 4 5 136 140 4396 :=
  stripe (fun s j => 98+(15*s+7*j)/10) (fun s j => 228+(15*s+7*j)/10) Calc.Quick.checkBackBase1_4_136
private theorem wBackBase1 : Window 0 4 5 121 140 4396 :=
  (windowS (windowS (windowJ (windowJ winBackBase1_0_121 winBackBase1_0_126) (windowJ winBackBase1_0_131 winBackBase1_0_136)) (windowJ (windowJ winBackBase1_1_121 winBackBase1_1_126) (windowJ winBackBase1_1_131 winBackBase1_1_136))) (windowS (windowJ (windowJ winBackBase1_2_121 winBackBase1_2_126) (windowJ winBackBase1_2_131 winBackBase1_2_136)) (windowS (windowJ (windowJ winBackBase1_3_121 winBackBase1_3_126) (windowJ winBackBase1_3_131 winBackBase1_3_136)) (windowJ (windowJ winBackBase1_4_121 winBackBase1_4_126) (windowJ winBackBase1_4_131 winBackBase1_4_136)))))
private theorem leafBackBase1_101 : Branch 0 121 5 4396 140 101 101 :=
  leaf (z:=10453) (d:=380) (g:=3640) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_102 : Branch 0 121 5 4396 140 102 103 :=
  leaf (z:=10453) (d:=370) (g:=3690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_104 : Branch 0 121 5 4396 140 104 107 :=
  leaf (z:=10453) (d:=350) (g:=3790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_108 : Branch 0 121 5 4396 140 108 113 :=
  leaf (z:=10453) (d:=310) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_114 : Branch 0 121 5 4396 140 114 122 :=
  leaf (z:=10453) (d:=250) (g:=4290) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_123 : Branch 0 121 5 4396 140 123 132 :=
  leaf (z:=10453) (d:=160) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase1_133 : Branch 0 121 5 4396 140 133 140 :=
  leaf (z:=10453) (d:=60) (g:=5240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase1 : Cover 0 4 5 121 140 0 := cover wBackBase1 (join (join leafBackBase1_101 (join leafBackBase1_102 leafBackBase1_104)) (join (join leafBackBase1_108 leafBackBase1_114) (join leafBackBase1_123 leafBackBase1_133)))
private theorem winBackBase2_0_141 : Window 0 0 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_141
private theorem winBackBase2_0_146 : Window 0 0 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_146
private theorem winBackBase2_0_151 : Window 0 0 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_151
private theorem winBackBase2_0_156 : Window 0 0 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_156
private theorem winBackBase2_0_161 : Window 0 0 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_0_161
private theorem winBackBase2_1_141 : Window 1 1 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_141
private theorem winBackBase2_1_146 : Window 1 1 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_146
private theorem winBackBase2_1_151 : Window 1 1 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_151
private theorem winBackBase2_1_156 : Window 1 1 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_156
private theorem winBackBase2_1_161 : Window 1 1 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_1_161
private theorem winBackBase2_2_141 : Window 2 2 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_141
private theorem winBackBase2_2_146 : Window 2 2 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_146
private theorem winBackBase2_2_151 : Window 2 2 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_151
private theorem winBackBase2_2_156 : Window 2 2 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_156
private theorem winBackBase2_2_161 : Window 2 2 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_2_161
private theorem winBackBase2_3_141 : Window 3 3 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_141
private theorem winBackBase2_3_146 : Window 3 3 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_146
private theorem winBackBase2_3_151 : Window 3 3 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_151
private theorem winBackBase2_3_156 : Window 3 3 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_156
private theorem winBackBase2_3_161 : Window 3 3 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_3_161
private theorem winBackBase2_4_141 : Window 4 4 5 141 145 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_141
private theorem winBackBase2_4_146 : Window 4 4 5 146 150 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_146
private theorem winBackBase2_4_151 : Window 4 4 5 151 155 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_151
private theorem winBackBase2_4_156 : Window 4 4 5 156 160 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_156
private theorem winBackBase2_4_161 : Window 4 4 5 161 165 4462 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase2_4_161
private theorem wBackBase2 : Window 0 4 5 141 165 4462 :=
  (windowS (windowS (windowJ (windowJ winBackBase2_0_141 winBackBase2_0_146) (windowJ winBackBase2_0_151 (windowJ winBackBase2_0_156 winBackBase2_0_161))) (windowJ (windowJ winBackBase2_1_141 winBackBase2_1_146) (windowJ winBackBase2_1_151 (windowJ winBackBase2_1_156 winBackBase2_1_161)))) (windowS (windowJ (windowJ winBackBase2_2_141 winBackBase2_2_146) (windowJ winBackBase2_2_151 (windowJ winBackBase2_2_156 winBackBase2_2_161))) (windowS (windowJ (windowJ winBackBase2_3_141 winBackBase2_3_146) (windowJ winBackBase2_3_151 (windowJ winBackBase2_3_156 winBackBase2_3_161))) (windowJ (windowJ winBackBase2_4_141 winBackBase2_4_146) (windowJ winBackBase2_4_151 (windowJ winBackBase2_4_156 winBackBase2_4_161))))))
private theorem leafBackBase2_101 : Branch 0 141 5 4462 165 101 102 :=
  leaf (z:=14406) (d:=630) (g:=3390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_103 : Branch 0 141 5 4462 165 103 106 :=
  leaf (z:=14406) (d:=610) (g:=3490) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_107 : Branch 0 141 5 4462 165 107 113 :=
  leaf (z:=14406) (d:=570) (g:=3690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_114 : Branch 0 141 5 4462 165 114 123 :=
  leaf (z:=14406) (d:=500) (g:=4040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_124 : Branch 0 141 5 4462 165 124 135 :=
  leaf (z:=14406) (d:=400) (g:=4540) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_136 : Branch 0 141 5 4462 165 136 146 :=
  leaf (z:=14406) (d:=280) (g:=5140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_147 : Branch 0 141 5 4462 165 147 154 :=
  leaf (z:=14406) (d:=170) (g:=5690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_155 : Branch 0 141 5 4462 165 155 159 :=
  leaf (z:=14406) (d:=90) (g:=6090) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_160 : Branch 0 141 5 4462 165 160 162 :=
  leaf (z:=14406) (d:=40) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_163 : Branch 0 141 5 4462 165 163 164 :=
  leaf (z:=14406) (d:=10) (g:=6490) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase2_165 : Branch 0 141 5 4462 165 165 165 :=
  leaf (z:=14406) (d:=0) (g:=6580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase2 : Cover 0 4 5 141 165 0 := cover wBackBase2 (join (join (join leafBackBase2_101 leafBackBase2_103) (join leafBackBase2_107 (join leafBackBase2_114 leafBackBase2_124))) (join (join leafBackBase2_136 (join leafBackBase2_147 leafBackBase2_155)) (join leafBackBase2_160 (join leafBackBase2_163 leafBackBase2_165))))
private theorem winBackBase3_0_166 : Window 0 0 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_166
private theorem winBackBase3_0_171 : Window 0 0 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_171
private theorem winBackBase3_0_176 : Window 0 0 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_0_176
private theorem winBackBase3_1_166 : Window 1 1 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_166
private theorem winBackBase3_1_171 : Window 1 1 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_171
private theorem winBackBase3_1_176 : Window 1 1 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_1_176
private theorem winBackBase3_2_166 : Window 2 2 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_166
private theorem winBackBase3_2_171 : Window 2 2 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_171
private theorem winBackBase3_2_176 : Window 2 2 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_2_176
private theorem winBackBase3_3_166 : Window 3 3 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_166
private theorem winBackBase3_3_171 : Window 3 3 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_171
private theorem winBackBase3_3_176 : Window 3 3 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_3_176
private theorem winBackBase3_4_166 : Window 4 4 5 166 170 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_166
private theorem winBackBase3_4_171 : Window 4 4 5 171 175 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_171
private theorem winBackBase3_4_176 : Window 4 4 5 176 180 4197 :=
  stripe (fun s j => 123+(15*s+7*j)/10) (fun s j => 203+(15*s+7*j)/10) Calc.Quick.checkBackBase3_4_176
private theorem wBackBase3 : Window 0 4 5 166 180 4197 :=
  (windowS (windowS (windowJ winBackBase3_0_166 (windowJ winBackBase3_0_171 winBackBase3_0_176)) (windowJ winBackBase3_1_166 (windowJ winBackBase3_1_171 winBackBase3_1_176))) (windowS (windowJ winBackBase3_2_166 (windowJ winBackBase3_2_171 winBackBase3_2_176)) (windowS (windowJ winBackBase3_3_166 (windowJ winBackBase3_3_171 winBackBase3_3_176)) (windowJ winBackBase3_4_166 (windowJ winBackBase3_4_171 winBackBase3_4_176)))))
private theorem leafBackBase3_101 : Branch 0 166 5 4197 180 101 115 :=
  leaf (z:=21607) (d:=780) (g:=3240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_116 : Branch 0 166 5 4197 180 116 136 :=
  leaf (z:=21607) (d:=630) (g:=3990) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_137 : Branch 0 166 5 4197 180 137 156 :=
  leaf (z:=21607) (d:=420) (g:=5040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_157 : Branch 0 166 5 4197 180 157 169 :=
  leaf (z:=21607) (d:=220) (g:=6040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_170 : Branch 0 166 5 4197 180 170 176 :=
  leaf (z:=21607) (d:=90) (g:=6690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_177 : Branch 0 166 5 4197 180 177 179 :=
  leaf (z:=21607) (d:=20) (g:=7040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase3_180 : Branch 0 166 5 4197 180 180 180 :=
  leaf (z:=21607) (d:=0) (g:=7180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase3 : Cover 0 4 5 166 180 0 := cover wBackBase3 (join (join leafBackBase3_101 (join leafBackBase3_116 leafBackBase3_137)) (join (join leafBackBase3_157 leafBackBase3_170) (join leafBackBase3_177 leafBackBase3_180)))
private theorem winBackBase4_0_181 : Window 0 0 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_0_181
private theorem winBackBase4_1_181 : Window 1 1 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_1_181
private theorem winBackBase4_2_181 : Window 2 2 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_2_181
private theorem winBackBase4_3_181 : Window 3 3 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_3_181
private theorem winBackBase4_4_181 : Window 4 4 5 181 181 4183 :=
  stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 178+(15*s+7*j)/10) Calc.Quick.checkBackBase4_4_181
private theorem wBackBase4 : Window 0 4 5 181 181 4183 :=
  (windowS (windowS winBackBase4_0_181 winBackBase4_1_181) (windowS winBackBase4_2_181 (windowS winBackBase4_3_181 winBackBase4_4_181)))
private theorem leafBackBase4_101 : Branch 0 181 5 4183 181 101 120 :=
  leaf (z:=27653) (d:=790) (g:=3230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_121 : Branch 0 181 5 4183 181 121 145 :=
  leaf (z:=27653) (d:=590) (g:=4230) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_146 : Branch 0 181 5 4183 181 146 166 :=
  leaf (z:=27653) (d:=340) (g:=5480) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_167 : Branch 0 181 5 4183 181 167 177 :=
  leaf (z:=27653) (d:=130) (g:=6530) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackBase4_178 : Branch 0 181 5 4183 181 178 181 :=
  leaf (z:=27653) (d:=20) (g:=7080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackBase4 : Cover 0 4 5 181 181 0 := cover wBackBase4 (join (join leafBackBase4_101 leafBackBase4_121) (join leafBackBase4_146 (join leafBackBase4_167 leafBackBase4_178)))
theorem certifiedBackBase : Cover 0 4 5 111 181 0 := (merge (merge cBackBase0 cBackBase1) (merge cBackBase2 (merge cBackBase3 cBackBase4)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
private theorem spanIII0_101_102 : Branch 0 101 10 4874 115 102 105 :=
  leaf (z:=15665) (d:=120) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_106 : Branch 0 101 10 4874 115 106 112 :=
  leaf (z:=15665) (d:=80) (g:=4242) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_113 : Branch 0 101 10 4874 115 113 121 :=
  leaf (z:=15665) (d:=10) (g:=4592) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_122 : Branch 0 101 10 4874 115 122 130 :=
  leaf (z:=15665) (d:=0) (g:=4962) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_131 : Branch 0 101 10 4874 115 131 137 :=
  leaf (z:=15665) (d:=0) (g:=5322) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_138 : Branch 0 101 10 4874 115 138 142 :=
  leaf (z:=15665) (d:=0) (g:=5602) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_143 : Branch 0 101 10 4874 115 143 145 :=
  leaf (z:=15665) (d:=0) (g:=5802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_146 : Branch 0 101 10 4874 115 146 147 :=
  leaf (z:=15665) (d:=0) (g:=5922) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII0_101_148 : Branch 0 101 10 4874 115 148 148 :=
  leaf (z:=15665) (d:=0) (g:=6002) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII0_101 : Branch 0 101 10 4874 115 102 148 :=
  (join (join (join spanIII0_101_102 spanIII0_101_106) (join spanIII0_101_113 spanIII0_101_122)) (join (join spanIII0_101_131 spanIII0_101_138) (join spanIII0_101_143 (join spanIII0_101_146 spanIII0_101_148))))
private theorem spanIII1_116_117 : Branch 0 116 10 4750 138 117 126 :=
  leaf (z:=19655) (d:=200) (g:=4460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_127 : Branch 0 116 10 4750 138 127 137 :=
  leaf (z:=19655) (d:=100) (g:=4960) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_138 : Branch 0 116 10 4750 138 138 146 :=
  leaf (z:=19655) (d:=0) (g:=5500) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_147 : Branch 0 116 10 4750 138 147 151 :=
  leaf (z:=19655) (d:=0) (g:=5860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_152 : Branch 0 116 10 4750 138 152 154 :=
  leaf (z:=19655) (d:=0) (g:=6060) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_155 : Branch 0 116 10 4750 138 155 156 :=
  leaf (z:=19655) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_116_157 : Branch 0 116 10 4750 138 157 157 :=
  leaf (z:=19655) (d:=0) (g:=6260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII1_116 : Branch 0 116 10 4750 138 117 157 :=
  (join (join spanIII1_116_117 (join spanIII1_116_127 spanIII1_116_138)) (join (join spanIII1_116_147 spanIII1_116_152) (join spanIII1_116_155 spanIII1_116_157)))
private theorem spanIII1_139_140 : Branch 0 139 10 4750 140 140 152 :=
  leaf (z:=27992) (d:=0) (g:=5580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII1_139_153 : Branch 0 139 10 4750 140 153 158 :=
  leaf (z:=27992) (d:=0) (g:=6100) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII1_139 : Branch 0 139 10 4750 140 140 158 :=
  (join spanIII1_139_140 spanIII1_139_153)
private theorem spanIII2_141_142 : Branch 0 141 10 4588 165 142 154 :=
  leaf (z:=28877) (d:=220) (g:=5440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII2_141_155 : Branch 0 141 10 4588 165 155 162 :=
  leaf (z:=28877) (d:=90) (g:=6090) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII2_141_163 : Branch 0 141 10 4588 165 163 167 :=
  leaf (z:=28877) (d:=10) (g:=6490) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII2_141_168 : Branch 0 141 10 4588 165 168 168 :=
  leaf (z:=28877) (d:=0) (g:=6700) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII2_141 : Branch 0 141 10 4588 165 142 168 :=
  (join (join spanIII2_141_142 spanIII2_141_155) (join spanIII2_141_163 spanIII2_141_168))
private theorem spanIII3_166_167 : Branch 0 166 10 4394 179 167 175 :=
  leaf (z:=42842) (d:=110) (g:=6550) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII3_166_176 : Branch 0 166 10 4394 179 176 179 :=
  leaf (z:=42842) (d:=20) (g:=7000) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII3_166_180 : Branch 0 166 10 4394 179 180 181 :=
  leaf (z:=42842) (d:=0) (g:=7180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIII3_166_182 : Branch 0 166 10 4394 179 182 182 :=
  leaf (z:=42842) (d:=0) (g:=7260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII3_166 : Branch 0 166 10 4394 179 167 182 :=
  (join (join spanIII3_166_167 spanIII3_166_176) (join spanIII3_166_180 spanIII3_166_182))
private theorem spanIII3_180_181 : Branch 0 180 10 4394 180 181 183 :=
  leaf (z:=53689) (d:=0) (g:=7220) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII3_180 : Branch 0 180 10 4394 180 181 183 :=
  spanIII3_180_181
private theorem spanIII4_181_182 : Branch 0 181 10 4210 181 182 184 :=
  leaf (z:=54569) (d:=0) (g:=7260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIII4_181 : Branch 0 181 10 4210 181 182 184 :=
  spanIII4_181_182
private theorem spanIIIb0_101_102 : Branch 12 101 10 5180 130 102 104 :=
  leaf (z:=31311) (d:=270) (g:=3790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_105 : Branch 12 101 10 5180 130 105 110 :=
  leaf (z:=31311) (d:=240) (g:=3940) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_111 : Branch 12 101 10 5180 130 111 120 :=
  leaf (z:=31311) (d:=180) (g:=4240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_121 : Branch 12 101 10 5180 130 121 132 :=
  leaf (z:=31311) (d:=80) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_133 : Branch 12 101 10 5180 130 133 143 :=
  leaf (z:=31311) (d:=0) (g:=5300) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_144 : Branch 12 101 10 5180 130 144 150 :=
  leaf (z:=31311) (d:=0) (g:=5740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb0_101_151 : Branch 12 101 10 5180 130 151 154 :=
  leaf (z:=31311) (d:=0) (g:=6020) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIIb0_101 : Branch 12 101 10 5180 130 102 154 :=
  (join (join spanIIIb0_101_102 (join spanIIIb0_101_105 spanIIIb0_101_111)) (join (join spanIIIb0_101_121 spanIIIb0_101_133) (join spanIIIb0_101_144 spanIIIb0_101_151)))
private theorem spanIIIb1_131_132 : Branch 12 131 10 4880 170 132 149 :=
  leaf (z:=53221) (d:=370) (g:=4890) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb1_131_150 : Branch 12 131 10 4880 170 150 162 :=
  leaf (z:=53221) (d:=190) (g:=5790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb1_131_163 : Branch 12 131 10 4880 170 163 170 :=
  leaf (z:=53221) (d:=60) (g:=6440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIIb1_131_171 : Branch 12 131 10 4880 170 171 173 :=
  leaf (z:=53221) (d:=0) (g:=6820) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIIb1_131 : Branch 12 131 10 4880 170 132 173 :=
  (join (join spanIIIb1_131_132 spanIIIb1_131_150) (join spanIIIb1_131_163 spanIIIb1_131_171))
private theorem spanIIIb2_171_172 : Branch 12 171 10 4457 181 172 184 :=
  leaf (z:=110728) (d:=80) (g:=6780) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIIb2_171 : Branch 12 171 10 4457 181 172 184 :=
  spanIIIb2_171_172
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow

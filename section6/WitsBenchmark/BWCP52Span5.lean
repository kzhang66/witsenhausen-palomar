/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
private theorem spanBase0_111_112 : Branch 0 111 5 4431 120 112 118 :=
  leaf (z:=8909) (d:=70) (g:=4390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase0_111_119 : Branch 0 111 5 4431 120 119 127 :=
  leaf (z:=8909) (d:=0) (g:=4740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase0_111_128 : Branch 0 111 5 4431 120 128 136 :=
  leaf (z:=8909) (d:=0) (g:=5100) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase0_111_137 : Branch 0 111 5 4431 120 137 143 :=
  leaf (z:=8909) (d:=0) (g:=5460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase0_111_144 : Branch 0 111 5 4431 120 144 147 :=
  leaf (z:=8909) (d:=0) (g:=5740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase0_111_148 : Branch 0 111 5 4431 120 148 150 :=
  leaf (z:=8909) (d:=0) (g:=5900) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase0_111 : Branch 0 111 5 4431 120 112 150 :=
  (join (join spanBase0_111_112 (join spanBase0_111_119 spanBase0_111_128)) (join spanBase0_111_137 (join spanBase0_111_144 spanBase0_111_148)))
private theorem spanBase1_121_122 : Branch 0 121 5 4396 140 122 131 :=
  leaf (z:=10452) (d:=170) (g:=4690) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase1_121_132 : Branch 0 121 5 4396 140 132 141 :=
  leaf (z:=10452) (d:=70) (g:=5190) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase1_121_142 : Branch 0 121 5 4396 140 142 149 :=
  leaf (z:=10452) (d:=0) (g:=5660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase1_121_150 : Branch 0 121 5 4396 140 150 154 :=
  leaf (z:=10452) (d:=0) (g:=5980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase1_121_155 : Branch 0 121 5 4396 140 155 157 :=
  leaf (z:=10452) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase1_121_158 : Branch 0 121 5 4396 140 158 158 :=
  leaf (z:=10452) (d:=0) (g:=6300) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase1_121 : Branch 0 121 5 4396 140 122 158 :=
  (join (join spanBase1_121_122 (join spanBase1_121_132 spanBase1_121_142)) (join spanBase1_121_150 (join spanBase1_121_155 spanBase1_121_158)))
private theorem spanBase2_141_142 : Branch 0 141 5 4462 158 142 151 :=
  leaf (z:=14405) (d:=150) (g:=5510) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase2_141_152 : Branch 0 141 5 4462 158 152 158 :=
  leaf (z:=14405) (d:=50) (g:=6010) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase2_141_159 : Branch 0 141 5 4462 158 159 162 :=
  leaf (z:=14405) (d:=0) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase2_141_163 : Branch 0 141 5 4462 158 163 164 :=
  leaf (z:=14405) (d:=0) (g:=6500) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase2_141_165 : Branch 0 141 5 4462 158 165 165 :=
  leaf (z:=14405) (d:=0) (g:=6580) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase2_141 : Branch 0 141 5 4462 158 142 165 :=
  (join (join spanBase2_141_142 spanBase2_141_152) (join spanBase2_141_159 (join spanBase2_141_163 spanBase2_141_165)))
private theorem spanBase2_159_160 : Branch 0 159 5 4462 165 160 166 :=
  leaf (z:=19275) (d:=40) (g:=6340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase2_159_167 : Branch 0 159 5 4462 165 167 168 :=
  leaf (z:=19275) (d:=0) (g:=6660) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase2_159 : Branch 0 159 5 4462 165 160 168 :=
  (join spanBase2_159_160 spanBase2_159_167)
private theorem spanBase3_166_167 : Branch 0 166 5 4197 178 167 174 :=
  leaf (z:=21606) (d:=100) (g:=6560) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase3_166_175 : Branch 0 166 5 4197 178 175 178 :=
  leaf (z:=21606) (d:=20) (g:=6960) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase3_166_179 : Branch 0 166 5 4197 178 179 180 :=
  leaf (z:=21606) (d:=0) (g:=7140) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBase3_166_181 : Branch 0 166 5 4197 178 181 181 :=
  leaf (z:=21606) (d:=0) (g:=7220) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase3_166 : Branch 0 166 5 4197 178 167 181 :=
  (join (join spanBase3_166_167 spanBase3_166_175) (join spanBase3_166_179 spanBase3_166_181))
private theorem spanBase3_179_180 : Branch 0 179 5 4197 180 180 183 :=
  leaf (z:=26753) (d:=0) (g:=7180) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase3_179 : Branch 0 179 5 4197 180 180 183 :=
  spanBase3_179_180
private theorem spanBase4_181_182 : Branch 0 181 5 4183 181 182 184 :=
  leaf (z:=27652) (d:=0) (g:=7260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBase4_181 : Branch 0 181 5 4183 181 182 184 :=
  spanBase4_181_182
private theorem spanStart0_101_102 : Branch 0 101 5 4496 110 102 103 :=
  leaf (z:=7592) (d:=70) (g:=4092) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_104 : Branch 0 101 5 4496 110 104 106 :=
  leaf (z:=7592) (d:=50) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_107 : Branch 0 101 5 4496 110 107 111 :=
  leaf (z:=7592) (d:=20) (g:=4342) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_112 : Branch 0 101 5 4496 110 112 117 :=
  leaf (z:=7592) (d:=0) (g:=4562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_118 : Branch 0 101 5 4496 110 118 124 :=
  leaf (z:=7592) (d:=0) (g:=4802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_125 : Branch 0 101 5 4496 110 125 131 :=
  leaf (z:=7592) (d:=0) (g:=5082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_132 : Branch 0 101 5 4496 110 132 137 :=
  leaf (z:=7592) (d:=0) (g:=5362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_138 : Branch 0 101 5 4496 110 138 141 :=
  leaf (z:=7592) (d:=0) (g:=5602) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_142 : Branch 0 101 5 4496 110 142 144 :=
  leaf (z:=7592) (d:=0) (g:=5762) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanStart0_101_145 : Branch 0 101 5 4496 110 145 146 :=
  leaf (z:=7592) (d:=0) (g:=5882) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanStart0_101 : Branch 0 101 5 4496 110 102 146 :=
  (join (join (join spanStart0_101_102 spanStart0_101_104) (join spanStart0_101_107 (join spanStart0_101_112 spanStart0_101_118))) (join (join spanStart0_101_125 spanStart0_101_132) (join spanStart0_101_138 (join spanStart0_101_142 spanStart0_101_145))))
private theorem spanNext0_101_102 : Branch 5 101 5 4768 104 102 103 :=
  leaf (z:=9474) (d:=10) (g:=4152) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_104 : Branch 5 101 5 4768 104 104 106 :=
  leaf (z:=9474) (d:=0) (g:=4242) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_107 : Branch 5 101 5 4768 104 107 110 :=
  leaf (z:=9474) (d:=0) (g:=4362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_111 : Branch 5 101 5 4768 104 111 115 :=
  leaf (z:=9474) (d:=0) (g:=4522) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_116 : Branch 5 101 5 4768 104 116 121 :=
  leaf (z:=9474) (d:=0) (g:=4722) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_122 : Branch 5 101 5 4768 104 122 127 :=
  leaf (z:=9474) (d:=0) (g:=4962) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_128 : Branch 5 101 5 4768 104 128 133 :=
  leaf (z:=9474) (d:=0) (g:=5202) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_134 : Branch 5 101 5 4768 104 134 138 :=
  leaf (z:=9474) (d:=0) (g:=5442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_139 : Branch 5 101 5 4768 104 139 141 :=
  leaf (z:=9474) (d:=0) (g:=5642) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_142 : Branch 5 101 5 4768 104 142 143 :=
  leaf (z:=9474) (d:=0) (g:=5762) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext0_101_144 : Branch 5 101 5 4768 104 144 144 :=
  leaf (z:=9474) (d:=0) (g:=5842) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext0_101 : Branch 5 101 5 4768 104 102 144 :=
  (join (join (join spanNext0_101_102 spanNext0_101_104) (join spanNext0_101_107 (join spanNext0_101_111 spanNext0_101_116))) (join (join spanNext0_101_122 (join spanNext0_101_128 spanNext0_101_134)) (join spanNext0_101_139 (join spanNext0_101_142 spanNext0_101_144))))
private theorem spanNext1_105_106 : Branch 5 105 5 4738 111 106 110 :=
  leaf (z:=10137) (d:=40) (g:=4282) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_111 : Branch 5 105 5 4738 111 111 117 :=
  leaf (z:=10137) (d:=0) (g:=4522) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_118 : Branch 5 105 5 4738 111 118 125 :=
  leaf (z:=10137) (d:=0) (g:=4802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_126 : Branch 5 105 5 4738 111 126 133 :=
  leaf (z:=10137) (d:=0) (g:=5122) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_134 : Branch 5 105 5 4738 111 134 139 :=
  leaf (z:=10137) (d:=0) (g:=5442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_140 : Branch 5 105 5 4738 111 140 143 :=
  leaf (z:=10137) (d:=0) (g:=5682) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_144 : Branch 5 105 5 4738 111 144 146 :=
  leaf (z:=10137) (d:=0) (g:=5842) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext1_105_147 : Branch 5 105 5 4738 111 147 147 :=
  leaf (z:=10137) (d:=0) (g:=5962) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext1_105 : Branch 5 105 5 4738 111 106 147 :=
  (join (join (join spanNext1_105_106 spanNext1_105_111) (join spanNext1_105_118 spanNext1_105_126)) (join (join spanNext1_105_134 spanNext1_105_140) (join spanNext1_105_144 spanNext1_105_147)))
private theorem spanNext2_112_113 : Branch 5 112 5 4757 118 113 120 :=
  leaf (z:=11409) (d:=40) (g:=4562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext2_112_121 : Branch 5 112 5 4757 118 121 130 :=
  leaf (z:=11409) (d:=0) (g:=4922) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext2_112_131 : Branch 5 112 5 4757 118 131 138 :=
  leaf (z:=11409) (d:=0) (g:=5322) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext2_112_139 : Branch 5 112 5 4757 118 139 144 :=
  leaf (z:=11409) (d:=0) (g:=5642) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext2_112_145 : Branch 5 112 5 4757 118 145 148 :=
  leaf (z:=11409) (d:=0) (g:=5882) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext2_112_149 : Branch 5 112 5 4757 118 149 149 :=
  leaf (z:=11409) (d:=0) (g:=6042) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext2_112 : Branch 5 112 5 4757 118 113 149 :=
  (join (join spanNext2_112_113 (join spanNext2_112_121 spanNext2_112_131)) (join spanNext2_112_139 (join spanNext2_112_145 spanNext2_112_149)))
private theorem spanNext3_119_120 : Branch 5 119 5 4710 123 120 129 :=
  leaf (z:=12843) (d:=20) (g:=4760) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext3_119_130 : Branch 5 119 5 4710 123 130 139 :=
  leaf (z:=12843) (d:=0) (g:=5180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext3_119_140 : Branch 5 119 5 4710 123 140 146 :=
  leaf (z:=12843) (d:=0) (g:=5580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext3_119_147 : Branch 5 119 5 4710 123 147 150 :=
  leaf (z:=12843) (d:=0) (g:=5860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext3_119_151 : Branch 5 119 5 4710 123 151 151 :=
  leaf (z:=12843) (d:=0) (g:=6020) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext3_119 : Branch 5 119 5 4710 123 120 151 :=
  (join (join spanNext3_119_120 spanNext3_119_130) (join spanNext3_119_140 (join spanNext3_119_147 spanNext3_119_151)))
private theorem spanNext4_124_125 : Branch 5 124 5 4682 133 125 135 :=
  leaf (z:=13977) (d:=70) (g:=4910) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext4_124_136 : Branch 5 124 5 4682 133 136 145 :=
  leaf (z:=13977) (d:=0) (g:=5420) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext4_124_146 : Branch 5 124 5 4682 133 146 152 :=
  leaf (z:=13977) (d:=0) (g:=5820) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext4_124_153 : Branch 5 124 5 4682 133 153 155 :=
  leaf (z:=13977) (d:=0) (g:=6100) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext4_124 : Branch 5 124 5 4682 133 125 155 :=
  (join (join spanNext4_124_125 spanNext4_124_136) (join spanNext4_124_146 spanNext4_124_153))
private theorem spanNext5_134_135 : Branch 5 134 5 4636 155 135 145 :=
  leaf (z:=16564) (d:=190) (g:=5190) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext5_134_146 : Branch 5 134 5 4636 155 146 154 :=
  leaf (z:=16564) (d:=80) (g:=5740) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext5_134_155 : Branch 5 134 5 4636 155 155 160 :=
  leaf (z:=16564) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext5_134_161 : Branch 5 134 5 4636 155 161 163 :=
  leaf (z:=16564) (d:=0) (g:=6420) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext5_134_164 : Branch 5 134 5 4636 155 164 164 :=
  leaf (z:=16564) (d:=0) (g:=6540) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext5_134 : Branch 5 134 5 4636 155 135 164 :=
  (join (join spanNext5_134_135 spanNext5_134_146) (join spanNext5_134_155 (join spanNext5_134_161 spanNext5_134_164)))
private theorem spanNext5_156_157 : Branch 5 156 5 4636 158 157 165 :=
  leaf (z:=24140) (d:=0) (g:=6260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext5_156 : Branch 5 156 5 4636 158 157 165 :=
  spanNext5_156_157
private theorem spanNext6_159_160 : Branch 5 159 5 4558 173 160 168 :=
  leaf (z:=25423) (d:=120) (g:=6260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext6_159_169 : Branch 5 159 5 4558 173 169 173 :=
  leaf (z:=25423) (d:=30) (g:=6710) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext6_159_174 : Branch 5 159 5 4558 173 174 175 :=
  leaf (z:=25423) (d:=0) (g:=6940) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext6_159_176 : Branch 5 159 5 4558 173 176 176 :=
  leaf (z:=25423) (d:=0) (g:=7020) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext6_159 : Branch 5 159 5 4558 173 160 176 :=
  (join (join spanNext6_159_160 spanNext6_159_169) (join spanNext6_159_174 spanNext6_159_176))
private theorem spanNext7_174_175 : Branch 5 174 5 4409 179 175 180 :=
  leaf (z:=32995) (d:=30) (g:=6950) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanNext7_174_181 : Branch 5 174 5 4409 179 181 182 :=
  leaf (z:=32995) (d:=0) (g:=7220) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanNext7_174 : Branch 5 174 5 4409 179 175 182 :=
  (join spanNext7_174_175 spanNext7_174_181)
private theorem spanBandA0_101_102 : Branch 7 101 5 4817 107 102 103 :=
  leaf (z:=10347) (d:=40) (g:=4122) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_104 : Branch 7 101 5 4817 107 104 106 :=
  leaf (z:=10347) (d:=20) (g:=4222) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_107 : Branch 7 101 5 4817 107 107 111 :=
  leaf (z:=10347) (d:=0) (g:=4362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_112 : Branch 7 101 5 4817 107 112 117 :=
  leaf (z:=10347) (d:=0) (g:=4562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_118 : Branch 7 101 5 4817 107 118 124 :=
  leaf (z:=10347) (d:=0) (g:=4802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_125 : Branch 7 101 5 4817 107 125 131 :=
  leaf (z:=10347) (d:=0) (g:=5082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_132 : Branch 7 101 5 4817 107 132 137 :=
  leaf (z:=10347) (d:=0) (g:=5362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_138 : Branch 7 101 5 4817 107 138 141 :=
  leaf (z:=10347) (d:=0) (g:=5602) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_142 : Branch 7 101 5 4817 107 142 144 :=
  leaf (z:=10347) (d:=0) (g:=5762) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA0_101_145 : Branch 7 101 5 4817 107 145 145 :=
  leaf (z:=10347) (d:=0) (g:=5882) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA0_101 : Branch 7 101 5 4817 107 102 145 :=
  (join (join (join spanBandA0_101_102 spanBandA0_101_104) (join spanBandA0_101_107 (join spanBandA0_101_112 spanBandA0_101_118))) (join (join spanBandA0_101_125 spanBandA0_101_132) (join spanBandA0_101_138 (join spanBandA0_101_142 spanBandA0_101_145))))
private theorem spanBandA1_108_109 : Branch 7 108 5 4826 114 109 115 :=
  leaf (z:=11676) (d:=40) (g:=4402) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA1_108_116 : Branch 7 108 5 4826 114 116 124 :=
  leaf (z:=11676) (d:=0) (g:=4722) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA1_108_125 : Branch 7 108 5 4826 114 125 133 :=
  leaf (z:=11676) (d:=0) (g:=5082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA1_108_134 : Branch 7 108 5 4826 114 134 140 :=
  leaf (z:=11676) (d:=0) (g:=5442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA1_108_141 : Branch 7 108 5 4826 114 141 145 :=
  leaf (z:=11676) (d:=0) (g:=5722) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA1_108_146 : Branch 7 108 5 4826 114 146 148 :=
  leaf (z:=11676) (d:=0) (g:=5922) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA1_108 : Branch 7 108 5 4826 114 109 148 :=
  (join (join spanBandA1_108_109 (join spanBandA1_108_116 spanBandA1_108_125)) (join spanBandA1_108_134 (join spanBandA1_108_141 spanBandA1_108_146)))
private theorem spanBandA2_115_116 : Branch 7 115 5 4775 119 116 126 :=
  leaf (z:=13177) (d:=20) (g:=4702) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA2_115_127 : Branch 7 115 5 4775 119 127 137 :=
  leaf (z:=13177) (d:=0) (g:=5162) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA2_115_138 : Branch 7 115 5 4775 119 138 145 :=
  leaf (z:=13177) (d:=0) (g:=5602) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA2_115_146 : Branch 7 115 5 4775 119 146 150 :=
  leaf (z:=13177) (d:=0) (g:=5922) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA2_115 : Branch 7 115 5 4775 119 116 150 :=
  (join (join spanBandA2_115_116 spanBandA2_115_127) (join spanBandA2_115_138 spanBandA2_115_146))
private theorem spanBandA3_120_121 : Branch 7 120 5 4743 126 121 131 :=
  leaf (z:=14367) (d:=40) (g:=4780) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA3_120_132 : Branch 7 120 5 4743 126 132 141 :=
  leaf (z:=14367) (d:=0) (g:=5260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA3_120_142 : Branch 7 120 5 4743 126 142 149 :=
  leaf (z:=14367) (d:=0) (g:=5660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA3_120_150 : Branch 7 120 5 4743 126 150 153 :=
  leaf (z:=14367) (d:=0) (g:=5980) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA3_120 : Branch 7 120 5 4743 126 121 153 :=
  (join (join spanBandA3_120_121 spanBandA3_120_132) (join spanBandA3_120_142 spanBandA3_120_150))
private theorem spanBandA4_127_128 : Branch 7 127 5 4704 141 128 139 :=
  leaf (z:=16221) (d:=120) (g:=4980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA4_127_140 : Branch 7 127 5 4704 141 140 150 :=
  leaf (z:=16221) (d:=0) (g:=5580) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA4_127_151 : Branch 7 127 5 4704 141 151 156 :=
  leaf (z:=16221) (d:=0) (g:=6020) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA4_127_157 : Branch 7 127 5 4704 141 157 159 :=
  leaf (z:=16221) (d:=0) (g:=6260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA4_127 : Branch 7 127 5 4704 141 128 159 :=
  (join (join spanBandA4_127_128 spanBandA4_127_140) (join spanBandA4_127_151 spanBandA4_127_157))
private theorem spanBandA5_142_143 : Branch 7 142 5 4636 166 143 154 :=
  leaf (z:=21064) (d:=220) (g:=5480) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA5_142_155 : Branch 7 142 5 4636 166 155 162 :=
  leaf (z:=21064) (d:=100) (g:=6080) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA5_142_163 : Branch 7 142 5 4636 166 163 167 :=
  leaf (z:=21064) (d:=20) (g:=6480) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA5_142_168 : Branch 7 142 5 4636 166 168 169 :=
  leaf (z:=21064) (d:=0) (g:=6700) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA5_142 : Branch 7 142 5 4636 166 143 169 :=
  (join (join spanBandA5_142_143 spanBandA5_142_155) (join spanBandA5_142_163 spanBandA5_142_168))
private theorem spanBandA6_167_168 : Branch 7 167 5 4460 178 168 176 :=
  leaf (z:=32737) (d:=90) (g:=6610) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandA6_167_177 : Branch 7 167 5 4460 178 177 181 :=
  leaf (z:=32737) (d:=0) (g:=7060) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandA6_167 : Branch 7 167 5 4460 178 168 181 :=
  (join spanBandA6_167_168 spanBandA6_167_177)
private theorem spanBandB0_101_102 : Branch 16 101 5 5025 115 102 104 :=
  leaf (z:=15340) (d:=120) (g:=4042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_105 : Branch 16 101 5 5025 115 105 109 :=
  leaf (z:=15340) (d:=90) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_110 : Branch 16 101 5 5025 115 110 117 :=
  leaf (z:=15340) (d:=40) (g:=4442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_118 : Branch 16 101 5 5025 115 118 127 :=
  leaf (z:=15340) (d:=0) (g:=4802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_128 : Branch 16 101 5 5025 115 128 136 :=
  leaf (z:=15340) (d:=0) (g:=5202) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_137 : Branch 16 101 5 5025 115 137 143 :=
  leaf (z:=15340) (d:=0) (g:=5562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB0_101_144 : Branch 16 101 5 5025 115 144 148 :=
  leaf (z:=15340) (d:=0) (g:=5842) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandB0_101 : Branch 16 101 5 5025 115 102 148 :=
  (join (join spanBandB0_101_102 (join spanBandB0_101_105 spanBandB0_101_110)) (join (join spanBandB0_101_118 spanBandB0_101_128) (join spanBandB0_101_137 spanBandB0_101_144)))
private theorem spanBandB1_116_117 : Branch 16 116 5 4883 140 117 128 :=
  leaf (z:=20410) (d:=220) (g:=4440) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB1_116_129 : Branch 16 116 5 4883 140 129 141 :=
  leaf (z:=20410) (d:=100) (g:=5040) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB1_116_142 : Branch 16 116 5 4883 140 142 151 :=
  leaf (z:=20410) (d:=0) (g:=5660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB1_116_152 : Branch 16 116 5 4883 140 152 157 :=
  leaf (z:=20410) (d:=0) (g:=6060) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB1_116_158 : Branch 16 116 5 4883 140 158 158 :=
  leaf (z:=20410) (d:=0) (g:=6300) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandB1_116 : Branch 16 116 5 4883 140 117 158 :=
  (join (join spanBandB1_116_117 spanBandB1_116_129) (join spanBandB1_116_142 (join spanBandB1_116_152 spanBandB1_116_158)))
private theorem spanBandB2_141_142 : Branch 16 141 5 4683 170 142 158 :=
  leaf (z:=32989) (d:=270) (g:=5390) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB2_141_159 : Branch 16 141 5 4683 170 159 169 :=
  leaf (z:=32989) (d:=100) (g:=6240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanBandB2_141_170 : Branch 16 141 5 4683 170 170 173 :=
  leaf (z:=32989) (d:=0) (g:=6780) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandB2_141 : Branch 16 141 5 4683 170 142 173 :=
  (join spanBandB2_141_142 (join spanBandB2_141_159 spanBandB2_141_170))
private theorem spanBandB3_171_172 : Branch 16 171 5 4368 180 172 183 :=
  leaf (z:=59347) (d:=70) (g:=6790) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandB3_171 : Branch 16 171 5 4368 180 172 183 :=
  spanBandB3_171_172
private theorem spanBandB4_181_182 : Branch 16 181 5 4233 181 182 184 :=
  leaf (z:=72419) (d:=0) (g:=7260) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanBandB4_181 : Branch 16 181 5 4233 181 182 184 :=
  spanBandB4_181_182
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow

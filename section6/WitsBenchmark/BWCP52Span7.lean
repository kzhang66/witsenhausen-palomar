/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
private theorem spanII0_101_102 : Branch 0 101 7 4814 107 102 103 :=
  leaf (z:=10782) (d:=40) (g:=4122) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_104 : Branch 0 101 7 4814 107 104 106 :=
  leaf (z:=10782) (d:=20) (g:=4222) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_107 : Branch 0 101 7 4814 107 107 111 :=
  leaf (z:=10782) (d:=0) (g:=4362) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_112 : Branch 0 101 7 4814 107 112 117 :=
  leaf (z:=10782) (d:=0) (g:=4562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_118 : Branch 0 101 7 4814 107 118 124 :=
  leaf (z:=10782) (d:=0) (g:=4802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_125 : Branch 0 101 7 4814 107 125 130 :=
  leaf (z:=10782) (d:=0) (g:=5082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_131 : Branch 0 101 7 4814 107 131 135 :=
  leaf (z:=10782) (d:=0) (g:=5322) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_136 : Branch 0 101 7 4814 107 136 139 :=
  leaf (z:=10782) (d:=0) (g:=5522) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_140 : Branch 0 101 7 4814 107 140 142 :=
  leaf (z:=10782) (d:=0) (g:=5682) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_143 : Branch 0 101 7 4814 107 143 143 :=
  leaf (z:=10782) (d:=0) (g:=5802) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_144 : Branch 0 101 7 4814 107 144 144 :=
  leaf (z:=10782) (d:=0) (g:=5842) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII0_101_145 : Branch 0 101 7 4814 107 145 145 :=
  leaf (z:=10782) (d:=0) (g:=5882) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII0_101 : Branch 0 101 7 4814 107 102 145 :=
  (join (join (join spanII0_101_102 (join spanII0_101_104 spanII0_101_107)) (join spanII0_101_112 (join spanII0_101_118 spanII0_101_125))) (join (join spanII0_101_131 (join spanII0_101_136 spanII0_101_140)) (join spanII0_101_143 (join spanII0_101_144 spanII0_101_145))))
private theorem spanII1_108_109 : Branch 0 108 7 4760 119 109 115 :=
  leaf (z:=12015) (d:=90) (g:=4352) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_116 : Branch 0 108 7 4760 119 116 124 :=
  leaf (z:=12015) (d:=20) (g:=4702) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_125 : Branch 0 108 7 4760 119 125 133 :=
  leaf (z:=12015) (d:=0) (g:=5082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_134 : Branch 0 108 7 4760 119 134 140 :=
  leaf (z:=12015) (d:=0) (g:=5442) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_141 : Branch 0 108 7 4760 119 141 145 :=
  leaf (z:=12015) (d:=0) (g:=5722) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_146 : Branch 0 108 7 4760 119 146 148 :=
  leaf (z:=12015) (d:=0) (g:=5922) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_149 : Branch 0 108 7 4760 119 149 149 :=
  leaf (z:=12015) (d:=0) (g:=6042) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII1_108_150 : Branch 0 108 7 4760 119 150 150 :=
  leaf (z:=12015) (d:=0) (g:=6082) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII1_108 : Branch 0 108 7 4760 119 109 150 :=
  (join (join (join spanII1_108_109 spanII1_108_116) (join spanII1_108_125 spanII1_108_134)) (join (join spanII1_108_141 spanII1_108_146) (join spanII1_108_149 spanII1_108_150)))
private theorem spanII2_120_121 : Branch 0 120 7 4679 134 121 130 :=
  leaf (z:=14476) (d:=120) (g:=4700) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_131 : Branch 0 120 7 4679 134 131 140 :=
  leaf (z:=14476) (d:=20) (g:=5200) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_141 : Branch 0 120 7 4679 134 141 147 :=
  leaf (z:=14476) (d:=0) (g:=5620) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_148 : Branch 0 120 7 4679 134 148 151 :=
  leaf (z:=14476) (d:=0) (g:=5900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_152 : Branch 0 120 7 4679 134 152 154 :=
  leaf (z:=14476) (d:=0) (g:=6060) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_155 : Branch 0 120 7 4679 134 155 155 :=
  leaf (z:=14476) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII2_120_156 : Branch 0 120 7 4679 134 156 156 :=
  leaf (z:=14476) (d:=0) (g:=6220) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII2_120 : Branch 0 120 7 4679 134 121 156 :=
  (join (join spanII2_120_121 (join spanII2_120_131 spanII2_120_141)) (join (join spanII2_120_148 spanII2_120_152) (join spanII2_120_155 spanII2_120_156)))
private theorem spanII3_135_136 : Branch 0 135 7 4613 155 136 146 :=
  leaf (z:=18307) (d:=180) (g:=5240) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_135_147 : Branch 0 135 7 4613 155 147 154 :=
  leaf (z:=18307) (d:=70) (g:=5790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_135_155 : Branch 0 135 7 4613 155 155 159 :=
  leaf (z:=18307) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_135_160 : Branch 0 135 7 4613 155 160 162 :=
  leaf (z:=18307) (d:=0) (g:=6380) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_135_163 : Branch 0 135 7 4613 155 163 163 :=
  leaf (z:=18307) (d:=0) (g:=6500) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_135_164 : Branch 0 135 7 4613 155 164 164 :=
  leaf (z:=18307) (d:=0) (g:=6540) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII3_135 : Branch 0 135 7 4613 155 136 164 :=
  (join (join spanII3_135_136 (join spanII3_135_147 spanII3_135_155)) (join spanII3_135_160 (join spanII3_135_163 spanII3_135_164)))
private theorem spanII3_156_157 : Branch 0 156 7 4613 159 157 165 :=
  leaf (z:=25542) (d:=10) (g:=6250) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII3_156_166 : Branch 0 156 7 4613 159 166 166 :=
  leaf (z:=25542) (d:=0) (g:=6620) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII3_156 : Branch 0 156 7 4613 159 157 166 :=
  (join spanII3_156_157 spanII3_156_166)
private theorem spanII4_160_161 : Branch 0 160 7 4546 171 161 168 :=
  leaf (z:=27234) (d:=90) (g:=6330) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII4_160_169 : Branch 0 160 7 4546 171 169 172 :=
  leaf (z:=27234) (d:=10) (g:=6730) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII4_160_173 : Branch 0 160 7 4546 171 173 174 :=
  leaf (z:=27234) (d:=0) (g:=6900) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII4_160 : Branch 0 160 7 4546 171 161 174 :=
  (join spanII4_160_161 (join spanII4_160_169 spanII4_160_173))
private theorem spanII4_172_173 : Branch 0 172 7 4546 174 173 176 :=
  leaf (z:=33058) (d:=0) (g:=6900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII4_172_177 : Branch 0 172 7 4546 174 177 177 :=
  leaf (z:=33058) (d:=0) (g:=7060) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII4_172 : Branch 0 172 7 4546 174 173 177 :=
  (join spanII4_172_173 spanII4_172_177)
private theorem spanII5_175_176 : Branch 0 175 7 4393 179 176 180 :=
  leaf (z:=34711) (d:=20) (g:=7000) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII5_175_181 : Branch 0 175 7 4393 179 181 182 :=
  leaf (z:=34711) (d:=0) (g:=7220) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII5_175 : Branch 0 175 7 4393 179 176 182 :=
  (join spanII5_175_176 spanII5_175_181)
private theorem spanII5_180_181 : Branch 0 180 7 4393 181 181 183 :=
  leaf (z:=37665) (d:=0) (g:=7220) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanII5_180_184 : Branch 0 180 7 4393 181 184 184 :=
  leaf (z:=37665) (d:=0) (g:=7340) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanII5_180 : Branch 0 180 7 4393 181 181 184 :=
  (join spanII5_180_181 spanII5_180_184)
private theorem spanIIb0_101_102 : Branch 7 101 7 5088 110 102 103 :=
  leaf (z:=15332) (d:=70) (g:=4092) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_104 : Branch 7 101 7 5088 110 104 107 :=
  leaf (z:=15332) (d:=50) (g:=4192) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_108 : Branch 7 101 7 5088 110 108 113 :=
  leaf (z:=15332) (d:=10) (g:=4392) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_114 : Branch 7 101 7 5088 110 114 121 :=
  leaf (z:=15332) (d:=0) (g:=4642) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_122 : Branch 7 101 7 5088 110 122 129 :=
  leaf (z:=15332) (d:=0) (g:=4962) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_130 : Branch 7 101 7 5088 110 130 136 :=
  leaf (z:=15332) (d:=0) (g:=5282) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_137 : Branch 7 101 7 5088 110 137 141 :=
  leaf (z:=15332) (d:=0) (g:=5562) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_142 : Branch 7 101 7 5088 110 142 144 :=
  leaf (z:=15332) (d:=0) (g:=5762) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb0_101_145 : Branch 7 101 7 5088 110 145 146 :=
  leaf (z:=15332) (d:=0) (g:=5882) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIb0_101 : Branch 7 101 7 5088 110 102 146 :=
  (join (join (join spanIIb0_101_102 spanIIb0_101_104) (join spanIIb0_101_108 spanIIb0_101_114)) (join (join spanIIb0_101_122 spanIIb0_101_130) (join spanIIb0_101_137 (join spanIIb0_101_142 spanIIb0_101_145))))
private theorem spanIIb1_111_112 : Branch 7 111 7 4990 117 112 122 :=
  leaf (z:=18139) (d:=40) (g:=4522) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb1_111_123 : Branch 7 111 7 4990 117 123 134 :=
  leaf (z:=18139) (d:=0) (g:=5002) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb1_111_135 : Branch 7 111 7 4990 117 135 143 :=
  leaf (z:=18139) (d:=0) (g:=5482) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb1_111_144 : Branch 7 111 7 4990 117 144 149 :=
  leaf (z:=18139) (d:=0) (g:=5842) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIb1_111 : Branch 7 111 7 4990 117 112 149 :=
  (join (join spanIIb1_111_112 spanIIb1_111_123) (join spanIIb1_111_135 spanIIb1_111_144))
private theorem spanIIb2_118_119 : Branch 7 118 7 4924 132 119 129 :=
  leaf (z:=20416) (d:=120) (g:=4620) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb2_118_130 : Branch 7 118 7 4924 132 130 141 :=
  leaf (z:=20416) (d:=10) (g:=5170) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb2_118_142 : Branch 7 118 7 4924 132 142 149 :=
  leaf (z:=20416) (d:=0) (g:=5660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb2_118_150 : Branch 7 118 7 4924 132 150 154 :=
  leaf (z:=20416) (d:=0) (g:=5980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb2_118_155 : Branch 7 118 7 4924 132 155 155 :=
  leaf (z:=20416) (d:=0) (g:=6180) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIb2_118 : Branch 7 118 7 4924 132 119 155 :=
  (join (join spanIIb2_118_119 spanIIb2_118_130) (join spanIIb2_118_142 (join spanIIb2_118_150 spanIIb2_118_155)))
private theorem spanIIb3_133_134 : Branch 7 133 7 4789 162 134 146 :=
  leaf (z:=26353) (d:=270) (g:=5070) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb3_133_147 : Branch 7 133 7 4789 162 147 156 :=
  leaf (z:=26353) (d:=140) (g:=5720) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb3_133_157 : Branch 7 133 7 4789 162 157 162 :=
  leaf (z:=26353) (d:=40) (g:=6220) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb3_133_163 : Branch 7 133 7 4789 162 163 166 :=
  leaf (z:=26353) (d:=0) (g:=6500) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb3_133_167 : Branch 7 133 7 4789 162 167 167 :=
  leaf (z:=26353) (d:=0) (g:=6660) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIb3_133 : Branch 7 133 7 4789 162 134 167 :=
  (join (join spanIIb3_133_134 spanIIb3_133_147) (join spanIIb3_133_157 (join spanIIb3_133_163 spanIIb3_133_167)))
private theorem spanIIb4_163_164 : Branch 7 163 7 4515 181 164 175 :=
  leaf (z:=44326) (d:=160) (g:=6380) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb4_163_176 : Branch 7 163 7 4515 181 176 181 :=
  leaf (z:=44326) (d:=40) (g:=6980) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb4_163_182 : Branch 7 163 7 4515 181 182 183 :=
  leaf (z:=44326) (d:=0) (g:=7260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem spanIIb4_163_184 : Branch 7 163 7 4515 181 184 184 :=
  leaf (z:=44326) (d:=0) (g:=7340) (by decide) (BW.Fee.section_of' (by decide +kernel))
theorem spanIIb4_163 : Branch 7 163 7 4515 181 164 184 :=
  (join (join spanIIb4_163_164 spanIIb4_163_176) (join spanIIb4_163_182 spanIIb4_163_184))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow

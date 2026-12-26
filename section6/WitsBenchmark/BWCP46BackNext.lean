/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.BWNewAtlasQuickIIP1_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackNext0_5_101 : Window 5 5 5 101 104 4768 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext0_5_101
private theorem winBackNext0_6_101 : Window 6 6 5 101 104 4768 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext0_6_101
private theorem wBackNext0 : Window 5 6 5 101 104 4768 :=
  (windowS winBackNext0_5_101 winBackNext0_6_101)
private theorem leafBackNext0_101 : Branch 5 101 5 4768 104 101 101 :=
  leaf (z:=9475) (d:=20) (g:=4102) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext0_102 : Branch 5 101 5 4768 104 102 103 :=
  leaf (z:=9475) (d:=10) (g:=4152) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext0_104 : Branch 5 101 5 4768 104 104 104 :=
  leaf (z:=9475) (d:=0) (g:=4242) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext0 : Cover 5 6 5 101 104 0 := cover wBackNext0 (join leafBackNext0_101 (join leafBackNext0_102 leafBackNext0_104))
private theorem winBackNext1_5_105 : Window 5 5 5 105 109 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_5_105
private theorem winBackNext1_5_110 : Window 5 5 5 110 111 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_5_110
private theorem winBackNext1_6_105 : Window 6 6 5 105 109 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_6_105
private theorem winBackNext1_6_110 : Window 6 6 5 110 111 4738 :=
  stripe (fun s j => 154+(15*s+7*j)/10) (fun s j => 162+(15*s+7*j)/10) Calc.Quick.checkBackNext1_6_110
private theorem wBackNext1 : Window 5 6 5 105 111 4738 :=
  (windowS (windowJ winBackNext1_5_105 winBackNext1_5_110) (windowJ winBackNext1_6_105 winBackNext1_6_110))
private theorem leafBackNext1_101 : Branch 5 105 5 4738 111 101 101 :=
  leaf (z:=10138) (d:=90) (g:=4032) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_102 : Branch 5 105 5 4738 111 102 103 :=
  leaf (z:=10138) (d:=80) (g:=4082) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_104 : Branch 5 105 5 4738 111 104 107 :=
  leaf (z:=10138) (d:=60) (g:=4182) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext1_108 : Branch 5 105 5 4738 111 108 111 :=
  leaf (z:=10138) (d:=20) (g:=4382) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext1 : Cover 5 6 5 105 111 0 := cover wBackNext1 (join (join leafBackNext1_101 leafBackNext1_102) (join leafBackNext1_104 leafBackNext1_108))
private theorem winBackNext2_5_112 : Window 5 5 5 112 116 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_5_112
private theorem winBackNext2_5_117 : Window 5 5 5 117 118 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_5_117
private theorem winBackNext2_6_112 : Window 6 6 5 112 116 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_6_112
private theorem winBackNext2_6_117 : Window 6 6 5 117 118 4757 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext2_6_117
private theorem wBackNext2 : Window 5 6 5 112 118 4757 :=
  (windowS (windowJ winBackNext2_5_112 winBackNext2_5_117) (windowJ winBackNext2_6_112 winBackNext2_6_117))
private theorem leafBackNext2_101 : Branch 5 112 5 4757 118 101 101 :=
  leaf (z:=11410) (d:=160) (g:=3962) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_102 : Branch 5 112 5 4757 118 102 103 :=
  leaf (z:=11410) (d:=150) (g:=4012) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_104 : Branch 5 112 5 4757 118 104 107 :=
  leaf (z:=11410) (d:=130) (g:=4112) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_108 : Branch 5 112 5 4757 118 108 113 :=
  leaf (z:=11410) (d:=90) (g:=4312) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext2_114 : Branch 5 112 5 4757 118 114 118 :=
  leaf (z:=11410) (d:=30) (g:=4612) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext2 : Cover 5 6 5 112 118 0 := cover wBackNext2 (join (join leafBackNext2_101 leafBackNext2_102) (join leafBackNext2_104 (join leafBackNext2_108 leafBackNext2_114)))
private theorem winBackNext3_5_119 : Window 5 5 5 119 123 4710 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext3_5_119
private theorem winBackNext3_6_119 : Window 6 6 5 119 123 4710 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext3_6_119
private theorem wBackNext3 : Window 5 6 5 119 123 4710 :=
  (windowS winBackNext3_5_119 winBackNext3_6_119)
private theorem leafBackNext3_101 : Branch 5 119 5 4710 123 101 101 :=
  leaf (z:=12844) (d:=210) (g:=3810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_102 : Branch 5 119 5 4710 123 102 103 :=
  leaf (z:=12844) (d:=200) (g:=3860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_104 : Branch 5 119 5 4710 123 104 107 :=
  leaf (z:=12844) (d:=180) (g:=3960) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_108 : Branch 5 119 5 4710 123 108 113 :=
  leaf (z:=12844) (d:=140) (g:=4160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_114 : Branch 5 119 5 4710 123 114 122 :=
  leaf (z:=12844) (d:=80) (g:=4460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext3_123 : Branch 5 119 5 4710 123 123 123 :=
  leaf (z:=12844) (d:=0) (g:=4900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext3 : Cover 5 6 5 119 123 0 := cover wBackNext3 (join (join leafBackNext3_101 (join leafBackNext3_102 leafBackNext3_104)) (join leafBackNext3_108 (join leafBackNext3_114 leafBackNext3_123)))
private theorem winBackNext4_5_124 : Window 5 5 5 124 128 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_5_124
private theorem winBackNext4_5_129 : Window 5 5 5 129 133 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_5_129
private theorem winBackNext4_6_124 : Window 6 6 5 124 128 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_6_124
private theorem winBackNext4_6_129 : Window 6 6 5 129 133 4682 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext4_6_129
private theorem wBackNext4 : Window 5 6 5 124 133 4682 :=
  (windowS (windowJ winBackNext4_5_124 winBackNext4_5_129) (windowJ winBackNext4_6_124 winBackNext4_6_129))
private theorem leafBackNext4_101 : Branch 5 124 5 4682 133 101 101 :=
  leaf (z:=13978) (d:=310) (g:=3710) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_102 : Branch 5 124 5 4682 133 102 103 :=
  leaf (z:=13978) (d:=300) (g:=3760) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_104 : Branch 5 124 5 4682 133 104 107 :=
  leaf (z:=13978) (d:=280) (g:=3860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_108 : Branch 5 124 5 4682 133 108 114 :=
  leaf (z:=13978) (d:=240) (g:=4060) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_115 : Branch 5 124 5 4682 133 115 123 :=
  leaf (z:=13978) (d:=170) (g:=4410) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext4_124 : Branch 5 124 5 4682 133 124 133 :=
  leaf (z:=13978) (d:=80) (g:=4860) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext4 : Cover 5 6 5 124 133 0 := cover wBackNext4 (join (join leafBackNext4_101 (join leafBackNext4_102 leafBackNext4_104)) (join leafBackNext4_108 (join leafBackNext4_115 leafBackNext4_124)))
private theorem winBackNext5_5_134 : Window 5 5 5 134 138 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_134
private theorem winBackNext5_5_139 : Window 5 5 5 139 143 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_139
private theorem winBackNext5_5_144 : Window 5 5 5 144 148 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_144
private theorem winBackNext5_5_149 : Window 5 5 5 149 153 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_149
private theorem winBackNext5_5_154 : Window 5 5 5 154 158 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_5_154
private theorem winBackNext5_6_134 : Window 6 6 5 134 138 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_134
private theorem winBackNext5_6_139 : Window 6 6 5 139 143 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_139
private theorem winBackNext5_6_144 : Window 6 6 5 144 148 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_144
private theorem winBackNext5_6_149 : Window 6 6 5 149 153 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_149
private theorem winBackNext5_6_154 : Window 6 6 5 154 158 4636 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext5_6_154
private theorem wBackNext5 : Window 5 6 5 134 158 4636 :=
  (windowS (windowJ (windowJ winBackNext5_5_134 winBackNext5_5_139) (windowJ winBackNext5_5_144 (windowJ winBackNext5_5_149 winBackNext5_5_154))) (windowJ (windowJ winBackNext5_6_134 winBackNext5_6_139) (windowJ winBackNext5_6_144 (windowJ winBackNext5_6_149 winBackNext5_6_154))))
private theorem leafBackNext5_101 : Branch 5 134 5 4636 158 101 101 :=
  leaf (z:=16565) (d:=560) (g:=3460) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_102 : Branch 5 134 5 4636 158 102 103 :=
  leaf (z:=16565) (d:=550) (g:=3510) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_104 : Branch 5 134 5 4636 158 104 107 :=
  leaf (z:=16565) (d:=530) (g:=3610) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_108 : Branch 5 134 5 4636 158 108 114 :=
  leaf (z:=16565) (d:=490) (g:=3810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_115 : Branch 5 134 5 4636 158 115 124 :=
  leaf (z:=16565) (d:=420) (g:=4160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_125 : Branch 5 134 5 4636 158 125 136 :=
  leaf (z:=16565) (d:=320) (g:=4660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_137 : Branch 5 134 5 4636 158 137 147 :=
  leaf (z:=16565) (d:=200) (g:=5260) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_148 : Branch 5 134 5 4636 158 148 155 :=
  leaf (z:=16565) (d:=90) (g:=5810) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext5_156 : Branch 5 134 5 4636 158 156 158 :=
  leaf (z:=16565) (d:=10) (g:=6210) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext5 : Cover 5 6 5 134 158 0 := cover wBackNext5 (join (join (join leafBackNext5_101 leafBackNext5_102) (join leafBackNext5_104 leafBackNext5_108)) (join (join leafBackNext5_115 leafBackNext5_125) (join leafBackNext5_137 (join leafBackNext5_148 leafBackNext5_156))))
private theorem winBackNext6_5_159 : Window 5 5 5 159 163 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_159
private theorem winBackNext6_5_164 : Window 5 5 5 164 168 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_164
private theorem winBackNext6_5_169 : Window 5 5 5 169 173 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_5_169
private theorem winBackNext6_6_159 : Window 6 6 5 159 163 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_159
private theorem winBackNext6_6_164 : Window 6 6 5 164 168 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_164
private theorem winBackNext6_6_169 : Window 6 6 5 169 173 4558 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext6_6_169
private theorem wBackNext6 : Window 5 6 5 159 173 4558 :=
  (windowS (windowJ winBackNext6_5_159 (windowJ winBackNext6_5_164 winBackNext6_5_169)) (windowJ winBackNext6_6_159 (windowJ winBackNext6_6_164 winBackNext6_6_169)))
private theorem leafBackNext6_101 : Branch 5 159 5 4558 173 101 109 :=
  leaf (z:=25424) (d:=710) (g:=3310) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_110 : Branch 5 159 5 4558 173 110 124 :=
  leaf (z:=25424) (d:=620) (g:=3760) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_125 : Branch 5 159 5 4558 173 125 142 :=
  leaf (z:=25424) (d:=470) (g:=4510) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_143 : Branch 5 159 5 4558 173 143 157 :=
  leaf (z:=25424) (d:=290) (g:=5410) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_158 : Branch 5 159 5 4558 173 158 167 :=
  leaf (z:=25424) (d:=140) (g:=6160) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_168 : Branch 5 159 5 4558 173 168 172 :=
  leaf (z:=25424) (d:=40) (g:=6660) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext6_173 : Branch 5 159 5 4558 173 173 173 :=
  leaf (z:=25424) (d:=0) (g:=6900) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext6 : Cover 5 6 5 159 173 0 := cover wBackNext6 (join (join leafBackNext6_101 (join leafBackNext6_110 leafBackNext6_125)) (join (join leafBackNext6_143 leafBackNext6_158) (join leafBackNext6_168 leafBackNext6_173)))
private theorem winBackNext7_5_174 : Window 5 5 5 174 178 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_5_174
private theorem winBackNext7_5_179 : Window 5 5 5 179 179 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_5_179
private theorem winBackNext7_6_174 : Window 6 6 5 174 178 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_6_174
private theorem winBackNext7_6_179 : Window 6 6 5 179 179 4409 :=
  stripe (fun s j => 158+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) Calc.Quick.checkBackNext7_6_179
private theorem wBackNext7 : Window 5 6 5 174 179 4409 :=
  (windowS (windowJ winBackNext7_5_174 winBackNext7_5_179) (windowJ winBackNext7_6_174 winBackNext7_6_179))
private theorem leafBackNext7_101 : Branch 5 174 5 4409 179 101 117 :=
  leaf (z:=32996) (d:=770) (g:=3250) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_118 : Branch 5 174 5 4409 179 118 141 :=
  leaf (z:=32996) (d:=600) (g:=4100) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_142 : Branch 5 174 5 4409 179 142 162 :=
  leaf (z:=32996) (d:=360) (g:=5300) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_163 : Branch 5 174 5 4409 179 163 174 :=
  leaf (z:=32996) (d:=150) (g:=6350) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackNext7_175 : Branch 5 174 5 4409 179 175 179 :=
  leaf (z:=32996) (d:=30) (g:=6950) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackNext7 : Cover 5 6 5 174 179 0 := cover wBackNext7 (join (join leafBackNext7_101 leafBackNext7_118) (join leafBackNext7_142 (join leafBackNext7_163 leafBackNext7_175)))
theorem certifiedBackNext : Cover 5 6 5 101 179 0 := (merge (merge (merge cBackNext0 cBackNext1) (merge cBackNext2 cBackNext3)) (merge (merge cBackNext4 cBackNext5) (merge cBackNext6 cBackNext7)))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Direct

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem entry60row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=36) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  have hi := hn.indices.2.1
  by_cases h105 : i ≤ 105
  · exact smallCap (l:=101) (u:=105) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h125 : i ≤ 125
  · exact smallCap (l:=106) (u:=125) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h155 : i ≤ 155
  · exact smallCap (l:=126) (u:=155) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h182 : i ≤ 182
  · exact smallCap (l:=156) (u:=182) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h201 : i ≤ 201
  · exact smallCap (l:=183) (u:=201) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=202) (u:=216) (K:=22) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=217) (u:=231) (K:=14) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h264 : i ≤ 264
  · exact smallCap (l:=232) (u:=264) (K:=4) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact cap_end (a:=265) (by omega) hh (by decide) hn

theorem entry60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact entry60row48 hp hc hs (by omega) hh hn

private theorem rear60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 119) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h125 : i ≤ 125
  · exact smallCap (l:=106) (u:=125) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h165 : i ≤ 165
  · exact smallCap (l:=126) (u:=165) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=166) (u:=195) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h211 : i ≤ 211
  · exact smallCap (l:=196) (u:=211) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h220 : i ≤ 220
  · exact smallCap (l:=212) (u:=220) (K:=37) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=221) (u:=227) (K:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=228) (u:=231) (K:=29) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=232) (u:=233) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=234) (u:=236) (K:=25) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h238 : i ≤ 238
  · exact smallCap (l:=237) (u:=238) (K:=24) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=239) (u:=240) (K:=22) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h242 : i ≤ 242
  · exact smallCap (l:=241) (u:=242) (K:=21) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=243) (u:=243) (K:=20) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=244) (u:=244) (K:=19) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem rear60row120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 120 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=55) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h170 : i ≤ 170
  · exact smallCap (l:=125) (u:=170) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h203 : i ≤ 203
  · exact smallCap (l:=171) (u:=203) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h220 : i ≤ 220
  · exact smallCap (l:=204) (u:=220) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h230 : i ≤ 230
  · exact smallCap (l:=221) (u:=230) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=231) (u:=236) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=237) (u:=241) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h245 : i ≤ 245
  · exact smallCap (l:=242) (u:=245) (K:=24) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=246) (u:=247) (K:=22) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem rear60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h119 : j ≤ 119
  · exact rear60row101 hp hc hs (by omega) h119 hd hu hn
  exact rear60row120 hp hc hs (by omega) hh hd hu hn

private theorem center60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h187 : i ≤ 187
  · exact discard (K:=43) (l:=133) (u:=187) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h216 : i ≤ 216
  · exact discard (K:=43) (l:=188) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=43) (l:=217) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=226) (u:=226) (K:=42) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem center60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact center60row123 hp hc hs (by omega) hh hd hu ht hk hn

private theorem speed60row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 164) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h237 : i ≤ 237
  · exact discard (K:=43) (l:=232) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h238 : i ≤ 238
  · exact discard (K:=43) (l:=238) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem speed60row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 166) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h239 : i ≤ 239
  · exact discard (K:=43) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=240) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem speed60row167 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 167 ≤ j) (hh : j ≤ 167) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h240 : i ≤ 240
  · exact discard (K:=43) (l:=234) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=241) (u:=242) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem speed60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 167) (hd : j+37 ≤ i) (hu : i-j < 76) (hg : 1000 ≤ spanGap i j) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h164 : j ≤ 164
  · exact speed60row157 hp hc hs (by omega) h164 hd hu hg hk hn
  by_cases h166 : j ≤ 166
  · exact speed60row165 hp hc hs (by omega) h166 hd hu hg hk hn
  exact speed60row167 hp hc hs (by omega) hh hd hu hg hk hn

private theorem tier1020row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=43) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem tier1020row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h229 : i ≤ 229
  · exact discard (K:=43) (l:=227) (u:=229) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=230) (u:=230) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1020row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=43) (l:=228) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1020row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=43) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1020row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 160) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1020) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=43) (l:=231) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem tier1020 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 160) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j) (ht : spanGap i j < 1020) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h130 : j ≤ 130
  · exact tier1020row123 hp hc hs (by omega) h130 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact tier1020row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1020row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact tier1020row140 hp hc hs (by omega) h149 hd hu hg ht hk hn
  exact tier1020row150 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine

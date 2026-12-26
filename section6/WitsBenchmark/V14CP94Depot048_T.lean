/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot038
public import WitsBenchmark.V14NewRapidHighNextZones
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewRapidHighNextTest75 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_835_entry75row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=41) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  have hi := hn.indices.2.1
  by_cases h115 : i ≤ 115
  · exact smallCap (l:=101) (u:=115) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h150 : i ≤ 150
  · exact smallCap (l:=116) (u:=150) (K:=47) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h185 : i ≤ 185
  · exact smallCap (l:=151) (u:=185) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=186) (u:=209) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=210) (u:=229) (K:=18) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h259 : i ≤ 259
  · exact smallCap (l:=230) (u:=259) (K:=6) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact cap_end (a:=260) (by omega) hh (by decide) hn

theorem entry75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_entry75row48 hp hc hs (by omega) hh hn

private theorem p94_835_rear75row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h127 : i ≤ 127
  · exact smallCap (l:=106) (u:=127) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=128) (u:=175) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=176) (u:=208) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=209) (u:=225) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact smallCap (l:=226) (u:=235) (K:=33) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h242 : i ≤ 242
  · exact smallCap (l:=236) (u:=242) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=243) (u:=247) (K:=24) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem rear75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_rear75row101 hp hc hs (by omega) hh hd hu hn

private theorem p94_835_center75row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h193 : i ≤ 193
  · exact discard (K:=48) (l:=133) (u:=193) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h223 : i ≤ 223
  · exact discard (K:=48) (l:=194) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=224) (u:=226) (K:=43) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem center75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_835_center75row123 hp hc hs (by omega) hh hd hu ht hk hn

private theorem p94_835_speed75row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 171) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h242 : i ≤ 242
  · exact discard (K:=48) (l:=232) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · exact discard (K:=48) (l:=243) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=48) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_speed75row172 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 172 ≤ j) (hh : j ≤ 176) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=80) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h247 : i ≤ 247
  · exact discard (K:=48) (l:=235) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=48) (l:=248) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_speed75row177 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 177 ≤ j) (hh : j ≤ 178) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=82) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  by_cases h249 : i ≤ 249
  · exact discard (K:=48) (l:=236) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=48) (l:=250) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem speed75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 178) (hd : j+37 ≤ i) (hu : i-j < 76) (hg : 1000 ≤ spanGap i j) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h171 : j ≤ 171
  · exact p94_835_speed75row157 hp hc hs (by omega) h171 hd hu hg hk hn
  by_cases h176 : j ≤ 176
  · exact p94_835_speed75row172 hp hc hs (by omega) h176 hd hu hg hk hn
  exact p94_835_speed75row177 hp hc hs (by omega) hh hd hu hg hk hn

private theorem p94_835_raise1060row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 135) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=48) (l:=225) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h236 : i ≤ 236
  · exact smallCap (l:=233) (u:=236) (K:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h238 : i ≤ 238
  · exact smallCap (l:=237) (u:=238) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=239) (u:=239) (K:=42) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_835_raise1060row136 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 136 ≤ j) (hh : j ≤ 140) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=48) (l:=228) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h239 : i ≤ 239
  · exact discard (K:=48) (l:=237) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=240) (u:=240) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_835_raise1060row141 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 141 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h238 : i ≤ 238
  · exact discard (K:=48) (l:=229) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h240 : i ≤ 240
  · exact discard (K:=48) (l:=239) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=48) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1060row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=73) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h241 : i ≤ 241
  · exact discard (K:=48) (l:=231) (u:=241) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact discard (K:=48) (l:=242) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=48) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1060row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=78) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=48) (l:=241) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem raise1060 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 170) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j) (ht : spanGap i j < 1060) (hk : k < 48)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h135 : j ≤ 135
  · exact p94_835_raise1060row123 hp hc hs (by omega) h135 hd hu hg ht hk hn
  by_cases h140 : j ≤ 140
  · exact p94_835_raise1060row136 hp hc hs (by omega) h140 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_835_raise1060row141 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact p94_835_raise1060row150 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact p94_835_raise1060row165 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_835_raise1080row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 133) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=237) (u:=240) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=241) (u:=242) (K:=38) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_835_raise1080row134 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 134 ≤ j) (hh : j ≤ 136) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h241 : i ≤ 241
  · exact discard (K:=43) (l:=239) (u:=241) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=242) (u:=243) (K:=41) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_835_raise1080row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=43) (l:=240) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=243) (u:=243) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1080row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h243 : i ≤ 243
  · exact discard (K:=43) (l:=241) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1080row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h245 : i ≤ 245
  · exact discard (K:=43) (l:=242) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1080row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=43) (l:=244) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=43) (l:=248) (u:=248) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_835_raise1080row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 175) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=78) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=43) (l:=246) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem raise1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 175) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1060 ≤ spanGap i j) (ht : spanGap i j < 1080) (hk : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h133 : j ≤ 133
  · exact p94_835_raise1080row123 hp hc hs (by omega) h133 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact p94_835_raise1080row134 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_835_raise1080row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_835_raise1080row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_835_raise1080row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact p94_835_raise1080row155 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact p94_835_raise1080row165 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextExtra60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Early60 (s : Nat) := Range (Early s) 101 123
def Center60 (s : Nat) := Range (Check s 7000) 123 131

private theorem p94_836_cell60_101 : Range (Early 60) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell60_107 : Range (Early 60) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell60_113 : Range (Early 60) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell60_119 : Range (Early 60) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_60 : Early60 60 := (appendRange (appendRange p94_836_cell60_101 p94_836_cell60_107) (appendRange p94_836_cell60_113 p94_836_cell60_119))

private theorem p94_836_cell60_123 : Range (Check 60 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell60_129 : Range (Check 60 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_60 : Center60 60 := (appendRange p94_836_cell60_123 p94_836_cell60_129)

private theorem p94_836_cell61_101 : Range (Early 61) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell61_107 : Range (Early 61) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell61_113 : Range (Early 61) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell61_119 : Range (Early 61) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_61 : Early60 61 := (appendRange (appendRange p94_836_cell61_101 p94_836_cell61_107) (appendRange p94_836_cell61_113 p94_836_cell61_119))

private theorem p94_836_cell61_123 : Range (Check 61 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell61_129 : Range (Check 61 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_61 : Center60 61 := (appendRange p94_836_cell61_123 p94_836_cell61_129)

private theorem p94_836_cell62_101 : Range (Early 62) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell62_107 : Range (Early 62) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell62_113 : Range (Early 62) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell62_119 : Range (Early 62) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_62 : Early60 62 := (appendRange (appendRange p94_836_cell62_101 p94_836_cell62_107) (appendRange p94_836_cell62_113 p94_836_cell62_119))

private theorem p94_836_cell62_123 : Range (Check 62 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell62_129 : Range (Check 62 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_62 : Center60 62 := (appendRange p94_836_cell62_123 p94_836_cell62_129)

private theorem p94_836_cell63_101 : Range (Early 63) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell63_107 : Range (Early 63) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell63_113 : Range (Early 63) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell63_119 : Range (Early 63) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_63 : Early60 63 := (appendRange (appendRange p94_836_cell63_101 p94_836_cell63_107) (appendRange p94_836_cell63_113 p94_836_cell63_119))

private theorem p94_836_cell63_123 : Range (Check 63 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell63_129 : Range (Check 63 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_63 : Center60 63 := (appendRange p94_836_cell63_123 p94_836_cell63_129)

private theorem p94_836_cell64_101 : Range (Early 64) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell64_107 : Range (Early 64) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell64_113 : Range (Early 64) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell64_119 : Range (Early 64) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_64 : Early60 64 := (appendRange (appendRange p94_836_cell64_101 p94_836_cell64_107) (appendRange p94_836_cell64_113 p94_836_cell64_119))

private theorem p94_836_cell64_123 : Range (Check 64 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell64_129 : Range (Check 64 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_64 : Center60 64 := (appendRange p94_836_cell64_123 p94_836_cell64_129)

private theorem p94_836_cell65_101 : Range (Early 65) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell65_107 : Range (Early 65) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell65_113 : Range (Early 65) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell65_119 : Range (Early 65) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_65 : Early60 65 := (appendRange (appendRange p94_836_cell65_101 p94_836_cell65_107) (appendRange p94_836_cell65_113 p94_836_cell65_119))

private theorem p94_836_cell65_123 : Range (Check 65 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell65_129 : Range (Check 65 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_65 : Center60 65 := (appendRange p94_836_cell65_123 p94_836_cell65_129)

private theorem p94_836_cell66_101 : Range (Early 66) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell66_107 : Range (Early 66) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell66_113 : Range (Early 66) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell66_119 : Range (Early 66) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_66 : Early60 66 := (appendRange (appendRange p94_836_cell66_101 p94_836_cell66_107) (appendRange p94_836_cell66_113 p94_836_cell66_119))

private theorem p94_836_cell66_123 : Range (Check 66 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell66_129 : Range (Check 66 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_66 : Center60 66 := (appendRange p94_836_cell66_123 p94_836_cell66_129)

private theorem p94_836_cell67_101 : Range (Early 67) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell67_107 : Range (Early 67) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell67_113 : Range (Early 67) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell67_119 : Range (Early 67) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_67 : Early60 67 := (appendRange (appendRange p94_836_cell67_101 p94_836_cell67_107) (appendRange p94_836_cell67_113 p94_836_cell67_119))

private theorem p94_836_cell67_123 : Range (Check 67 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell67_129 : Range (Check 67 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_67 : Center60 67 := (appendRange p94_836_cell67_123 p94_836_cell67_129)

private theorem p94_836_cell68_101 : Range (Early 68) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell68_107 : Range (Early 68) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell68_113 : Range (Early 68) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell68_119 : Range (Early 68) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_68 : Early60 68 := (appendRange (appendRange p94_836_cell68_101 p94_836_cell68_107) (appendRange p94_836_cell68_113 p94_836_cell68_119))

private theorem p94_836_cell68_123 : Range (Check 68 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell68_129 : Range (Check 68 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_68 : Center60 68 := (appendRange p94_836_cell68_123 p94_836_cell68_129)

private theorem p94_836_cell69_101 : Range (Early 69) 101 107 := fromFin (by decide +kernel)
private theorem p94_836_cell69_107 : Range (Early 69) 107 113 := fromFin (by decide +kernel)
private theorem p94_836_cell69_113 : Range (Early 69) 113 119 := fromFin (by decide +kernel)
private theorem p94_836_cell69_119 : Range (Early 69) 119 123 := fromFin (by decide +kernel)
private theorem p94_836_passEarly60_69 : Early60 69 := (appendRange (appendRange p94_836_cell69_101 p94_836_cell69_107) (appendRange p94_836_cell69_113 p94_836_cell69_119))

private theorem p94_836_cell69_123 : Range (Check 69 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_836_cell69_129 : Range (Check 69 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_836_passCenter60_69 : Center60 69 := (appendRange p94_836_cell69_123 p94_836_cell69_129)

theorem spanEarly60_60 : Range Early60 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact p94_836_passEarly60_60
  by_cases h61 : s=61
  · subst s; exact p94_836_passEarly60_61
  by_cases h62 : s=62
  · subst s; exact p94_836_passEarly60_62
  by_cases h63 : s=63
  · subst s; exact p94_836_passEarly60_63
  by_cases h64 : s=64
  · subst s; exact p94_836_passEarly60_64
  by_cases h65 : s=65
  · subst s; exact p94_836_passEarly60_65
  by_cases h66 : s=66
  · subst s; exact p94_836_passEarly60_66
  by_cases h67 : s=67
  · subst s; exact p94_836_passEarly60_67
  by_cases h68 : s=68
  · subst s; exact p94_836_passEarly60_68
  have h : s=69 := by omega
  subst s; exact p94_836_passEarly60_69
theorem spanCenter60_60 : Range Center60 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact p94_836_passCenter60_60
  by_cases h61 : s=61
  · subst s; exact p94_836_passCenter60_61
  by_cases h62 : s=62
  · subst s; exact p94_836_passCenter60_62
  by_cases h63 : s=63
  · subst s; exact p94_836_passCenter60_63
  by_cases h64 : s=64
  · subst s; exact p94_836_passCenter60_64
  by_cases h65 : s=65
  · subst s; exact p94_836_passCenter60_65
  by_cases h66 : s=66
  · subst s; exact p94_836_passCenter60_66
  by_cases h67 : s=67
  · subst s; exact p94_836_passCenter60_67
  by_cases h68 : s=68
  · subst s; exact p94_836_passCenter60_68
  have h : s=69 := by omega
  subst s; exact p94_836_passCenter60_69
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- V14NewRapidHighNextExtra70 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_837_cell70_101 : Range (Early 70) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell70_107 : Range (Early 70) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell70_113 : Range (Early 70) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell70_119 : Range (Early 70) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_70 : Early60 70 := (appendRange (appendRange p94_837_cell70_101 p94_837_cell70_107) (appendRange p94_837_cell70_113 p94_837_cell70_119))

private theorem p94_837_cell70_123 : Range (Check 70 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell70_129 : Range (Check 70 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_70 : Center60 70 := (appendRange p94_837_cell70_123 p94_837_cell70_129)

private theorem p94_837_cell71_101 : Range (Early 71) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell71_107 : Range (Early 71) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell71_113 : Range (Early 71) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell71_119 : Range (Early 71) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_71 : Early60 71 := (appendRange (appendRange p94_837_cell71_101 p94_837_cell71_107) (appendRange p94_837_cell71_113 p94_837_cell71_119))

private theorem p94_837_cell71_123 : Range (Check 71 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell71_129 : Range (Check 71 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_71 : Center60 71 := (appendRange p94_837_cell71_123 p94_837_cell71_129)

private theorem p94_837_cell72_101 : Range (Early 72) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell72_107 : Range (Early 72) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell72_113 : Range (Early 72) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell72_119 : Range (Early 72) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_72 : Early60 72 := (appendRange (appendRange p94_837_cell72_101 p94_837_cell72_107) (appendRange p94_837_cell72_113 p94_837_cell72_119))

private theorem p94_837_cell72_123 : Range (Check 72 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell72_129 : Range (Check 72 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_72 : Center60 72 := (appendRange p94_837_cell72_123 p94_837_cell72_129)

private theorem p94_837_cell73_101 : Range (Early 73) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell73_107 : Range (Early 73) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell73_113 : Range (Early 73) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell73_119 : Range (Early 73) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_73 : Early60 73 := (appendRange (appendRange p94_837_cell73_101 p94_837_cell73_107) (appendRange p94_837_cell73_113 p94_837_cell73_119))

private theorem p94_837_cell73_123 : Range (Check 73 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell73_129 : Range (Check 73 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_73 : Center60 73 := (appendRange p94_837_cell73_123 p94_837_cell73_129)

private theorem p94_837_cell74_101 : Range (Early 74) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell74_107 : Range (Early 74) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell74_113 : Range (Early 74) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell74_119 : Range (Early 74) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_74 : Early60 74 := (appendRange (appendRange p94_837_cell74_101 p94_837_cell74_107) (appendRange p94_837_cell74_113 p94_837_cell74_119))

private theorem p94_837_cell74_123 : Range (Check 74 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell74_129 : Range (Check 74 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_74 : Center60 74 := (appendRange p94_837_cell74_123 p94_837_cell74_129)

private theorem p94_837_cell75_101 : Range (Early 75) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell75_107 : Range (Early 75) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell75_113 : Range (Early 75) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell75_119 : Range (Early 75) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_75 : Early60 75 := (appendRange (appendRange p94_837_cell75_101 p94_837_cell75_107) (appendRange p94_837_cell75_113 p94_837_cell75_119))

private theorem p94_837_cell75_123 : Range (Check 75 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell75_129 : Range (Check 75 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_75 : Center60 75 := (appendRange p94_837_cell75_123 p94_837_cell75_129)

private theorem p94_837_cell76_101 : Range (Early 76) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell76_107 : Range (Early 76) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell76_113 : Range (Early 76) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell76_119 : Range (Early 76) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_76 : Early60 76 := (appendRange (appendRange p94_837_cell76_101 p94_837_cell76_107) (appendRange p94_837_cell76_113 p94_837_cell76_119))

private theorem p94_837_cell76_123 : Range (Check 76 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell76_129 : Range (Check 76 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_76 : Center60 76 := (appendRange p94_837_cell76_123 p94_837_cell76_129)

private theorem p94_837_cell77_101 : Range (Early 77) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell77_107 : Range (Early 77) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell77_113 : Range (Early 77) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell77_119 : Range (Early 77) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_77 : Early60 77 := (appendRange (appendRange p94_837_cell77_101 p94_837_cell77_107) (appendRange p94_837_cell77_113 p94_837_cell77_119))

private theorem p94_837_cell77_123 : Range (Check 77 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell77_129 : Range (Check 77 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_77 : Center60 77 := (appendRange p94_837_cell77_123 p94_837_cell77_129)

private theorem p94_837_cell78_101 : Range (Early 78) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell78_107 : Range (Early 78) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell78_113 : Range (Early 78) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell78_119 : Range (Early 78) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_78 : Early60 78 := (appendRange (appendRange p94_837_cell78_101 p94_837_cell78_107) (appendRange p94_837_cell78_113 p94_837_cell78_119))

private theorem p94_837_cell78_123 : Range (Check 78 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell78_129 : Range (Check 78 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_78 : Center60 78 := (appendRange p94_837_cell78_123 p94_837_cell78_129)

private theorem p94_837_cell79_101 : Range (Early 79) 101 107 := fromFin (by decide +kernel)
private theorem p94_837_cell79_107 : Range (Early 79) 107 113 := fromFin (by decide +kernel)
private theorem p94_837_cell79_113 : Range (Early 79) 113 119 := fromFin (by decide +kernel)
private theorem p94_837_cell79_119 : Range (Early 79) 119 123 := fromFin (by decide +kernel)
private theorem p94_837_passEarly60_79 : Early60 79 := (appendRange (appendRange p94_837_cell79_101 p94_837_cell79_107) (appendRange p94_837_cell79_113 p94_837_cell79_119))

private theorem p94_837_cell79_123 : Range (Check 79 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_837_cell79_129 : Range (Check 79 7000) 129 131 := fromFin (by decide +kernel)
private theorem p94_837_passCenter60_79 : Center60 79 := (appendRange p94_837_cell79_123 p94_837_cell79_129)

theorem spanEarly60_70 : Range Early60 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact p94_837_passEarly60_70
  by_cases h71 : s=71
  · subst s; exact p94_837_passEarly60_71
  by_cases h72 : s=72
  · subst s; exact p94_837_passEarly60_72
  by_cases h73 : s=73
  · subst s; exact p94_837_passEarly60_73
  by_cases h74 : s=74
  · subst s; exact p94_837_passEarly60_74
  by_cases h75 : s=75
  · subst s; exact p94_837_passEarly60_75
  by_cases h76 : s=76
  · subst s; exact p94_837_passEarly60_76
  by_cases h77 : s=77
  · subst s; exact p94_837_passEarly60_77
  by_cases h78 : s=78
  · subst s; exact p94_837_passEarly60_78
  have h : s=79 := by omega
  subst s; exact p94_837_passEarly60_79
theorem joinEarly60 : Range Early60 60 80 := appendRange spanEarly60_60 spanEarly60_70
theorem spanCenter60_70 : Range Center60 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact p94_837_passCenter60_70
  by_cases h71 : s=71
  · subst s; exact p94_837_passCenter60_71
  by_cases h72 : s=72
  · subst s; exact p94_837_passCenter60_72
  by_cases h73 : s=73
  · subst s; exact p94_837_passCenter60_73
  by_cases h74 : s=74
  · subst s; exact p94_837_passCenter60_74
  by_cases h75 : s=75
  · subst s; exact p94_837_passCenter60_75
  by_cases h76 : s=76
  · subst s; exact p94_837_passCenter60_76
  by_cases h77 : s=77
  · subst s; exact p94_837_passCenter60_77
  by_cases h78 : s=78
  · subst s; exact p94_837_passCenter60_78
  have h : s=79 := by omega
  subst s; exact p94_837_passCenter60_79
theorem joinCenter60 : Range Center60 60 80 := appendRange spanCenter60_60 spanCenter60_70
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- V14NewRapidHighNextExtraFee -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_838_charge60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := joinEarly60 s hs hu j (by omega) (by omega)
  by_cases h115 : i ≤ 115
  · exact Toll.exclude_all_late_early (z:=51) (l:=101) (u:=115) (B:=4) (d:=20) (g:=382)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late_early (z:=51) (l:=116) (u:=126) (B:=2) (d:=5) (g:=457)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_low (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  exact p94_838_charge60row101 hp hc hs hu (by omega) hh hn

private theorem p94_838_charge60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 123 ≤ j) (hh : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := joinCenter60 s hs hu j (by omega) (by omega)
  by_cases h122 : i ≤ 122
  · exact Toll.exclude_all_late (z:=58) (l:=101) (u:=122) (B:=4) (d:=28) (g:=374)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=58) (l:=123) (u:=139) (B:=1) (d:=6) (g:=484)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_mid (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 123 ≤ j) (hh : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_838_charge60row123 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextMid60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_839_low60row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h113 : i ≤ 113
  · exact smallCap (l:=106) (u:=113) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h148 : i ≤ 148
  · exact smallCap (l:=114) (u:=148) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h183 : i ≤ 183
  · exact smallCap (l:=149) (u:=183) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h203 : i ≤ 203
  · exact smallCap (l:=184) (u:=203) (K:=51) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact smallCap (l:=204) (u:=213) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h219 : i ≤ 219
  · exact smallCap (l:=214) (u:=219) (K:=39) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=220) (u:=222) (K:=36) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem low60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_low60row101 hp hc hs (by omega) hh hd hu hn

private theorem p94_839_mid60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=133) (u:=175) (K:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h202 : i ≤ 202
  · exact smallCap (l:=176) (u:=202) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=203) (u:=216) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=217) (u:=223) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem mid60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_mid60row123 hp hc hs (by omega) hh hd hu hn

private theorem p94_839_begin60row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100) (_hd : j+1 ≤ i) (_hu : i-j < 101)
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
  exact smallCap (l:=183) (u:=200) (K:=31) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem begin60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100) (hd : j+1 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_839_begin60row48 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHigh451Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High451
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_845_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High451
end

/- V14NewRapidHigh451 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_846_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high451 : Quote := ⟨45,79,40,1106804644422573056,553129554015075656,776,355,86,95820495652119838720⟩
theorem high451_ok : Good high451 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_846_use_entries (q:=high451) (h:=730) (by decide +kernel) Acc.High451.trialOK_here Acc.High451.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh452Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High452
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_852_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High452
end

/- V14NewRapidHigh452 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_853_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high452 : Quote := ⟨45,104,40,1222096794883257856,707864850087248839,798,362,90,114145802919501070336⟩
theorem high452_ok : Good high452 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_853_use_entries (q:=high452) (h:=750) (by decide +kernel) Acc.High452.trialOK_here Acc.High452.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighNextCharge60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_854_charge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := zone0 s hs hu j (by omega) (by omega)
  by_cases h108 : i ≤ 108
  · exact Toll.exclude_all_late (z:=60) (l:=101) (u:=108) (B:=8) (d:=57) (g:=345)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h127 : i ≤ 127
  · exact Toll.exclude_all_late (z:=60) (l:=109) (u:=127) (B:=4) (d:=49) (g:=385)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h150 : i ≤ 150
  · exact Toll.exclude_all_late (z:=60) (l:=128) (u:=150) (B:=4) (d:=30) (g:=480)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=60) (l:=151) (u:=168) (B:=2) (d:=7) (g:=595)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_first (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_854_charge60row131 hp hc hs hu (by omega) hh hn

private theorem p94_854_charge60row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 169)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h131 : i ≤ 131
  · exact Toll.exclude_all_late (z:=68) (l:=101) (u:=131) (B:=2) (d:=67) (g:=335)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h175 : i ≤ 175
  · exact Toll.exclude_all_late (z:=68) (l:=132) (u:=175) (B:=1) (d:=36) (g:=490)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h201 : i ≤ 201
  · exact Toll.exclude_all_late (z:=68) (l:=176) (u:=201) (B:=1) (d:=0) (g:=702)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact Toll.exclude_all_late (z:=68) (l:=202) (u:=209) (B:=1) (d:=0) (g:=806)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact Toll.exclude_all_late (z:=68) (l:=210) (u:=212) (B:=1) (d:=0) (g:=838)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=68) (l:=213) (u:=213) (B:=1) (d:=0) (g:=850)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

private theorem p94_854_charge60row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 170 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h130 : i ≤ 130
  · exact Toll.exclude_all_late (z:=71) (l:=101) (u:=130) (B:=2) (d:=76) (g:=326)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact Toll.exclude_all_late (z:=71) (l:=131) (u:=177) (B:=1) (d:=46) (g:=476)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h205 : i ≤ 205
  · exact Toll.exclude_all_late (z:=71) (l:=178) (u:=205) (B:=1) (d:=0) (g:=710)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact Toll.exclude_all_late (z:=71) (l:=206) (u:=213) (B:=1) (d:=0) (g:=822)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=71) (l:=214) (u:=215) (B:=1) (d:=0) (g:=854)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_second (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_cases h169 : j ≤ 169
  · exact p94_854_charge60row160 hp hc hs hu (by omega) h169 hn
  exact p94_854_charge60row170 hp hc hs hu (by omega) hh hn

private theorem p94_854_charge60row179 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=72) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone2 s hs hu j (by omega) (by omega)
  by_cases h145 : i ≤ 145
  · exact Toll.exclude_all_late (z:=74) (l:=101) (u:=145) (B:=1) (d:=98) (g:=304)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h194 : i ≤ 194
  · exact Toll.exclude_all_late (z:=74) (l:=146) (u:=194) (B:=1) (d:=53) (g:=529)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h217 : i ≤ 217
  · exact Toll.exclude_all_late (z:=74) (l:=195) (u:=217) (B:=1) (d:=4) (g:=774)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=74) (l:=218) (u:=220) (B:=1) (d:=0) (g:=870)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_last (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  exact p94_854_charge60row179 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

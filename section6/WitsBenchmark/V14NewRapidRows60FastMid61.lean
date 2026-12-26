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


private theorem rise960row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 141) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h216 : i ≤ 216
  · exact discard (K:=58) (l:=207) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=217) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h219 : i ≤ 219
  · exact discard (K:=58) (l:=219) (u:=219) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=220) (u:=220) (K:=57) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem rise960row142 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 142 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=209) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h221 : i ≤ 221
  · exact discard (K:=58) (l:=219) (u:=221) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=222) (u:=222) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise960row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 175) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h222 : i ≤ 222
  · exact discard (K:=58) (l:=212) (u:=222) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=58) (l:=223) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h226 : i ≤ 226
  · exact discard (K:=58) (l:=226) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise960row176 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 176 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=58) (l:=216) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=229) (u:=232) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise960 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 900 ≤ spanGap i j) (ht : spanGap i j < 960) (hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h141 : j ≤ 141
  · exact rise960row131 hp hc hs (by omega) h141 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact rise960row142 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h175 : j ≤ 175
  · exact rise960row155 hp hc hs (by omega) h175 hd hu hg ht hk hn
  exact rise960row176 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem rise980row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 138) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h221 : i ≤ 221
  · exact smallCap (l:=219) (u:=221) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=222) (u:=222) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=223) (u:=223) (K:=53) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem rise980row139 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 139 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h223 : i ≤ 223
  · exact discard (K:=55) (l:=220) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=224) (u:=224) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise980row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact discard (K:=55) (l:=222) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=226) (u:=226) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise980row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=55) (l:=224) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h228 : i ≤ 228
  · exact discard (K:=55) (l:=228) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise980row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 189) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h231 : i ≤ 231
  · exact discard (K:=55) (l:=227) (u:=231) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact discard (K:=55) (l:=232) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise980row190 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 190 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=55) (l:=231) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise980 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 960 ≤ spanGap i j) (ht : spanGap i j < 980) (hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : j ≤ 138
  · exact rise980row131 hp hc hs (by omega) h138 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact rise980row139 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact rise980row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact rise980row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h189 : j ≤ 189
  · exact rise980row170 hp hc hs (by omega) h189 hd hu hg ht hk hn
  exact rise980row190 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem rise1000row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=223) (u:=225) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=226) (u:=226) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem rise1000row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 136) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=224) (u:=226) (K:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=227) (u:=227) (K:=49) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem rise1000row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact discard (K:=51) (l:=224) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=51) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=228) (u:=228) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 149) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=51) (l:=226) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=51) (l:=227) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=51) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 184) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=51) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h235 : i ≤ 235
  · exact discard (K:=51) (l:=235) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem rise1000row185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h239 : i ≤ 239
  · exact discard (K:=51) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=240) (u:=240) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise1000 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 980 ≤ spanGap i j) (ht : spanGap i j < 1000) (hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h134 : j ≤ 134
  · exact rise1000row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact rise1000row135 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact rise1000row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact rise1000row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact rise1000row145 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact rise1000row150 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact rise1000row160 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h184 : j ≤ 184
  · exact rise1000row170 hp hc hs (by omega) h184 hd hu hg ht hk hn
  exact rise1000row185 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine

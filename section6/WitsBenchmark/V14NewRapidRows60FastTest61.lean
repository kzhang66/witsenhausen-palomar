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


private theorem tier1040row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 128) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=39) (l:=229) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact smallCap (l:=231) (u:=232) (K:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=233) (u:=233) (K:=37) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem tier1040row129 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 129 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=39) (l:=230) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=233) (u:=233) (K:=38) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem tier1040row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 132) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h233 : i ≤ 233
  · exact discard (K:=39) (l:=231) (u:=233) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=234) (u:=234) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1040row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 137) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=39) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=235) (u:=235) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1040row138 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 138 ≤ j) (hh : j ≤ 142) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=39) (l:=232) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1040row143 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 143 ≤ j) (hh : j ≤ 147) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=39) (l:=233) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=237) (u:=237) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1040row148 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 148 ≤ j) (hh : j ≤ 156) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h237 : i ≤ 237
  · exact discard (K:=39) (l:=234) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h238 : i ≤ 238
  · exact discard (K:=39) (l:=238) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1040row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 165) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1020 ≤ spanGap i j) (_ht : spanGap i j < 1040) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=39) (l:=236) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem tier1040 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 165) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1020 ≤ spanGap i j) (ht : spanGap i j < 1040) (hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h128 : j ≤ 128
  · exact tier1040row123 hp hc hs (by omega) h128 hd hu hg ht hk hn
  by_cases h129 : j ≤ 129
  · exact tier1040row129 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h132 : j ≤ 132
  · exact tier1040row130 hp hc hs (by omega) h132 hd hu hg ht hk hn
  by_cases h137 : j ≤ 137
  · exact tier1040row133 hp hc hs (by omega) h137 hd hu hg ht hk hn
  by_cases h142 : j ≤ 142
  · exact tier1040row138 hp hc hs (by omega) h142 hd hu hg ht hk hn
  by_cases h147 : j ≤ 147
  · exact tier1040row143 hp hc hs (by omega) h147 hd hu hg ht hk hn
  by_cases h156 : j ≤ 156
  · exact tier1040row148 hp hc hs (by omega) h156 hd hu hg ht hk hn
  exact tier1040row157 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem tier1060row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 127) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h235 : i ≤ 235
  · exact discard (K:=34) (l:=233) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h236 : i ≤ 236
  · exact discard (K:=34) (l:=236) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=237) (u:=237) (K:=33) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem tier1060row128 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 128 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h236 : i ≤ 236
  · exact discard (K:=34) (l:=234) (u:=236) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=34) (l:=237) (u:=237) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1060row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h237 : i ≤ 237
  · exact discard (K:=34) (l:=235) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=34) (l:=238) (u:=238) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1060row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h238 : i ≤ 238
  · exact discard (K:=34) (l:=236) (u:=238) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=34) (l:=239) (u:=239) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1060row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=34) (l:=237) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=34) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1060row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=34) (l:=239) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact discard (K:=34) (l:=243) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=34) (l:=244) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1060row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1040 ≤ spanGap i j) (_ht : spanGap i j < 1060) (_hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=34) (l:=242) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem tier1060 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 170) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1040 ≤ spanGap i j) (ht : spanGap i j < 1060) (hk : k < 34)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h127 : j ≤ 127
  · exact tier1060row123 hp hc hs (by omega) h127 hd hu hg ht hk hn
  by_cases h129 : j ≤ 129
  · exact tier1060row128 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact tier1060row130 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1060row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact tier1060row140 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact tier1060row150 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact tier1060row165 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem tier1080row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h240 : i ≤ 240
  · exact discard (K:=29) (l:=237) (u:=240) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=241) (u:=241) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1080row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=29) (l:=239) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=243) (u:=243) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1080row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 153) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h244 : i ≤ 244
  · exact discard (K:=29) (l:=241) (u:=244) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · exact discard (K:=29) (l:=245) (u:=245) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=246) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1080row154 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 154 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h248 : i ≤ 248
  · exact discard (K:=29) (l:=243) (u:=248) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=249) (u:=249) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem tier1080row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 175) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1060 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=29) (l:=247) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem tier1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 175) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1060 ≤ spanGap i j) (ht : spanGap i j < 1080) (hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h129 : j ≤ 129
  · exact tier1080row123 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact tier1080row130 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h153 : j ≤ 153
  · exact tier1080row140 hp hc hs (by omega) h153 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact tier1080row154 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact tier1080row170 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine

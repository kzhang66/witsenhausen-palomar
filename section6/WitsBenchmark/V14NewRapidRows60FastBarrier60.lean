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


private theorem ridge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 152) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=141) (u:=175) (K:=81) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=176) (u:=195) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=196) (u:=204) (K:=76) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=205) (u:=208) (K:=74) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=209) (u:=209) (K:=73) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=210) (u:=210) (K:=73) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem ridge60row153 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 153 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h192 : i ≤ 192
  · exact smallCap (l:=163) (u:=192) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h206 : i ≤ 206
  · exact smallCap (l:=193) (u:=206) (K:=84) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=207) (u:=211) (K:=81) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem ridge60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 159) (hd : j+10 ≤ i) (hu : i-j < 79) (ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h152 : j ≤ 152
  · exact ridge60row131 hp hc hs (by omega) h152 hd hu ht hn
  exact ridge60row153 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine

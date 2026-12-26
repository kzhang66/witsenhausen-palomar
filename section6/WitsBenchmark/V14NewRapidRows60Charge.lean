/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Strong
public import WitsBenchmark.V14NewRapidRows60Closed
public import WitsBenchmark.V14NewRapidRows60Toll
public import WitsBenchmark.V14NewRapidHighNextZones

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem charge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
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
  exact charge60row131 hp hc hs hu (by omega) hh hn

private theorem charge60row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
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

private theorem charge60row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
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
  · exact charge60row160 hp hc hs hu (by omega) h169 hn
  exact charge60row170 hp hc hs hu (by omega) hh hn

private theorem charge60row179 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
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
  exact charge60row179 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem large60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hj : 131 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) :
    900 ≤ spanGap i j ∧ j+10 ≤ i ∧ j ≤ 200 ∧ k < 105 ∧
    28275 ≤ 10000+250*s+25*j ∧ 10000+250*s+25*j ≤ 35000 := by
  have hj' := Rows60.upper_j hp hc hs hu hn
  have hg : 900 ≤ spanGap i j := by
    rcases le_or_gt 179 j with hh|hh
    · exact fee60_last hp hc hs hu hh (by omega) hn
    rcases le_or_gt 160 j with ht|ht
    · exact fee60_second hp hc hs hu ht (by omega) hn
    by_contra! hx
    have hd := fee60_first hp hc hs hu hj (by omega) hn
    exact ridge60 hp hc hs hj (by omega) hd (by unfold spanGap at hx; omega) hx hn
  have hd : j+10 ≤ i := by unfold spanGap at hg; omega
  have hc' := Rows60.cap hp hc hs hu (by omega) hn
  omega

theorem cap60 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : K ≤ k)
    (h₁ : 5100^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul hd hd
  have hc' := Rows60.cap hp hc hs hu (by omega) hn
  omega

theorem upper_band (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hk : 43 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    131 ≤ j ∧ j ≤ 200 ∧ j+10 ≤ i ∧ i ≤ j+156 ∧ k < 105 ∧
    900 ≤ spanGap i j := by
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨hg,hl,hh,ht,_,_⟩ := large60 hp hc hs hu hj hn
  have hd : i-j ≤ 156 := cap60 hp hc hs hu hk (by decide) hn
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

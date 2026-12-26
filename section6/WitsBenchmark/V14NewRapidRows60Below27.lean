/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60UpperChecks
public import WitsBenchmark.V14NewRapidRows60BandRisk
public import WitsBenchmark.V14NewRapidRows60Charge
public import WitsBenchmark.V14NewRapidRows60UpperVal60
public import WitsBenchmark.V14NewRapidRows60UpperVal61
public import WitsBenchmark.V14NewRapidRows60UpperVal62
public import WitsBenchmark.V14NewRapidRows60UpperVal63

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem band65_10 : Gain.Rows60Rapid.Band high451 65 28275 33425 250 1250 4230 :=
  (Rows60.band_iff Rows60.UpperChecks.high451 65 28275 33425 250 1250 4230).mp Rows60.UpperChecks.band65_10
private theorem band65_51 : Gain.Rows60Rapid.Band high451 65 28275 33425 1275 1950 3376 :=
  (Rows60.band_iff Rows60.UpperChecks.high451 65 28275 33425 1275 1950 3376).mp Rows60.UpperChecks.band65_51
private theorem band65_79 : Gain.Rows60Rapid.Band high51 65 28275 33425 1975 2750 2914 :=
  (Rows60.band_iff Rows60.UpperChecks.high51 65 28275 33425 1975 2750 2914).mp Rows60.UpperChecks.band65_79
private theorem band65_111 : Gain.Rows60Rapid.Band high51 65 28275 33425 2775 3100 2489 :=
  (Rows60.band_iff Rows60.UpperChecks.high51 65 28275 33425 2775 3100 2489).mp Rows60.UpperChecks.band65_111
private theorem band80_10 : Gain.Rows60Rapid.Band high452 80 28275 33425 250 1475 4880 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 250 1475 4880).mp Rows60.UpperChecks.band80_10
private theorem band80_60 : Gain.Rows60Rapid.Band high452 80 28275 33425 1500 2100 3839 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 1500 2100 3839).mp Rows60.UpperChecks.band80_60
private theorem band80_85 : Gain.Rows60Rapid.Band high452 80 28275 33425 2125 2450 3422 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 2125 2450 3422).mp Rows60.UpperChecks.band80_85

theorem risk60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s) (hu : s < 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  have hJ := Rows60.short_stop hp hc hs hu hn
  obtain ⟨hg,hl,_,ht,_,_⟩ := large60 hp hc hs (by omega) hj hn
  have hr : 28275 ≤ Gain.Rows60Rapid.radius s j := by unfold Gain.Rows60Rapid.radius; omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 33425 := by unfold Gain.Rows60Rapid.radius; omega
  have hd : i-j ≤ 124 := cap60 hp hc hs (by omega) hk (by decide) hn
  have hi : i ≤ 416 := by omega
  rcases le_or_gt 80 k with he|he
  · have hd' : i-j ≤ 98 := cap60 hp hc hs (by omega) he (by decide) hn
    by_cases h : i ≤ j+59
    · exact Gain.Rows60Rapid.exclude hp high452_ok band80_10 hg (by omega) hi hr hR
        (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    by_cases h' : i ≤ j+84
    · exact Gain.Rows60Rapid.exclude hp high452_ok band80_60 hg (by omega) hi hr hR
        (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    exact Gain.Rows60Rapid.exclude hp high452_ok band80_85 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
      (show k ≤ 104 by omega) (by simp) hn
  by_cases h : i ≤ j+50
  · exact Gain.Rows60Rapid.exclude hp high451_ok band65_10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  by_cases h' : i ≤ j+78
  · exact Gain.Rows60Rapid.exclude hp high451_ok band65_51 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  have hg' : 1000 ≤ spanGap i j := by
    have hj' : 153 ≤ j := by
      by_contra! hx
      have hx' := (Rows60.exact_price hn.gate (by omega)).1
      have hh : 79 ≤ i-j := by omega
      have hh' := Nat.mul_le_mul hh hh
      have hj' := Nat.mul_le_mul (show j+1 ≤ 153 by omega) (show j+1 ≤ 153 by omega)
      omega
    unfold spanGap; omega
  by_cases h'' : i ≤ j+110
  · exact Gain.Rows60Rapid.exclude hp high51_ok band65_79 hg' (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  exact Gain.Rows60Rapid.exclude hp high51_ok band65_111 hg' (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn
theorem below58 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 58 := by
  by_contra! hk
  have hl := h65
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨hg,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hd' : i-j ≤ 135 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_58 hp hk hl hr hR (by omega) hg (by omega) hd' hn

theorem below48 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  by_contra! hk
  have hl := below58 hp hc hs hu h65 hn
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  rcases le_or_gt 55 k with h55|h55
  · have hu' : i-j ≤ 140 := cap60 hp hc hs hu h55 (by decide) hn
    exact offset60_55 hp h55 (by omega) hr hR (by omega) g960 (by omega) hu' hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  rcases le_or_gt 51 k with h51|h51
  · have hu' : i-j ≤ 145 := cap60 hp hc hs hu h51 (by decide) hn
    exact offset60_51 hp h51 (by omega) hr hR (by omega) g980 (by omega) hu' hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 50 k with h50|h50
  · have hu' : i-j ≤ 147 := cap60 hp hc hs hu h50 (by decide) hn
    exact offset60_50 hp h50 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 149 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_48 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn

theorem below43 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 43 := by
  by_contra! hk
  have hl := below48 hp hc hs hu h65 hn
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 47 k with h47|h47
  · have hu' : i-j ≤ 151 := cap60 hp hc hs hu h47 (by decide) hn
    exact offset60_47 hp h47 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  rcases le_or_gt 45 k with h45|h45
  · have hu' : i-j ≤ 153 := cap60 hp hc hs hu h45 (by decide) hn
    exact offset60_45 hp h45 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  rcases le_or_gt 44 k with h44|h44
  · have hu' : i-j ≤ 154 := cap60 hp hc hs hu h44 (by decide) hn
    exact offset60_44 hp h44 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 156 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_43 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn

theorem below27 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 :=
  Rows60.band_risk hp hc hs hu (below43 hp hc hs (by omega) (risk60 hp hc hs hu hn) hn) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

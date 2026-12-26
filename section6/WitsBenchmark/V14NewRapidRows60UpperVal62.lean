/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60FromGate
public import WitsBenchmark.V14NewRapidRows60UpperQuotes
public import WitsBenchmark.V14NewRapidRows60Gain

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
private def offset60_47cut982 : Gain.Quote := {high982 with k := 47}
private theorem offset60_47cut982_ok : Gain.Good offset60_47cut982 := limit_quote high982_ok (k:=47) (by decide)
private theorem offset60_47zone10 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 250 1375 3224 := by decide +kernel
private theorem offset60_47zone56 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 1400 2250 2337 := by decide +kernel
private theorem offset60_47zone91 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 2275 2725 1870 := by decide +kernel
private def offset60_47cut550 : Gain.Quote := {high550 with k := 47}
private theorem offset60_47cut550_ok : Gain.Good offset60_47cut550 := limit_quote high550_ok (k:=47) (by decide)
private theorem offset60_47zone110 : Gain.Rows60Rapid.Band offset60_47cut550 47 28275 35000 2750 3425 1673 := by decide +kernel
private def offset60_47cut640 : Gain.Quote := {high640 with k := 47}
private theorem offset60_47cut640_ok : Gain.Good offset60_47cut640 := limit_quote high640_ok (k:=47) (by decide)
private theorem offset60_47zone138 : Gain.Rows60Rapid.Band offset60_47cut640 47 28275 35000 3450 3775 1440 := by decide +kernel

theorem offset60_47 (hp : p.σ=5) (hk : 47 ≤ k) (hu : k < 48)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 151)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h55 : i-j ≤ 55
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h90 : i-j ≤ 90
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone56 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone91 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h137 : i-j ≤ 137
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=110) (t:=148) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_47cut550_ok offset60_47zone110 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=138) (t:=170) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_47cut640_ok offset60_47zone138 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 47 by omega) (by simp) hn

private theorem offset60_45zone10 : Gain.Rows60Rapid.Band high983 45 28275 35000 250 1275 3187 := by decide +kernel
private theorem offset60_45zone52 : Gain.Rows60Rapid.Band high983 45 28275 35000 1300 2075 2367 := by decide +kernel
private theorem offset60_45zone84 : Gain.Rows60Rapid.Band high983 45 28275 35000 2100 2525 1920 := by decide +kernel
private theorem offset60_45zone102 : Gain.Rows60Rapid.Band high983 45 28275 35000 2550 2725 1723 := by decide +kernel
private def offset60_45cut550 : Gain.Quote := {high550 with k := 46}
private theorem offset60_45cut550_ok : Gain.Good offset60_45cut550 := limit_quote high550_ok (k:=46) (by decide)
private theorem offset60_45zone110 : Gain.Rows60Rapid.Band offset60_45cut550 45 28275 35000 2750 3175 1645 := by decide +kernel
private def offset60_45cut600 : Gain.Quote := {high600 with k := 46}
private theorem offset60_45cut600_ok : Gain.Good offset60_45cut600 := limit_quote high600_ok (k:=46) (by decide)
private theorem offset60_45zone128 : Gain.Rows60Rapid.Band offset60_45cut600 45 28275 35000 3200 3525 1490 := by decide +kernel
private def offset60_45cut640 : Gain.Quote := {high640 with k := 46}
private theorem offset60_45cut640_ok : Gain.Good offset60_45cut640 := limit_quote high640_ok (k:=46) (by decide)
private theorem offset60_45zone142 : Gain.Rows60Rapid.Band offset60_45cut640 45 28275 35000 3550 3825 1385 := by decide +kernel

theorem offset60_45 (hp : p.σ=5) (hk : 45 ≤ k) (hu : k < 47)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 153)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h51 : i-j ≤ 51
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone52 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h101 : i-j ≤ 101
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h127 : i-j ≤ 127
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=110) (t:=145) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_45cut550_ok offset60_45zone110 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h141 : i-j ≤ 141
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=128) (t:=159) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_45cut600_ok offset60_45zone128 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=142) (t:=171) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_45cut640_ok offset60_45zone142 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 46 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

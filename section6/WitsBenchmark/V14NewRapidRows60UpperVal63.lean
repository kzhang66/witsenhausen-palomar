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
private def offset60_44cut983 : Gain.Quote := {high983 with k := 44}
private theorem offset60_44cut983_ok : Gain.Good offset60_44cut983 := limit_quote high983_ok (k:=44) (by decide)
private theorem offset60_44zone10 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 250 1225 3114 := by decide +kernel
private theorem offset60_44zone50 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 1250 2000 2330 := by decide +kernel
private theorem offset60_44zone81 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 2025 2425 1893 := by decide +kernel
private theorem offset60_44zone98 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 2450 2625 1704 := by decide +kernel
private def offset60_44cut548 : Gain.Quote := {high548 with k := 44}
private theorem offset60_44cut548_ok : Gain.Good offset60_44cut548 := limit_quote high548_ok (k:=44) (by decide)
private theorem offset60_44zone106 : Gain.Rows60Rapid.Band offset60_44cut548 44 28275 35000 2650 3000 1625 := by decide +kernel
private def offset60_44cut600 : Gain.Quote := {high600 with k := 44}
private theorem offset60_44cut600_ok : Gain.Good offset60_44cut600 := limit_quote high600_ok (k:=44) (by decide)
private theorem offset60_44zone121 : Gain.Rows60Rapid.Band offset60_44cut600 44 28275 35000 3025 3350 1492 := by decide +kernel
private def offset60_44cut640 : Gain.Quote := {high640 with k := 44}
private theorem offset60_44cut640_ok : Gain.Good offset60_44cut640 := limit_quote high640_ok (k:=44) (by decide)
private theorem offset60_44zone135 : Gain.Rows60Rapid.Band offset60_44cut640 44 28275 35000 3375 3850 1384 := by decide +kernel

theorem offset60_44 (hp : p.σ=5) (hk : 44 ≤ k) (hu : k < 45)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 154)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h49 : i-j ≤ 49
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone50 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h97 : i-j ≤ 97
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone81 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h105 : i-j ≤ 105
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone98 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1080 ≤ spanGap i j := Rows60.corner (d:=106) (t:=141) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_44cut548_ok offset60_44zone106 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=121) (t:=153) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_44cut600_ok offset60_44zone121 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=135) (t:=164) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_44cut640_ok offset60_44zone135 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 44 by omega) (by simp) hn

private def offset60_43cut983 : Gain.Quote := {high983 with k := 43}
private theorem offset60_43cut983_ok : Gain.Good offset60_43cut983 := limit_quote high983_ok (k:=43) (by decide)
private theorem offset60_43zone10 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 250 1150 3077 := by decide +kernel
private theorem offset60_43zone47 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 1175 1850 2344 := by decide +kernel
private theorem offset60_43zone75 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 1875 2275 1935 := by decide +kernel
private theorem offset60_43zone92 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2300 2475 1737 := by decide +kernel
private theorem offset60_43zone100 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2500 2550 1654 := by decide +kernel
private theorem offset60_43zone103 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2575 2575 1624 := by decide +kernel
private theorem offset60_43zone104 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2600 2600 1615 := by decide +kernel
private def offset60_43cut548 : Gain.Quote := {high548 with k := 43}
private theorem offset60_43cut548_ok : Gain.Good offset60_43cut548 := limit_quote high548_ok (k:=43) (by decide)
private theorem offset60_43zone105 : Gain.Rows60Rapid.Band offset60_43cut548 43 28275 35000 2625 2900 1605 := by decide +kernel
private def offset60_43cut550 : Gain.Quote := {high550 with k := 43}
private theorem offset60_43cut550_ok : Gain.Good offset60_43cut550 := limit_quote high550_ok (k:=43) (by decide)
private theorem offset60_43zone117 : Gain.Rows60Rapid.Band offset60_43cut550 43 28275 35000 2925 3100 1498 := by decide +kernel
private def offset60_43cut600 : Gain.Quote := {high600 with k := 43}
private theorem offset60_43cut600_ok : Gain.Good offset60_43cut600 := limit_quote high600_ok (k:=43) (by decide)
private theorem offset60_43zone125 : Gain.Rows60Rapid.Band offset60_43cut600 43 28275 35000 3125 3325 1432 := by decide +kernel
private def offset60_43cut640 : Gain.Quote := {high640 with k := 43}
private theorem offset60_43cut640_ok : Gain.Good offset60_43cut640 := limit_quote high640_ok (k:=43) (by decide)
private theorem offset60_43zone134 : Gain.Rows60Rapid.Band offset60_43cut640 43 28275 35000 3350 3900 1365 := by decide +kernel

theorem offset60_43 (hp : p.σ=5) (hk : 43 ≤ k) (hu : k < 44)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 156)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h46 : i-j ≤ 46
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h74 : i-j ≤ 74
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone47 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h91 : i-j ≤ 91
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone75 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h99 : i-j ≤ 99
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone92 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h102 : i-j ≤ 102
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone100 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h103 : i-j ≤ 103
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone104 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1080 ≤ spanGap i j := Rows60.corner (d:=105) (t:=139) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut548_ok offset60_43zone105 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h124 : i-j ≤ 124
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=117) (t:=148) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut550_ok offset60_43zone117 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=125) (t:=155) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut600_ok offset60_43zone125 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=134) (t:=162) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_43cut640_ok offset60_43zone134 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 43 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

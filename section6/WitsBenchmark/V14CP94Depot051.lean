/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot025_T
public import WitsBenchmark.V14CP94Depot024_T
public import WitsBenchmark.V14CP94Depot049_T

@[expose] public section

/- V14NewRapidHighNextVal71 -/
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
private def p94_887_cross75_37cut541 : Gain.Quote := {high541 with k := 38}
private theorem p94_887_cross75_37cut541_ok : Gain.Good p94_887_cross75_37cut541 := limit_quote high541_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone76 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 1900 2325 1756 := by decide +kernel
private theorem p94_887_cross75_37zone94 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2350 2575 1559 := by decide +kernel
private theorem p94_887_cross75_37zone104 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2600 2700 1464 := by decide +kernel
private theorem p94_887_cross75_37zone109 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2725 2750 1420 := by decide +kernel
private theorem p94_887_cross75_37zone111 : Gain.Rapid.Band p94_887_cross75_37cut541 37 31825 35000 2775 2775 1403 := by decide +kernel
private theorem p94_887_cross75_37zone112 : Gain.Rapid.Band high558 37 31825 35000 2800 2950 1395 := by decide +kernel
private theorem p94_887_cross75_37zone119 : Gain.Rapid.Band high573 37 31825 35000 2975 3175 1338 := by decide +kernel
private theorem p94_887_cross75_37zone128 : Gain.Rapid.Band high573 37 31825 35000 3200 3250 1272 := by decide +kernel
private theorem p94_887_cross75_37zone131 : Gain.Rapid.Band high573 37 31825 35000 3275 3300 1251 := by decide +kernel
private theorem p94_887_cross75_37zone133 : Gain.Rapid.Band high573 37 31825 35000 3325 3325 1237 := by decide +kernel
private def p94_887_cross75_37cut640 : Gain.Quote := {high640 with k := 38}
private theorem p94_887_cross75_37cut640_ok : Gain.Good p94_887_cross75_37cut640 := limit_quote high640_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone134 : Gain.Rapid.Band p94_887_cross75_37cut640 37 31825 35000 3350 3450 1230 := by decide +kernel
private def p94_887_cross75_37cut650 : Gain.Quote := {high650 with k := 38}
private theorem p94_887_cross75_37cut650_ok : Gain.Good p94_887_cross75_37cut650 := limit_quote high650_ok (k:=38) (by decide)
private theorem p94_887_cross75_37zone139 : Gain.Rapid.Band p94_887_cross75_37cut650 37 31825 35000 3475 3775 1197 := by decide +kernel
private theorem p94_887_cross75_37zone152 : Gain.Rapid.Band p94_887_cross75_37cut650 37 31825 35000 3800 3925 1119 := by decide +kernel
private theorem p94_887_cross75_37zone158 : Gain.Rapid.Band high733 37 31825 35000 3950 4075 1086 := by decide +kernel

theorem cross75_37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 163)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h103 : i-j ≤ 103
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone94 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h108 : i-j ≤ 108
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone104 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone109 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h111 : i-j ≤ 111
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut541_ok p94_887_cross75_37zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h118 : i-j ≤ 118
  · have hg : 1100 ≤ spanGap i j := corner (d:=112) (t:=136) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high558_ok p94_887_cross75_37zone112 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h127 : i-j ≤ 127
  · have hg : 1140 ≤ spanGap i j := corner (d:=119) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone119 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1140 ≤ spanGap i j := corner (d:=128) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone128 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hg : 1140 ≤ spanGap i j := corner (d:=131) (t:=152) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1140 ≤ spanGap i j := corner (d:=133) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_887_cross75_37zone133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h138 : i-j ≤ 138
  · have hg : 1280 ≤ spanGap i j := corner (d:=134) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut640_ok p94_887_cross75_37zone134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h151 : i-j ≤ 151
  · have hg : 1300 ≤ spanGap i j := corner (d:=139) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut650_ok p94_887_cross75_37zone139 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h157 : i-j ≤ 157
  · have hg : 1300 ≤ spanGap i j := corner (d:=152) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_37cut650_ok p94_887_cross75_37zone152 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=158) (t:=175) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high733_ok p94_887_cross75_37zone158 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private def p94_887_cross75_39cut541 : Gain.Quote := {high541 with k := 40}
private theorem p94_887_cross75_39cut541_ok : Gain.Good p94_887_cross75_39cut541 := limit_quote high541_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone76 : Gain.Rapid.Band p94_887_cross75_39cut541 39 31825 35000 1900 2525 1823 := by decide +kernel
private theorem p94_887_cross75_39zone102 : Gain.Rapid.Band p94_887_cross75_39cut541 39 31825 35000 2550 2875 1543 := by decide +kernel
private def p94_887_cross75_39cut560 : Gain.Quote := {high560 with k := 40}
private theorem p94_887_cross75_39cut560_ok : Gain.Good p94_887_cross75_39cut560 := limit_quote high560_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone116 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 2900 3150 1420 := by decide +kernel
private theorem p94_887_cross75_39zone127 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 3175 3250 1334 := by decide +kernel
private theorem p94_887_cross75_39zone131 : Gain.Rapid.Band p94_887_cross75_39cut560 39 31825 35000 3275 3300 1305 := by decide +kernel
private def p94_887_cross75_39cut640 : Gain.Quote := {high640 with k := 40}
private theorem p94_887_cross75_39cut640_ok : Gain.Good p94_887_cross75_39cut640 := limit_quote high640_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone133 : Gain.Rapid.Band p94_887_cross75_39cut640 39 31825 35000 3325 3675 1291 := by decide +kernel
private def p94_887_cross75_39cut650 : Gain.Quote := {high650 with k := 40}
private theorem p94_887_cross75_39cut650_ok : Gain.Good p94_887_cross75_39cut650 := limit_quote high650_ok (k:=40) (by decide)
private theorem p94_887_cross75_39zone148 : Gain.Rapid.Band p94_887_cross75_39cut650 39 31825 35000 3700 4025 1193 := by decide +kernel

theorem cross75_39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 41)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 161)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h101 : i-j ≤ 101
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut541_ok p94_887_cross75_39zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut541_ok p94_887_cross75_39zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h126 : i-j ≤ 126
  · have hg : 1120 ≤ spanGap i j := corner (d:=116) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone116 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1120 ≤ spanGap i j := corner (d:=127) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone127 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hg : 1120 ≤ spanGap i j := corner (d:=131) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut560_ok p94_887_cross75_39zone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1280 ≤ spanGap i j := corner (d:=133) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_39cut640_ok p94_887_cross75_39zone133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 40 by omega) (by simp) hn
  have hg : 1300 ≤ spanGap i j := corner (d:=148) (t:=169) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_887_cross75_39cut650_ok p94_887_cross75_39zone148 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 40 by omega) (by simp) hn

private def p94_887_cross75_41cut548 : Gain.Quote := {high548 with k := 42}
private theorem p94_887_cross75_41cut548_ok : Gain.Good p94_887_cross75_41cut548 := limit_quote high548_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone76 : Gain.Rapid.Band p94_887_cross75_41cut548 41 31825 35000 1900 2550 1890 := by decide +kernel
private theorem p94_887_cross75_41zone103 : Gain.Rapid.Band p94_887_cross75_41cut548 41 31825 35000 2575 2850 1595 := by decide +kernel
private def p94_887_cross75_41cut550 : Gain.Quote := {high550 with k := 42}
private theorem p94_887_cross75_41cut550_ok : Gain.Good p94_887_cross75_41cut550 := limit_quote high550_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone115 : Gain.Rapid.Band p94_887_cross75_41cut550 41 31825 35000 2875 3075 1486 := by decide +kernel
private def p94_887_cross75_41cut600 : Gain.Quote := {high600 with k := 42}
private theorem p94_887_cross75_41cut600_ok : Gain.Good p94_887_cross75_41cut600 := limit_quote high600_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone124 : Gain.Rapid.Band p94_887_cross75_41cut600 41 31825 35000 3100 3275 1413 := by decide +kernel
private def p94_887_cross75_41cut640 : Gain.Quote := {high640 with k := 42}
private theorem p94_887_cross75_41cut640_ok : Gain.Good p94_887_cross75_41cut640 := limit_quote high640_ok (k:=42) (by decide)
private theorem p94_887_cross75_41zone132 : Gain.Rapid.Band p94_887_cross75_41cut640 41 31825 35000 3300 3900 1352 := by decide +kernel
private theorem p94_887_cross75_41zone157 : Gain.Rapid.Band p94_887_cross75_41cut640 41 31825 35000 3925 3950 1190 := by decide +kernel

theorem cross75_41 (hp : p.σ=5) (hk : 41 ≤ k) (hu : k < 43)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 158)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h102 : i-j ≤ 102
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut548_ok p94_887_cross75_41zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut548_ok p94_887_cross75_41zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1100 ≤ spanGap i j := corner (d:=115) (t:=144) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut550_ok p94_887_cross75_41zone115 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1200 ≤ spanGap i j := corner (d:=124) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut600_ok p94_887_cross75_41zone124 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  by_cases h156 : i-j ≤ 156
  · have hg : 1280 ≤ spanGap i j := corner (d:=132) (t:=158) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_41cut640_ok p94_887_cross75_41zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 42 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=157) (t:=179) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_887_cross75_41cut640_ok p94_887_cross75_41zone157 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 42 by omega) (by simp) hn

private theorem p94_887_cross75_36zone76 : Gain.Rapid.Band high556 36 31825 35000 1900 2500 1687 := by decide +kernel
private theorem p94_887_cross75_36zone101 : Gain.Rapid.Band high556 36 31825 35000 2525 2825 1428 := by decide +kernel
private theorem p94_887_cross75_36zone114 : Gain.Rapid.Band high556 36 31825 35000 2850 2975 1319 := by decide +kernel
private def p94_887_cross75_36cut573 : Gain.Quote := {high573 with k := 36}
private theorem p94_887_cross75_36cut573_ok : Gain.Good p94_887_cross75_36cut573 := limit_quote high573_ok (k:=36) (by decide)
private theorem p94_887_cross75_36zone120 : Gain.Rapid.Band p94_887_cross75_36cut573 36 31825 35000 3000 3100 1273 := by decide +kernel
private theorem p94_887_cross75_36zone125 : Gain.Rapid.Band high596 36 31825 35000 3125 3375 1236 := by decide +kernel
private theorem p94_887_cross75_36zone136 : Gain.Rapid.Band high646 36 31825 35000 3400 3800 1162 := by decide +kernel
private theorem p94_887_cross75_36zone153 : Gain.Rapid.Band high646 36 31825 35000 3825 3975 1062 := by decide +kernel
private theorem p94_887_cross75_36zone160 : Gain.Rapid.Band high736 36 31825 35000 4000 4100 1025 := by decide +kernel

theorem cross75_36 (hp : p.σ=5) (hk : 36 ≤ k) (hu : k < 37)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 164)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h100 : i-j ≤ 100
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone101 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h119 : i-j ≤ 119
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_887_cross75_36zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h124 : i-j ≤ 124
  · have hg : 1140 ≤ spanGap i j := corner (d:=120) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_887_cross75_36cut573_ok p94_887_cross75_36zone120 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1180 ≤ spanGap i j := corner (d:=125) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_887_cross75_36zone125 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1280 ≤ spanGap i j := corner (d:=136) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_887_cross75_36zone136 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h159 : i-j ≤ 159
  · have hg : 1280 ≤ spanGap i j := corner (d:=153) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_887_cross75_36zone153 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=160) (t:=176) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high736_ok p94_887_cross75_36zone160 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal75 -/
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
private def p94_888_cross75_43cut982 : Gain.Quote := {high982 with k := 46}
private theorem p94_888_cross75_43cut982_ok : Gain.Good p94_888_cross75_43cut982 := limit_quote high982_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone76 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 1900 2325 2020 := by decide +kernel
private theorem p94_888_cross75_43zone94 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 2350 2525 1807 := by decide +kernel
private theorem p94_888_cross75_43zone102 : Gain.Rapid.Band p94_888_cross75_43cut982 43 31825 35000 2550 2600 1723 := by decide +kernel
private def p94_888_cross75_43cut548 : Gain.Quote := {high548 with k := 46}
private theorem p94_888_cross75_43cut548_ok : Gain.Good p94_888_cross75_43cut548 := limit_quote high548_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone105 : Gain.Rapid.Band p94_888_cross75_43cut548 43 31825 35000 2625 3000 1693 := by decide +kernel
private def p94_888_cross75_43cut600 : Gain.Quote := {high600 with k := 46}
private theorem p94_888_cross75_43cut600_ok : Gain.Good p94_888_cross75_43cut600 := limit_quote high600_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone121 : Gain.Rapid.Band p94_888_cross75_43cut600 43 31825 35000 3025 3375 1547 := by decide +kernel
private def p94_888_cross75_43cut640 : Gain.Quote := {high640 with k := 46}
private theorem p94_888_cross75_43cut640_ok : Gain.Good p94_888_cross75_43cut640 := limit_quote high640_ok (k:=46) (by decide)
private theorem p94_888_cross75_43zone136 : Gain.Rapid.Band p94_888_cross75_43cut640 43 31825 35000 3400 3900 1429 := by decide +kernel

theorem cross75_43 (hp : p.σ=5) (hk : 43 ≤ k) (hu : k < 47)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1060 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 156)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h101 : i-j ≤ 101
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone94 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut982_ok p94_888_cross75_43zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1080 ≤ spanGap i j := corner (d:=105) (t:=139) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut548_ok p94_888_cross75_43zone105 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1200 ≤ spanGap i j := corner (d:=121) (t:=151) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_43cut600_ok p94_888_cross75_43zone121 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=136) (t:=164) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_888_cross75_43cut640_ok p94_888_cross75_43zone136 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 46 by omega) (by simp) hn

private def p94_888_cross75_47cut982 : Gain.Quote := {high982 with k := 47}
private theorem p94_888_cross75_47cut982_ok : Gain.Good p94_888_cross75_47cut982 := limit_quote high982_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone76 : Gain.Rapid.Band p94_888_cross75_47cut982 47 31825 35000 1900 2750 2051 := by decide +kernel
private def p94_888_cross75_47cut550 : Gain.Quote := {high550 with k := 47}
private theorem p94_888_cross75_47cut550_ok : Gain.Good p94_888_cross75_47cut550 := limit_quote high550_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone111 : Gain.Rapid.Band p94_888_cross75_47cut550 47 31825 35000 2775 3675 1664 := by decide +kernel
private def p94_888_cross75_47cut640 : Gain.Quote := {high640 with k := 47}
private theorem p94_888_cross75_47cut640_ok : Gain.Good p94_888_cross75_47cut640 := limit_quote high640_ok (k:=47) (by decide)
private theorem p94_888_cross75_47zone148 : Gain.Rapid.Band p94_888_cross75_47cut640 47 31825 35000 3700 3775 1369 := by decide +kernel

theorem cross75_47 (hp : p.σ=5) (hk : 47 ≤ k) (hu : k < 48)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1060 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 151)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h110 : i-j ≤ 110
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_888_cross75_47cut982_ok p94_888_cross75_47zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1100 ≤ spanGap i j := corner (d:=111) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_888_cross75_47cut550_ok p94_888_cross75_47zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=148) (t:=178) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_888_cross75_47cut640_ok p94_888_cross75_47zone148 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 47 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

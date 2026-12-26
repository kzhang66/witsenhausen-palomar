/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper45
public import WitsBenchmark.V14NewRapidRows40Spread42
public import WitsBenchmark.V14NewRapidRows40Bid13_T
public import WitsBenchmark.V14NewRapidRows40Bid14_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack
private def bid42A_lower45_44 : Gain.Quote := {lower45_44 with k := 42}
private theorem bid42A_lower45_44_ok : Gain.Good bid42A_lower45_44 :=
  limit_quote lower45_44_ok (k:=42) (by decide)
private theorem band42A_29 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22525 29475 725 1125 2263 := by decide +kernel
private theorem band42A_46 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22525 29475 1150 1475 1925 := by decide +kernel
private theorem band42A_60 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22675 29475 1500 1725 1693 := by decide +kernel
private theorem band42A_70 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22825 29475 1750 1900 1551 := by decide +kernel
private theorem band42A_77 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22950 29475 1925 2000 1461 := by decide +kernel
private theorem band42A_81 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23000 29475 2025 2050 1414 := by decide +kernel
private theorem band42A_83 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23050 29475 2075 2100 1391 := by decide +kernel
private theorem band42A_85 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23075 29475 2125 2125 1368 := by decide +kernel
private def bid42A_lower46_42 : Gain.Quote := {lower46_42 with k := 42}
private theorem bid42A_lower46_42_ok : Gain.Good bid42A_lower46_42 :=
  limit_quote lower46_42_ok (k:=42) (by decide)
private theorem band42A_86 :
    Gain.Rows40Harm.HarmBand bid42A_lower46_42 42 23100 29475 2150 2300 1357 := by decide +kernel
private def bid42A_lower48_44 : Gain.Quote := {lower48_44 with k := 42}
private theorem bid42A_lower48_44_ok : Gain.Good bid42A_lower48_44 :=
  limit_quote lower48_44_ok (k:=42) (by decide)
private theorem band42A_93 :
    Gain.Rows40Harm.HarmBand bid42A_lower48_44 42 23225 29475 2325 2450 1300 := by decide +kernel
private def bid42A_994 : Gain.Quote := {high994 with k := 42}
private theorem bid42A_994_ok : Gain.Good bid42A_994 :=
  limit_quote high994_ok (k:=42) (by decide)
private theorem band42A_99 :
    Gain.Rows40Harm.HarmBand bid42A_994 42 23325 29475 2475 2850 1300 := by decide +kernel
private def bid42A_550 : Gain.Quote := {high550 with k := 42}
private theorem bid42A_550_ok : Gain.Good bid42A_550 :=
  limit_quote high550_ok (k:=42) (by decide)
private theorem band42A_115 :
    Gain.Rows40Harm.HarmBand bid42A_550 42 23625 29475 2875 3025 1300 := by decide +kernel
private def bid42A_lower60_44 : Gain.Quote := {lower60_44 with k := 42}
private theorem bid42A_lower60_44_ok : Gain.Good bid42A_lower60_44 :=
  limit_quote lower60_44_ok (k:=42) (by decide)
private theorem band42A_122 :
    Gain.Rows60Rapid.Band bid42A_lower60_44 42 23775 29475 3050 3200 1429 := by decide +kernel
private theorem band42A_129 :
    Gain.Rows60Rapid.Band bid42A_lower60_44 42 23900 29475 3225 3300 1374 := by decide +kernel
private def bid42A_640 : Gain.Quote := {high640 with k := 42}
private theorem bid42A_640_ok : Gain.Good bid42A_640 :=
  limit_quote high640_ok (k:=42) (by decide)
private theorem band42A_133 :
    Gain.Rows60Rapid.Band bid42A_640 42 24000 29475 3325 3475 1345 := by decide +kernel
private theorem band42A_140 :
    Gain.Rows60Rapid.Band bid42A_640 42 24150 29475 3500 3600 1296 := by decide +kernel
private def bid42A_lower70_44 : Gain.Quote := {lower70_44 with k := 42}
private theorem bid42A_lower70_44_ok : Gain.Good bid42A_lower70_44 :=
  limit_quote lower70_44_ok (k:=42) (by decide)
private theorem band42A_145 :
    Gain.Rows60Rapid.Band bid42A_lower70_44 42 24250 29475 3625 3925 1263 := by decide +kernel

theorem range42A (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 42 ≤ k) (hK : k ≤ 42) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 157 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h45 : i-j ≤ 45
  · have hj' := cornerSplitJ (d:=29) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := cornerSplitJ (d:=46) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=60) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=70) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=77) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := cornerSplitJ (d:=81) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h84 : i-j ≤ 84
  · have hj' := cornerSplitJ (d:=83) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=85) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=86) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower46_42_ok band42A_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := cornerSplitJ (d:=93) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower48_44_ok band42A_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=99) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_994_ok band42A_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=115) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_550_ok band42A_115 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h128 : i-j ≤ 128
  · have hj' := cornerSplitJ (d:=122) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_lower60_44_ok band42A_122 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hj' := cornerSplitJ (d:=129) (t:=156) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_lower60_44_ok band42A_129 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h139 : i-j ≤ 139
  · have hj' := cornerSplitJ (d:=133) (t:=160) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_640_ok band42A_133 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h144 : i-j ≤ 144
  · have hj' := cornerSplitJ (d:=140) (t:=166) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_640_ok band42A_140 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=145) (t:=170) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid42A_lower70_44_ok band42A_145 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid42B_lower45_44 : Gain.Quote := {lower45_44 with k := 44}
private theorem bid42B_lower45_44_ok : Gain.Good bid42B_lower45_44 :=
  limit_quote lower45_44_ok (k:=44) (by decide)
private theorem band42B_29 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22525 29475 725 1125 2358 := by decide +kernel
private theorem band42B_46 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22550 29475 1150 1475 2017 := by decide +kernel
private theorem band42B_60 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22725 29475 1500 1775 1781 := by decide +kernel
private theorem band42B_72 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22900 29475 1800 1950 1609 := by decide +kernel
private theorem band42B_79 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23025 29475 1975 2075 1519 := by decide +kernel
private theorem band42B_84 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23100 29475 2100 2125 1460 := by decide +kernel
private theorem band42B_86 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23125 29475 2150 2150 1437 := by decide +kernel
private theorem band42B_87 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23150 29475 2175 2175 1426 := by decide +kernel
private def bid42B_lower47_50 : Gain.Quote := {lower47_50 with k := 44}
private theorem bid42B_lower47_50_ok : Gain.Good bid42B_lower47_50 :=
  limit_quote lower47_50_ok (k:=44) (by decide)
private theorem band42B_88 :
    Gain.Rows40Harm.HarmBand bid42B_lower47_50 43 23175 29475 2200 2225 1415 := by decide +kernel
private def bid42B_lower48_44 : Gain.Quote := {lower48_44 with k := 44}
private theorem bid42B_lower48_44_ok : Gain.Good bid42B_lower48_44 :=
  limit_quote lower48_44_ok (k:=44) (by decide)
private theorem band42B_90 :
    Gain.Rows40Harm.HarmBand bid42B_lower48_44 43 23200 29475 2250 2450 1400 := by decide +kernel
private def bid42B_983 : Gain.Quote := {high983 with k := 44}
private theorem bid42B_983_ok : Gain.Good bid42B_983 :=
  limit_quote high983_ok (k:=44) (by decide)
private theorem band42B_99 :
    Gain.Rows40Harm.HarmBand bid42B_983 43 23350 29475 2475 2650 1400 := by decide +kernel
private def bid42B_548 : Gain.Quote := {high548 with k := 44}
private theorem bid42B_548_ok : Gain.Good bid42B_548 :=
  limit_quote high548_ok (k:=44) (by decide)
private theorem band42B_107 :
    Gain.Rows40Harm.HarmBand bid42B_548 43 23500 29475 2675 2950 1400 := by decide +kernel
private def bid42B_550 : Gain.Quote := {high550 with k := 44}
private theorem bid42B_550_ok : Gain.Good bid42B_550 :=
  limit_quote high550_ok (k:=44) (by decide)
private theorem band42B_119 :
    Gain.Rows40Harm.HarmBand bid42B_550 43 23750 29475 2975 3000 1400 := by decide +kernel
private def bid42B_lower60_44 : Gain.Quote := {lower60_44 with k := 44}
private theorem bid42B_lower60_44_ok : Gain.Good bid42B_lower60_44 :=
  limit_quote lower60_44_ok (k:=44) (by decide)
private theorem band42B_121 :
    Gain.Rows60Rapid.Band bid42B_lower60_44 43 23775 29475 3025 3250 1492 := by decide +kernel
private def bid42B_640 : Gain.Quote := {high640 with k := 44}
private theorem bid42B_640_ok : Gain.Good bid42B_640 :=
  limit_quote high640_ok (k:=44) (by decide)
private theorem band42B_131 :
    Gain.Rows60Rapid.Band bid42B_640 43 23975 29475 3275 3500 1413 := by decide +kernel
private theorem band42B_141 :
    Gain.Rows60Rapid.Band bid42B_640 43 24200 29475 3525 3700 1341 := by decide +kernel
private def bid42B_lower70_44 : Gain.Quote := {lower70_44 with k := 44}
private theorem bid42B_lower70_44_ok : Gain.Good bid42B_lower70_44 :=
  limit_quote lower70_44_ok (k:=44) (by decide)
private theorem band42B_149 :
    Gain.Rows60Rapid.Band bid42B_lower70_44 43 24350 29475 3725 3900 1288 := by decide +kernel

theorem range42B (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 43 ≤ k) (hK : k ≤ 44) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 156 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h45 : i-j ≤ 45
  · have hj' := cornerSplitJ (d:=29) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := cornerSplitJ (d:=46) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=60) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=72) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := cornerSplitJ (d:=79) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=84) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=86) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=87) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h89 : i-j ≤ 89
  · have hj' := cornerSplitJ (d:=88) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower47_50_ok band42B_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := cornerSplitJ (d:=90) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower48_44_ok band42B_90 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=99) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_983_ok band42B_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=107) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_548_ok band42B_107 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=119) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_550_ok band42B_119 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h130 : i-j ≤ 130
  · have hj' := cornerSplitJ (d:=121) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_lower60_44_ok band42B_121 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=131) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_640_ok band42B_131 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=141) (t:=168) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_640_ok band42B_141 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=149) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid42B_lower70_44_ok band42B_149 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below42 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 42 := by
  by_contra! hk
  have hu := below45 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread42 hp hr hs hS hk hu hn
  rcases lt_or_ge k 43 with hx|hx
  · exact range42A hp hs hS hj hJ hg hk (by omega) hd hc hn
  exact range42B hp hs hS hj hJ hg hx (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.42 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 41 := by
      exact_mod_cast Nat.le_of_lt_succ (below42 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

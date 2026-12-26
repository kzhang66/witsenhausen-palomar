/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40HarmBand
public import WitsBenchmark.V14NewRapidRows40Upper48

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
private def bid45L_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid45L_lower44_49_ok : Gain.Good bid45L_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band45L_25 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22525 25475 625 1025 2585 := by decide +kernel
private theorem band45L_42 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22600 25475 1050 1400 2225 := by decide +kernel
private theorem band45L_57 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22775 25475 1425 1675 1957 := by decide +kernel
private theorem band45L_68 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22925 25475 1700 1900 1788 := by decide +kernel
private theorem band45L_77 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 23075 25475 1925 2025 1664 := by decide +kernel
private def bid45L_lower45_49 : Gain.Quote := {lower45_49 with k := 47}
private theorem bid45L_lower45_49_ok : Gain.Good bid45L_lower45_49 :=
  limit_quote lower45_49_ok (k:=47) (by decide)
private theorem band45L_82 :
    Gain.Rows40Harm.HarmBand bid45L_lower45_49 45 23150 25475 2050 2175 1601 := by decide +kernel
private def bid45L_lower47_50 : Gain.Quote := {lower47_50 with k := 47}
private theorem bid45L_lower47_50_ok : Gain.Good bid45L_lower47_50 :=
  limit_quote lower47_50_ok (k:=47) (by decide)
private theorem band45L_88 :
    Gain.Rows40Harm.HarmBand bid45L_lower47_50 45 23250 25475 2200 2425 1529 := by decide +kernel
private def bid45L_982 : Gain.Quote := {high982 with k := 47}
private theorem bid45L_982_ok : Gain.Good bid45L_982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band45L_98 :
    Gain.Rows40Harm.HarmBand bid45L_982 45 23425 25475 2450 2875 1421 := by decide +kernel
private def bid45L_550 : Gain.Quote := {high550 with k := 47}
private theorem bid45L_550_ok : Gain.Good bid45L_550 :=
  limit_quote high550_ok (k:=47) (by decide)
private theorem band45L_116 :
    Gain.Rows60Rapid.Band bid45L_550 45 23750 25475 2900 3025 1618 := by decide +kernel
private def bid45L_600 : Gain.Quote := {high600 with k := 47}
private theorem bid45L_600_ok : Gain.Good bid45L_600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band45L_122 :
    Gain.Rows60Rapid.Band bid45L_600 45 23875 25475 3050 3225 1566 := by decide +kernel
private def bid45L_640 : Gain.Quote := {high640 with k := 47}
private theorem bid45L_640_ok : Gain.Good bid45L_640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band45L_130 :
    Gain.Rows60Rapid.Band bid45L_640 45 24025 25475 3250 3750 1501 := by decide +kernel
private theorem band45L_151 :
    Gain.Rows60Rapid.Band bid45L_640 45 24450 25475 3775 3825 1349 := by decide +kernel

theorem range45L (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 153 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h41 : i-j ≤ 41
  · have hj' := cornerSplitJ (d:=25) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h56 : i-j ≤ 56
  · have hj' := cornerSplitJ (d:=42) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := cornerSplitJ (d:=57) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_57 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=68) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := cornerSplitJ (d:=77) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=82) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower45_49_ok band45L_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h97 : i-j ≤ 97
  · have hj' := cornerSplitJ (d:=88) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower47_50_ok band45L_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := cornerSplitJ (d:=98) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_982_ok band45L_98 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=116) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_550_ok band45L_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h129 : i-j ≤ 129
  · have hj' := cornerSplitJ (d:=122) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_600_ok band45L_122 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=130) (t:=161) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_640_ok band45L_130 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=151) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45L_640_ok band45L_151 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid45H_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid45H_lower44_49_ok : Gain.Good bid45H_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band45H_25 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23525 29475 625 1025 2585 := by decide +kernel
private theorem band45H_42 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23600 29475 1050 1375 2225 := by decide +kernel
private theorem band45H_56 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23775 29475 1400 1650 1974 := by decide +kernel
private theorem band45H_67 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23925 29475 1675 1850 1802 := by decide +kernel
private theorem band45H_75 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 24025 29475 1875 1950 1690 := by decide +kernel
private theorem band45H_79 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 24100 29475 1975 2000 1638 := by decide +kernel
private def bid45H_lower45_49 : Gain.Quote := {lower45_49 with k := 47}
private theorem bid45H_lower45_49_ok : Gain.Good bid45H_lower45_49 :=
  limit_quote lower45_49_ok (k:=47) (by decide)
private theorem band45H_81 :
    Gain.Rows40Harm.HarmBand bid45H_lower45_49 45 24125 29475 2025 2125 1613 := by decide +kernel
private def bid45H_lower47_50 : Gain.Quote := {lower47_50 with k := 47}
private theorem bid45H_lower47_50_ok : Gain.Good bid45H_lower47_50 :=
  limit_quote lower47_50_ok (k:=47) (by decide)
private theorem band45H_86 :
    Gain.Rows40Harm.HarmBand bid45H_lower47_50 45 24200 29475 2150 2350 1552 := by decide +kernel
private def bid45H_982 : Gain.Quote := {high982 with k := 47}
private theorem bid45H_982_ok : Gain.Good bid45H_982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band45H_95 :
    Gain.Rows40Harm.HarmBand bid45H_982 45 24375 29475 2375 2800 1452 := by decide +kernel
private def bid45H_550 : Gain.Quote := {high550 with k := 47}
private theorem bid45H_550_ok : Gain.Good bid45H_550 :=
  limit_quote high550_ok (k:=47) (by decide)
private theorem band45H_113 :
    Gain.Rows40Harm.HarmBand bid45H_550 45 24700 29475 2825 3000 1400 := by decide +kernel
private def bid45H_600 : Gain.Quote := {high600 with k := 47}
private theorem bid45H_600_ok : Gain.Good bid45H_600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band45H_121 :
    Gain.Rows60Rapid.Band bid45H_600 45 24850 29475 3025 3200 1574 := by decide +kernel
private def bid45H_640 : Gain.Quote := {high640 with k := 47}
private theorem bid45H_640_ok : Gain.Good bid45H_640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band45H_129 :
    Gain.Rows60Rapid.Band bid45H_640 45 25000 29475 3225 3750 1508 := by decide +kernel
private theorem band45H_151 :
    Gain.Rows60Rapid.Band bid45H_640 45 25450 29475 3775 3825 1349 := by decide +kernel

theorem range45H (hp : p.σ=5) (hs : 44 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 153 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h41 : i-j ≤ 41
  · have hj' := cornerSplitJ (d:=25) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h55 : i-j ≤ 55
  · have hj' := cornerSplitJ (d:=42) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := cornerSplitJ (d:=56) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := cornerSplitJ (d:=67) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=75) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=79) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=81) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower45_49_ok band45H_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := cornerSplitJ (d:=86) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower47_50_ok band45H_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h112 : i-j ≤ 112
  · have hj' := cornerSplitJ (d:=95) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_982_ok band45H_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=113) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_550_ok band45H_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h128 : i-j ≤ 128
  · have hj' := cornerSplitJ (d:=121) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45H_600_ok band45H_121 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=129) (t:=160) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45H_640_ok band45H_129 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=151) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45H_640_ok band45H_151 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below45 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 45 := by
  by_contra! hk
  have hu := below48 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread45L hp hr hs hS hk (by omega) hn
  rcases lt_or_ge s 44 with hx|hx
  · exact range45L hp hs hx hj hJ hg hk (by omega) hd hc hn
  exact range45H hp hx hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual45 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.45 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 44 := by
      exact_mod_cast Nat.le_of_lt_succ (below45 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

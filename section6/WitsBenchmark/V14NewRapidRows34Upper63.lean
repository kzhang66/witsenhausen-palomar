/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Spread800
public import WitsBenchmark.V14NewRapidRows34Bid1_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack Gain.Rows34Pack
private def bid68E_lower40_74 : Gain.Quote := {lower40_74 with k := 69}
private theorem bid68E_lower40_74_ok : Gain.Good bid68E_lower40_74 :=
  limit_quote lower40_74_ok (k:=69) (by decide)
private theorem band68E_16 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 21900 24275 400 550 3803 := by decide +kernel
private theorem band68E_23 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 21925 24275 575 725 3648 := by decide +kernel
private theorem band68E_30 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 21950 24275 750 875 3501 := by decide +kernel
private theorem band68E_36 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 22000 24275 900 1025 3380 := by decide +kernel
private theorem band68E_42 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 22050 24275 1050 1175 3264 := by decide +kernel
private theorem band68E_48 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 22075 24275 1200 1275 3153 := by decide +kernel
private theorem band68E_52 :
    Gain.Rows60Rapid.Band bid68E_lower40_74 68 22125 24275 1300 1375 3081 := by decide +kernel
private def bid68E_lower42_69 : Gain.Quote := {lower42_69 with k := 69}
private theorem bid68E_lower42_69_ok : Gain.Good bid68E_lower42_69 :=
  limit_quote lower42_69_ok (k:=69) (by decide)
private theorem band68E_56 :
    Gain.Rows60Rapid.Band bid68E_lower42_69 68 22150 24275 1400 2000 3012 := by decide +kernel
private def bid68E_high51 : Gain.Quote := {high51 with k := 69}
private theorem bid68E_high51_ok : Gain.Good bid68E_high51 :=
  limit_quote high51_ok (k:=69) (by decide)
private theorem band68E_81 :
    Gain.Rows60Rapid.Band bid68E_high51 68 22425 24275 2025 2600 2623 := by decide +kernel

theorem range68E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 800 ≤ spanGap i j)
    (hk : 68 ≤ k) (hK : k ≤ 69) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 16 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 104 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h22 : i-j ≤ 22
  · have hj' := Rows40.cornerSplitJ (d:=16) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_16 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h29 : i-j ≤ 29
  · have hj' := Rows40.cornerSplitJ (d:=23) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_23 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h35 : i-j ≤ 35
  · have hj' := Rows40.cornerSplitJ (d:=30) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_30 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h41 : i-j ≤ 41
  · have hj' := Rows40.cornerSplitJ (d:=36) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := Rows40.cornerSplitJ (d:=42) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h51 : i-j ≤ 51
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=52) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower40_74_ok band68E_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid68E_lower42_69_ok band68E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=81) (t:=157) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid68E_high51_ok band68E_81 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid65E_lower40_68 : Gain.Quote := {lower40_68 with k := 67}
private theorem bid65E_lower40_68_ok : Gain.Good bid65E_lower40_68 :=
  limit_quote lower40_68_ok (k:=67) (by decide)
private theorem band65E_16 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21800 24275 400 550 3743 := by decide +kernel
private theorem band65E_23 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21825 24275 575 700 3589 := by decide +kernel
private theorem band65E_29 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21850 24275 725 850 3462 := by decide +kernel
private theorem band65E_35 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21875 24275 875 975 3340 := by decide +kernel
private theorem band65E_40 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21925 24275 1000 1075 3243 := by decide +kernel
private theorem band65E_44 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21950 24275 1100 1175 3168 := by decide +kernel
private theorem band65E_48 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 21975 24275 1200 1250 3095 := by decide +kernel
private theorem band65E_51 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 22000 24275 1275 1325 3041 := by decide +kernel
private theorem band65E_54 :
    Gain.Rows60Rapid.Band bid65E_lower40_68 65 22025 24275 1350 1375 2989 := by decide +kernel
private def bid65E_lower42_69 : Gain.Quote := {lower42_69 with k := 67}
private theorem bid65E_lower42_69_ok : Gain.Good bid65E_lower42_69 :=
  limit_quote lower42_69_ok (k:=67) (by decide)
private theorem band65E_56 :
    Gain.Rows60Rapid.Band bid65E_lower42_69 65 22050 24275 1400 1750 2955 := by decide +kernel
private def bid65E_high451 : Gain.Quote := {high451 with k := 67}
private theorem bid65E_high451_ok : Gain.Good bid65E_high451 :=
  limit_quote high451_ok (k:=67) (by decide)
private theorem band65E_71 :
    Gain.Rows60Rapid.Band bid65E_high451 65 22225 24275 1775 2225 2714 := by decide +kernel
private def bid65E_high51 : Gain.Quote := {high51 with k := 67}
private theorem bid65E_high51_ok : Gain.Good bid65E_high51 :=
  limit_quote high51_ok (k:=67) (by decide)
private theorem band65E_90 :
    Gain.Rows60Rapid.Band bid65E_high51 65 22475 24275 2250 2725 2448 := by decide +kernel

theorem range65E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 800 ≤ spanGap i j)
    (hk : 65 ≤ k) (hK : k ≤ 67) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 16 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 109 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h22 : i-j ≤ 22
  · have hj' := Rows40.cornerSplitJ (d:=16) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_16 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h28 : i-j ≤ 28
  · have hj' := Rows40.cornerSplitJ (d:=23) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_23 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h34 : i-j ≤ 34
  · have hj' := Rows40.cornerSplitJ (d:=29) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h39 : i-j ≤ 39
  · have hj' := Rows40.cornerSplitJ (d:=35) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h43 : i-j ≤ 43
  · have hj' := Rows40.cornerSplitJ (d:=40) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_40 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := Rows40.cornerSplitJ (d:=44) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_44 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := Rows40.cornerSplitJ (d:=51) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=54) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower40_68_ok band65E_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_lower42_69_ok band65E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h89 : i-j ≤ 89
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65E_high451_ok band65E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=90) (t:=159) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid65E_high51_ok band65E_90 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid63E_brief40_64_40 : Gain.Quote := {brief40_64_40 with k := 64}
private theorem bid63E_brief40_64_40_ok : Gain.Good bid63E_brief40_64_40 :=
  limit_quote brief40_64_40_ok (k:=64) (by decide)
private theorem band63E_16 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21725 24275 400 575 3651 := by decide +kernel
private theorem band63E_24 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21750 24275 600 775 3476 := by decide +kernel
private theorem band63E_32 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21800 24275 800 950 3310 := by decide +kernel
private theorem band63E_39 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21825 24275 975 1100 3173 := by decide +kernel
private theorem band63E_45 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21875 24275 1125 1225 3061 := by decide +kernel
private theorem band63E_50 :
    Gain.Rows60Rapid.Band bid63E_brief40_64_40 63 21925 24275 1250 1325 2971 := by decide +kernel
private def bid63E_lower41_64 : Gain.Quote := {lower41_64 with k := 64}
private theorem bid63E_lower41_64_ok : Gain.Good bid63E_lower41_64 :=
  limit_quote lower41_64_ok (k:=64) (by decide)
private theorem band63E_54 :
    Gain.Rows60Rapid.Band bid63E_lower41_64 63 21950 24275 1350 1575 2902 := by decide +kernel
private def bid63E_lower42_69 : Gain.Quote := {lower42_69 with k := 64}
private theorem bid63E_lower42_69_ok : Gain.Good bid63E_lower42_69 :=
  limit_quote lower42_69_ok (k:=64) (by decide)
private theorem band63E_64 :
    Gain.Rows60Rapid.Band bid63E_lower42_69 63 22075 24275 1600 1800 2738 := by decide +kernel
private def bid63E_high451 : Gain.Quote := {high451 with k := 64}
private theorem bid63E_high451_ok : Gain.Good bid63E_high451 :=
  limit_quote high451_ok (k:=64) (by decide)
private theorem band63E_73 :
    Gain.Rows60Rapid.Band bid63E_high451 63 22175 24275 1825 2150 2601 := by decide +kernel
private def bid63E_high51 : Gain.Quote := {high51 with k := 64}
private theorem bid63E_high51_ok : Gain.Good bid63E_high51 :=
  limit_quote high51_ok (k:=64) (by decide)
private theorem band63E_87 :
    Gain.Rows60Rapid.Band bid63E_high51 63 22350 24275 2175 2825 2406 := by decide +kernel

theorem range63E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 800 ≤ spanGap i j)
    (hk : 63 ≤ k) (hK : k ≤ 64) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 16 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=65) (J:=182) (Z:=16) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 113 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h23 : i-j ≤ 23
  · have hj' := Rows40.cornerSplitJ (d:=16) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_16 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h31 : i-j ≤ 31
  · have hj' := Rows40.cornerSplitJ (d:=24) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_24 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h38 : i-j ≤ 38
  · have hj' := Rows40.cornerSplitJ (d:=32) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_32 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=39) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h49 : i-j ≤ 49
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := Rows40.cornerSplitJ (d:=50) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_brief40_64_40_ok band63E_50 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := Rows40.cornerSplitJ (d:=54) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_lower41_64_ok band63E_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=64) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_lower42_69_ok band63E_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid63E_high451_ok band63E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=87) (t:=154) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid63E_high51_ok band63E_87 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below63 : Below 34 63 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := Rows34.below70 34 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread800 hp hr hs hS hk hu hn
  by_cases h68 : 68 ≤ k
  · exact range68E hp hs hS hj hJ hg h68 (by omega) hd hc hn
  by_cases h65 : 65 ≤ k
  · exact range65E hp hs hS hj hJ hg h65 (by omega) hd hc hn
  exact range63E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual63 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.63 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (63:ℕ))
    below63 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34

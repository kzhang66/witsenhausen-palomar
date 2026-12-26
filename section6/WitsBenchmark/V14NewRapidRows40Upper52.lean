/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Bid6_T
public import WitsBenchmark.V14NewRapidRows40Spread52
public import WitsBenchmark.V14NewRapidRows40Upper56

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
theorem corner52J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 109 ≤ j) (hc : t ≤ 109 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid52_lower43_53 : Gain.Quote := {lower43_53 with k := 52}
private theorem bid52_lower43_53_ok : Gain.Good bid52_lower43_53 :=
  limit_quote lower43_53_ok (k:=52) (by decide)
private theorem band52_1 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22725 29475 25 325 3616 := by decide +kernel
private theorem band52_14 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22750 29475 350 650 3307 := by decide +kernel
private theorem band52_27 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22800 29475 675 925 3028 := by decide +kernel
private theorem band52_38 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22875 29475 950 1150 2812 := by decide +kernel
private theorem band52_47 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22975 29475 1175 1350 2651 := by decide +kernel
private theorem band52_55 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23050 29475 1375 1500 2517 := by decide +kernel
private theorem band52_61 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23125 29475 1525 1600 2422 := by decide +kernel
private theorem band52_65 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23175 29475 1625 1675 2362 := by decide +kernel
private theorem band52_68 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23200 29475 1700 1725 2318 := by decide +kernel
private theorem band52_70 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23250 29475 1750 1750 2289 := by decide +kernel
private theorem band52_71 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23250 29475 1775 1775 2275 := by decide +kernel
private def bid52_lower44_52 : Gain.Quote := {lower44_52 with k := 52}
private theorem bid52_lower44_52_ok : Gain.Good bid52_lower44_52 :=
  limit_quote lower44_52_ok (k:=52) (by decide)
private theorem band52_72 :
    Gain.Rows60Rapid.Band bid52_lower44_52 52 23275 29475 1800 1950 2261 := by decide +kernel
private theorem band52_79 :
    Gain.Rows60Rapid.Band bid52_lower44_52 52 23375 29475 1975 2050 2167 := by decide +kernel
private def bid52_980 : Gain.Quote := {high980 with k := 52}
private theorem bid52_980_ok : Gain.Good bid52_980 :=
  limit_quote high980_ok (k:=52) (by decide)
private theorem band52_83 :
    Gain.Rows60Rapid.Band bid52_980 52 23425 29475 2075 2375 2115 := by decide +kernel
private def bid52_981 : Gain.Quote := {high981 with k := 52}
private theorem bid52_981_ok : Gain.Good bid52_981 :=
  limit_quote high981_ok (k:=52) (by decide)
private theorem band52_96 :
    Gain.Rows60Rapid.Band bid52_981 52 23625 29475 2400 2725 1961 := by decide +kernel
private theorem band52_110 :
    Gain.Rows60Rapid.Band bid52_981 52 23875 29475 2750 2900 1813 := by decide +kernel
private def bid52_600 : Gain.Quote := {high600 with k := 52}
private theorem bid52_600_ok : Gain.Good bid52_600 :=
  limit_quote high600_ok (k:=52) (by decide)
private theorem band52_117 :
    Gain.Rows60Rapid.Band bid52_600 52 24000 29475 2925 3600 1745 := by decide +kernel

theorem range52 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 52 ≤ k) (hK : k ≤ 52) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 144 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h13 : i-j ≤ 13
  · have hj' := corner52J (d:=1) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h26 : i-j ≤ 26
  · have hj' := corner52J (d:=14) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_14 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h37 : i-j ≤ 37
  · have hj' := corner52J (d:=27) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_27 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h46 : i-j ≤ 46
  · have hj' := corner52J (d:=38) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_38 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h54 : i-j ≤ 54
  · have hj' := corner52J (d:=47) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_47 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h60 : i-j ≤ 60
  · have hj' := corner52J (d:=55) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := corner52J (d:=61) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner52J (d:=65) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := corner52J (d:=68) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := corner52J (d:=70) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h71 : i-j ≤ 71
  · have hj' := corner52J (d:=71) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := corner52J (d:=72) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower44_52_ok band52_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := corner52J (d:=79) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower44_52_ok band52_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := corner52J (d:=83) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_980_ok band52_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := corner52J (d:=96) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_981_ok band52_96 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := corner52J (d:=110) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_981_ok band52_110 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=117) (t:=160) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid52_600_ok band52_117 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid53_lower43_55 : Gain.Quote := {lower43_55 with k := 54}
private theorem bid53_lower43_55_ok : Gain.Good bid53_lower43_55 :=
  limit_quote lower43_55_ok (k:=54) (by decide)
private theorem band53_1 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22775 29475 25 300 3684 := by decide +kernel
private theorem band53_13 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22800 29475 325 600 3398 := by decide +kernel
private theorem band53_25 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22850 29475 625 875 3136 := by decide +kernel
private theorem band53_36 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22925 29475 900 1125 2916 := by decide +kernel
private theorem band53_46 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23000 29475 1150 1325 2733 := by decide +kernel
private theorem band53_54 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23075 29475 1350 1475 2597 := by decide +kernel
private theorem band53_60 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23150 29475 1500 1575 2501 := by decide +kernel
private theorem band53_64 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23200 29475 1600 1650 2439 := by decide +kernel
private theorem band53_67 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23225 29475 1675 1700 2394 := by decide +kernel
private theorem band53_69 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23275 29475 1725 1750 2365 := by decide +kernel
private def bid53_lower44_54 : Gain.Quote := {lower44_54 with k := 54}
private theorem bid53_lower44_54_ok : Gain.Good bid53_lower44_54 :=
  limit_quote lower44_54_ok (k:=54) (by decide)
private theorem band53_71 :
    Gain.Rows60Rapid.Band bid53_lower44_54 53 23300 29475 1775 1925 2337 := by decide +kernel
private theorem band53_78 :
    Gain.Rows60Rapid.Band bid53_lower44_54 53 23375 29475 1950 2025 2240 := by decide +kernel
private def bid53_980 : Gain.Quote := {high980 with k := 54}
private theorem bid53_980_ok : Gain.Good bid53_980 :=
  limit_quote high980_ok (k:=54) (by decide)
private theorem band53_82 :
    Gain.Rows60Rapid.Band bid53_980 53 23450 29475 2050 2425 2188 := by decide +kernel
private def bid53_981 : Gain.Quote := {high981 with k := 54}
private theorem bid53_981_ok : Gain.Good bid53_981 :=
  limit_quote high981_ok (k:=54) (by decide)
private theorem band53_98 :
    Gain.Rows60Rapid.Band bid53_981 53 23700 29475 2450 2800 1995 := by decide +kernel
private def bid53_50 : Gain.Quote := {high50 with k := 54}
private theorem bid53_50_ok : Gain.Good bid53_50 :=
  limit_quote high50_ok (k:=54) (by decide)
private theorem band53_113 :
    Gain.Rows60Rapid.Band bid53_50 53 23950 29475 2825 3000 1837 := by decide +kernel
private def bid53_600 : Gain.Quote := {high600 with k := 54}
private theorem bid53_600_ok : Gain.Good bid53_600 :=
  limit_quote high600_ok (k:=54) (by decide)
private theorem band53_121 :
    Gain.Rows60Rapid.Band bid53_600 53 24100 29475 3025 3550 1761 := by decide +kernel

theorem range53 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 53 ≤ k) (hK : k ≤ 54) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 142 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h12 : i-j ≤ 12
  · have hj' := corner52J (d:=1) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h24 : i-j ≤ 24
  · have hj' := corner52J (d:=13) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_13 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h35 : i-j ≤ 35
  · have hj' := corner52J (d:=25) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h45 : i-j ≤ 45
  · have hj' := corner52J (d:=36) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner52J (d:=46) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := corner52J (d:=54) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := corner52J (d:=60) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := corner52J (d:=64) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner52J (d:=67) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := corner52J (d:=69) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := corner52J (d:=71) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower44_54_ok band53_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := corner52J (d:=78) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower44_54_ok band53_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := corner52J (d:=82) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_980_ok band53_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := corner52J (d:=98) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_981_ok band53_98 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := corner52J (d:=113) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_50_ok band53_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=121) (t:=164) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid53_600_ok band53_121 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid55_lower43_55 : Gain.Quote := {lower43_55 with k := 55}
private theorem bid55_lower43_55_ok : Gain.Good bid55_lower43_55 :=
  limit_quote lower43_55_ok (k:=55) (by decide)
private theorem band55_1 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 22850 29475 25 475 3717 := by decide +kernel
private theorem band55_20 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 22900 29475 500 950 3275 := by decide +kernel
private theorem band55_39 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23025 29475 975 1375 2892 := by decide +kernel
private theorem band55_56 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23175 29475 1400 1675 2595 := by decide +kernel
private theorem band55_68 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23325 29475 1700 1900 2410 := by decide +kernel
private theorem band55_77 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23450 29475 1925 2050 2283 := by decide +kernel
private def bid55_980 : Gain.Quote := {high980 with k := 55}
private theorem bid55_980_ok : Gain.Good bid55_980 :=
  limit_quote high980_ok (k:=55) (by decide)
private theorem band55_83 :
    Gain.Rows60Rapid.Band bid55_980 55 23525 29475 2075 2600 2204 := by decide +kernel
private def bid55_50 : Gain.Quote := {high50 with k := 55}
private theorem bid55_50_ok : Gain.Good bid55_50 :=
  limit_quote high50_ok (k:=55) (by decide)
private theorem band55_105 :
    Gain.Rows60Rapid.Band bid55_50 55 23875 29475 2625 3075 1946 := by decide +kernel
private def bid55_600 : Gain.Quote := {high600 with k := 55}
private theorem bid55_600_ok : Gain.Good bid55_600 :=
  limit_quote high600_ok (k:=55) (by decide)
private theorem band55_124 :
    Gain.Rows60Rapid.Band bid55_600 55 24225 29475 3100 3500 1760 := by decide +kernel

theorem range55 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 55 ≤ k) (hK : k ≤ 55) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 140 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h19 : i-j ≤ 19
  · have hj' := corner52J (d:=1) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h38 : i-j ≤ 38
  · have hj' := corner52J (d:=20) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_20 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := corner52J (d:=39) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner52J (d:=56) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := corner52J (d:=68) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := corner52J (d:=77) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hj' := corner52J (d:=83) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_980_ok band55_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := corner52J (d:=105) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_50_ok band55_105 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=124) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid55_600_ok band55_124 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below52 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 52 := by
  by_contra! hk
  have hu := below56 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread52 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h55 : 55 ≤ k
  · exact range55 hp hs hS hj hJ hg h55 (by omega) hd hc hn
  by_cases h53 : 53 ≤ k
  · exact range53 hp hs hS hj hJ hg h53 (by omega) hd hc hn
  exact range52 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual52 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.52 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 51 := by
      exact_mod_cast Nat.le_of_lt_succ (below52 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

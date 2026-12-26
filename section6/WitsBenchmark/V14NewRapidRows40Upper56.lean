/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Bid4_T
public import WitsBenchmark.V14NewRapidRows40Spread56
public import WitsBenchmark.V14NewRapidRows40Upper60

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
theorem corner56J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 116 ≤ j) (hc : t ≤ 116 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid56_lower42_59 : Gain.Quote := {lower42_59 with k := 57}
private theorem bid56_lower42_59_ok : Gain.Good bid56_lower42_59 :=
  limit_quote lower42_59_ok (k:=57) (by decide)
private theorem band56_1 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 22900 29475 25 275 3783 := by decide +kernel
private theorem band56_12 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 22925 29475 300 550 3520 := by decide +kernel
private theorem band56_23 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 22950 29475 575 800 3277 := by decide +kernel
private theorem band56_33 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23025 29475 825 1025 3072 := by decide +kernel
private theorem band56_42 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23075 29475 1050 1200 2901 := by decide +kernel
private theorem band56_49 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23150 29475 1225 1325 2776 := by decide +kernel
private theorem band56_54 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23200 29475 1350 1425 2691 := by decide +kernel
private theorem band56_58 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23250 29475 1450 1500 2625 := by decide +kernel
private theorem band56_61 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23275 29475 1525 1550 2577 := by decide +kernel
private theorem band56_63 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23300 29475 1575 1600 2546 := by decide +kernel
private theorem band56_65 :
    Gain.Rows60Rapid.Band bid56_lower42_59 56 23325 29475 1625 1625 2516 := by decide +kernel
private def bid56_lower43_59 : Gain.Quote := {lower43_59 with k := 57}
private theorem bid56_lower43_59_ok : Gain.Good bid56_lower43_59 :=
  limit_quote lower43_59_ok (k:=57) (by decide)
private theorem band56_66 :
    Gain.Rows60Rapid.Band bid56_lower43_59 56 23350 29475 1650 1775 2501 := by decide +kernel
private theorem band56_72 :
    Gain.Rows60Rapid.Band bid56_lower43_59 56 23425 29475 1800 1875 2412 := by decide +kernel
private theorem band56_76 :
    Gain.Rows60Rapid.Band bid56_lower43_59 56 23475 29475 1900 1925 2356 := by decide +kernel
private theorem band56_78 :
    Gain.Rows60Rapid.Band bid56_lower43_59 56 23500 29475 1950 1975 2329 := by decide +kernel
private def bid56_980 : Gain.Quote := {high980 with k := 57}
private theorem bid56_980_ok : Gain.Good bid56_980 :=
  limit_quote high980_ok (k:=57) (by decide)
private theorem band56_80 :
    Gain.Rows60Rapid.Band bid56_980 56 23525 29475 2000 2625 2302 := by decide +kernel
private def bid56_50 : Gain.Quote := {high50 with k := 57}
private theorem bid56_50_ok : Gain.Good bid56_50 :=
  limit_quote high50_ok (k:=57) (by decide)
private theorem band56_106 :
    Gain.Rows60Rapid.Band bid56_50 56 23925 29475 2650 3150 1990 := by decide +kernel
private def bid56_600 : Gain.Quote := {high600 with k := 57}
private theorem bid56_600_ok : Gain.Good bid56_600 :=
  limit_quote high600_ok (k:=57) (by decide)
private theorem band56_127 :
    Gain.Rows60Rapid.Band bid56_600 56 24300 29475 3175 3450 1783 := by decide +kernel

theorem range56 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 116 ≤ j) (hJ : j ≤ 189) (hg : 840 ≤ spanGap i j)
    (hk : 56 ≤ k) (hK : k ≤ 57) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 138 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h11 : i-j ≤ 11
  · have hj' := corner56J (d:=1) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h22 : i-j ≤ 22
  · have hj' := corner56J (d:=12) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_12 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h32 : i-j ≤ 32
  · have hj' := corner56J (d:=23) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_23 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h41 : i-j ≤ 41
  · have hj' := corner56J (d:=33) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_33 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h48 : i-j ≤ 48
  · have hj' := corner56J (d:=42) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner56J (d:=49) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := corner56J (d:=54) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h60 : i-j ≤ 60
  · have hj' := corner56J (d:=58) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h62 : i-j ≤ 62
  · have hj' := corner56J (d:=61) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := corner56J (d:=63) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h65 : i-j ≤ 65
  · have hj' := corner56J (d:=65) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower42_59_ok band56_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h71 : i-j ≤ 71
  · have hj' := corner56J (d:=66) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower43_59_ok band56_66 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := corner56J (d:=72) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower43_59_ok band56_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := corner56J (d:=76) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower43_59_ok band56_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := corner56J (d:=78) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_lower43_59_ok band56_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := corner56J (d:=80) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_980_ok band56_80 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h126 : i-j ≤ 126
  · have hj' := corner56J (d:=106) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid56_50_ok band56_106 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner56J (d:=127) (t:=172) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid56_600_ok band56_127 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid58_lower42_59 : Gain.Quote := {lower42_59 with k := 59}
private theorem bid58_lower42_59_ok : Gain.Good bid58_lower42_59 :=
  limit_quote lower42_59_ok (k:=59) (by decide)
private theorem band58_1 :
    Gain.Rows60Rapid.Band bid58_lower42_59 58 23000 29475 25 425 3849 := by decide +kernel
private theorem band58_18 :
    Gain.Rows60Rapid.Band bid58_lower42_59 58 23025 29475 450 825 3450 := by decide +kernel
private theorem band58_34 :
    Gain.Rows60Rapid.Band bid58_lower42_59 58 23100 29475 850 1175 3116 := by decide +kernel
private theorem band58_48 :
    Gain.Rows60Rapid.Band bid58_lower42_59 58 23225 29475 1200 1475 2855 := by decide +kernel
private theorem band58_60 :
    Gain.Rows60Rapid.Band bid58_lower42_59 58 23350 29475 1500 1675 2654 := by decide +kernel
private def bid58_lower43_59 : Gain.Quote := {lower43_59 with k := 59}
private theorem bid58_lower43_59_ok : Gain.Good bid58_lower43_59 :=
  limit_quote lower43_59_ok (k:=59) (by decide)
private theorem band58_68 :
    Gain.Rows60Rapid.Band bid58_lower43_59 58 23425 29475 1700 1950 2530 := by decide +kernel
private theorem band58_79 :
    Gain.Rows60Rapid.Band bid58_lower43_59 58 23575 29475 1975 2125 2373 := by decide +kernel
private def bid58_500 : Gain.Quote := {high500 with k := 59}
private theorem bid58_500_ok : Gain.Good bid58_500 :=
  limit_quote high500_ok (k:=59) (by decide)
private theorem band58_86 :
    Gain.Rows60Rapid.Band bid58_500 58 23675 29475 2150 2950 2280 := by decide +kernel
private def bid58_600 : Gain.Quote := {high600 with k := 59}
private theorem bid58_600_ok : Gain.Good bid58_600 :=
  limit_quote high600_ok (k:=59) (by decide)
private theorem band58_119 :
    Gain.Rows60Rapid.Band bid58_600 58 24225 29475 2975 3375 1909 := by decide +kernel

theorem range58 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 116 ≤ j) (hJ : j ≤ 189) (hg : 840 ≤ spanGap i j)
    (hk : 58 ≤ k) (hK : k ≤ 59) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 135 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h17 : i-j ≤ 17
  · have hj' := corner56J (d:=1) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower42_59_ok band58_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h33 : i-j ≤ 33
  · have hj' := corner56J (d:=18) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower42_59_ok band58_18 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := corner56J (d:=34) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower42_59_ok band58_34 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := corner56J (d:=48) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower42_59_ok band58_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner56J (d:=60) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower42_59_ok band58_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := corner56J (d:=68) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower43_59_ok band58_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h85 : i-j ≤ 85
  · have hj' := corner56J (d:=79) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_lower43_59_ok band58_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := corner56J (d:=86) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid58_500_ok band58_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner56J (d:=119) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid58_600_ok band58_119 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below56 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 56 := by
  by_contra! hk
  have hu := below60 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread56 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h58 : 58 ≤ k
  · exact range58 hp hs hS hj hJ hg h58 (by omega) hd hc hn
  exact range56 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual56 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.56 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 55 := by
      exact_mod_cast Nat.le_of_lt_succ (below56 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

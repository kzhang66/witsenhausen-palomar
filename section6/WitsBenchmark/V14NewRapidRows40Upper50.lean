/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Bid7_T
public import WitsBenchmark.V14NewRapidRows40Bid8_T
public import WitsBenchmark.V14NewRapidRows40Upper52
public import WitsBenchmark.V14NewRapidRows40Spread50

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
theorem corner50J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 105 ≤ j) (hc : t ≤ 105 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid50_lower44_50 : Gain.Quote := {lower44_50 with k := 50}
private theorem bid50_lower44_50_ok : Gain.Good bid50_lower44_50 :=
  limit_quote lower44_50_ok (k:=50) (by decide)
private theorem band50_1 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22625 29475 25 375 3546 := by decide +kernel
private theorem band50_16 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22675 29475 400 750 3194 := by decide +kernel
private theorem band50_31 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22750 29475 775 1075 2879 := by decide +kernel
private theorem band50_44 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22850 29475 1100 1325 2637 := by decide +kernel
private theorem band50_54 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22950 29475 1350 1550 2468 := by decide +kernel
private theorem band50_63 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23075 29475 1575 1700 2328 := by decide +kernel
private theorem band50_69 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23150 29475 1725 1800 2241 := by decide +kernel
private theorem band50_73 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23200 29475 1825 1850 2186 := by decide +kernel
private theorem band50_75 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23225 29475 1875 1875 2159 := by decide +kernel
private theorem band50_76 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23250 29475 1900 1900 2145 := by decide +kernel
private def bid50_lower45_50 : Gain.Quote := {lower45_50 with k := 50}
private theorem bid50_lower45_50_ok : Gain.Good bid50_lower45_50 :=
  limit_quote lower45_50_ok (k:=50) (by decide)
private theorem band50_77 :
    Gain.Rows60Rapid.Band bid50_lower45_50 50 23250 29475 1925 2025 2132 := by decide +kernel
private def bid50_lower47_50 : Gain.Quote := {lower47_50 with k := 50}
private theorem bid50_lower47_50_ok : Gain.Good bid50_lower47_50 :=
  limit_quote lower47_50_ok (k:=50) (by decide)
private theorem band50_82 :
    Gain.Rows60Rapid.Band bid50_lower47_50 50 23325 29475 2050 2300 2068 := by decide +kernel
private def bid50_lower50_50 : Gain.Quote := {lower50_50 with k := 50}
private theorem bid50_lower50_50_ok : Gain.Good bid50_lower50_50 :=
  limit_quote lower50_50_ok (k:=50) (by decide)
private theorem band50_93 :
    Gain.Rows60Rapid.Band bid50_lower50_50 50 23500 29475 2325 2675 1936 := by decide +kernel
private theorem band50_108 :
    Gain.Rows60Rapid.Band bid50_lower50_50 50 23775 29475 2700 2875 1777 := by decide +kernel
private def bid50_600 : Gain.Quote := {high600 with k := 50}
private theorem bid50_600_ok : Gain.Good bid50_600 :=
  limit_quote high600_ok (k:=50) (by decide)
private theorem band50_116 :
    Gain.Rows60Rapid.Band bid50_600 50 23925 29475 2900 3625 1701 := by decide +kernel
private theorem band50_146 :
    Gain.Rows60Rapid.Band bid50_600 50 24500 29475 3650 3675 1457 := by decide +kernel

theorem range50 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 105 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 50 ≤ k) (hK : k ≤ 50) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 147 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h15 : i-j ≤ 15
  · have hj' := corner50J (d:=1) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h30 : i-j ≤ 30
  · have hj' := corner50J (d:=16) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_16 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h43 : i-j ≤ 43
  · have hj' := corner50J (d:=31) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner50J (d:=44) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_44 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h62 : i-j ≤ 62
  · have hj' := corner50J (d:=54) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner50J (d:=63) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hj' := corner50J (d:=69) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h74 : i-j ≤ 74
  · have hj' := corner50J (d:=73) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := corner50J (d:=75) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := corner50J (d:=76) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := corner50J (d:=77) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower45_50_ok band50_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := corner50J (d:=82) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower47_50_ok band50_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := corner50J (d:=93) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower50_50_ok band50_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := corner50J (d:=108) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower50_50_ok band50_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h145 : i-j ≤ 145
  · have hj' := corner50J (d:=116) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_600_ok band50_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner50J (d:=146) (t:=180) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid50_600_ok band50_146 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid51_lower44_51 : Gain.Quote := {lower44_51 with k := 51}
private theorem bid51_lower44_51_ok : Gain.Good bid51_lower44_51 :=
  limit_quote lower44_51_ok (k:=51) (by decide)
private theorem band51_1 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22675 29475 25 425 3581 := by decide +kernel
private theorem band51_18 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22725 29475 450 825 3184 := by decide +kernel
private theorem band51_34 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22800 29475 850 1175 2855 := by decide +kernel
private theorem band51_48 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22925 29475 1200 1475 2601 := by decide +kernel
private theorem band51_60 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23075 29475 1500 1700 2406 := by decide +kernel
private theorem band51_69 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23175 29475 1725 1825 2272 := by decide +kernel
private theorem band51_74 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23250 29475 1850 1925 2203 := by decide +kernel
private def bid51_lower45_51 : Gain.Quote := {lower45_51 with k := 51}
private theorem bid51_lower45_51_ok : Gain.Good bid51_lower45_51 :=
  limit_quote lower45_51_ok (k:=51) (by decide)
private theorem band51_78 :
    Gain.Rows60Rapid.Band bid51_lower45_51 51 23300 29475 1950 2100 2150 := by decide +kernel
private def bid51_980 : Gain.Quote := {high980 with k := 51}
private theorem bid51_980_ok : Gain.Good bid51_980 :=
  limit_quote high980_ok (k:=51) (by decide)
private theorem band51_85 :
    Gain.Rows60Rapid.Band bid51_980 51 23425 29475 2125 2325 2061 := by decide +kernel
private def bid51_981 : Gain.Quote := {high981 with k := 51}
private theorem bid51_981_ok : Gain.Good bid51_981 :=
  limit_quote high981_ok (k:=51) (by decide)
private theorem band51_94 :
    Gain.Rows60Rapid.Band bid51_981 51 23550 29475 2350 2625 1954 := by decide +kernel
private def bid51_50 : Gain.Quote := {high50 with k := 51}
private theorem bid51_50_ok : Gain.Good bid51_50 :=
  limit_quote high50_ok (k:=51) (by decide)
private theorem band51_106 :
    Gain.Rows60Rapid.Band bid51_50 51 23775 29475 2650 2775 1825 := by decide +kernel
private theorem band51_112 :
    Gain.Rows60Rapid.Band bid51_50 51 23875 29475 2800 2850 1766 := by decide +kernel
private def bid51_600 : Gain.Quote := {high600 with k := 51}
private theorem bid51_600_ok : Gain.Good bid51_600 :=
  limit_quote high600_ok (k:=51) (by decide)
private theorem band51_115 :
    Gain.Rows60Rapid.Band bid51_600 51 23925 29475 2875 3625 1737 := by decide +kernel

theorem range51 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 105 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 51 ≤ k) (hK : k ≤ 51) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 145 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h17 : i-j ≤ 17
  · have hj' := corner50J (d:=1) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h33 : i-j ≤ 33
  · have hj' := corner50J (d:=18) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_18 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := corner50J (d:=34) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_34 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := corner50J (d:=48) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner50J (d:=60) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := corner50J (d:=69) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := corner50J (d:=74) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := corner50J (d:=78) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower45_51_ok band51_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h93 : i-j ≤ 93
  · have hj' := corner50J (d:=85) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_980_ok band51_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := corner50J (d:=94) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_981_ok band51_94 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := corner50J (d:=106) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_50_ok band51_106 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := corner50J (d:=112) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_50_ok band51_112 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner50J (d:=115) (t:=157) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid51_600_ok band51_115 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below50 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 50 := by
  by_contra! hk
  have hu := below52 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread50 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h51 : 51 ≤ k
  · exact range51 hp hs hS hj hJ hg h51 (by omega) hd hc hn
  exact range50 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual50 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.50 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 49 := by
      exact_mod_cast Nat.le_of_lt_succ (below50 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

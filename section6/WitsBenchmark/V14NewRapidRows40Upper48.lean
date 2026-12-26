/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Bid9_T
public import WitsBenchmark.V14NewRapidRows40Upper50
public import WitsBenchmark.V14NewRapidRows40Spread45L
public import WitsBenchmark.V14NewRapidRows40Spread45H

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
theorem cornerSplitJ {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 101 ≤ j) (hc : t ≤ 101 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid48C_lower44_49 : Gain.Quote := {lower44_49 with k := 49}
private theorem bid48C_lower44_49_ok : Gain.Good bid48C_lower44_49 :=
  limit_quote lower44_49_ok (k:=49) (by decide)
private theorem band48C_25 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22625 25475 625 925 2966 := by decide +kernel
private theorem band48C_38 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22700 25175 950 1200 2711 := by decide +kernel
private theorem band48C_49 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22825 24825 1225 1425 2517 := by decide +kernel
private theorem band48C_58 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22925 24550 1450 1600 2372 := by decide +kernel
private theorem band48C_65 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23000 24325 1625 1725 2267 := by decide +kernel
private theorem band48C_70 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23075 24175 1750 1825 2195 := by decide +kernel
private theorem band48C_74 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23150 24050 1850 1875 2141 := by decide +kernel
private theorem band48C_76 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23175 24000 1900 1900 2114 := by decide +kernel
private theorem band48C_77 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23175 23950 1925 1925 2101 := by decide +kernel

theorem range48C (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hG : spanGap i j < 900) (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  unfold spanGap at hG
  have hLast : i-j ≤ 77 := by
    by_contra! hx
    have hj' := cornerSplitJ (d:=78) (t:=128) hk (by omega) hj (by decide) hd.le hn
    omega
  by_cases h37 : i-j ≤ 37
  · have hj' := cornerSplitJ (d:=25) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h48 : i-j ≤ 48
  · have hj' := cornerSplitJ (d:=38) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_38 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := cornerSplitJ (d:=49) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := cornerSplitJ (d:=58) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=65) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=70) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=76) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=77) (t:=127) hk (by omega) hj (by decide) hd.le hn
  have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_77 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid48D_lower45_49 : Gain.Quote := {lower45_49 with k := 49}
private theorem bid48D_lower45_49_ok : Gain.Good bid48D_lower45_49 :=
  limit_quote lower45_49_ok (k:=49) (by decide)
private theorem band48D_29 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22650 25475 725 1100 2885 := by decide +kernel
private theorem band48D_45 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22775 25475 1125 1400 2586 := by decide +kernel
private theorem band48D_57 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22900 25475 1425 1650 2387 := by decide +kernel
private theorem band48D_67 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23050 25475 1675 1825 2238 := by decide +kernel
private theorem band48D_74 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23150 25475 1850 1925 2141 := by decide +kernel
private theorem band48D_78 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23200 25475 1950 1975 2088 := by decide +kernel
private theorem band48D_80 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23225 25475 2000 2025 2063 := by decide +kernel
private def bid48D_lower46_49 : Gain.Quote := {lower46_49 with k := 49}
private theorem bid48D_lower46_49_ok : Gain.Good bid48D_lower46_49 :=
  limit_quote lower46_49_ok (k:=49) (by decide)
private theorem band48D_82 :
    Gain.Rows60Rapid.Band bid48D_lower46_49 48 23250 25475 2050 2150 2037 := by decide +kernel
private def bid48D_lower47_50 : Gain.Quote := {lower47_50 with k := 49}
private theorem bid48D_lower47_50_ok : Gain.Good bid48D_lower47_50 :=
  limit_quote lower47_50_ok (k:=49) (by decide)
private theorem band48D_87 :
    Gain.Rows60Rapid.Band bid48D_lower47_50 48 23350 25475 2175 2300 1976 := by decide +kernel
private def bid48D_982 : Gain.Quote := {high982 with k := 49}
private theorem bid48D_982_ok : Gain.Good bid48D_982 :=
  limit_quote high982_ok (k:=49) (by decide)
private theorem band48D_93 :
    Gain.Rows60Rapid.Band bid48D_982 48 23450 25475 2325 2650 1907 := by decide +kernel
private theorem band48D_107 :
    Gain.Rows60Rapid.Band bid48D_982 48 23675 25475 2675 2850 1759 := by decide +kernel
private theorem band48D_115 :
    Gain.Rows60Rapid.Band bid48D_982 48 23825 25475 2875 2950 1682 := by decide +kernel
private def bid48D_600 : Gain.Quote := {high600 with k := 49}
private theorem bid48D_600_ok : Gain.Good bid48D_600 :=
  limit_quote high600_ok (k:=49) (by decide)
private theorem band48D_119 :
    Gain.Rows60Rapid.Band bid48D_600 48 23900 25475 2975 3525 1646 := by decide +kernel
private theorem band48D_142 :
    Gain.Rows60Rapid.Band bid48D_600 48 24350 25475 3550 3725 1461 := by decide +kernel

theorem range48D (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := cornerSplitJ (d:=29) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h56 : i-j ≤ 56
  · have hj' := cornerSplitJ (d:=45) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := cornerSplitJ (d:=57) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_57 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=67) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=78) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := cornerSplitJ (d:=80) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_80 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=82) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower46_49_ok band48D_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=87) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower47_50_ok band48D_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=93) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=107) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_107 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=115) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_115 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h141 : i-j ≤ 141
  · have hj' := cornerSplitJ (d:=119) (t:=156) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_600_ok band48D_119 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=142) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48D_600_ok band48D_142 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid48E_lower45_49 : Gain.Quote := {lower45_49 with k := 49}
private theorem bid48E_lower45_49_ok : Gain.Good bid48E_lower45_49 :=
  limit_quote lower45_49_ok (k:=49) (by decide)
private theorem band48E_29 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23650 29475 725 1100 2885 := by decide +kernel
private theorem band48E_45 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23775 29475 1125 1425 2586 := by decide +kernel
private theorem band48E_58 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23925 29475 1450 1675 2372 := by decide +kernel
private theorem band48E_68 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24050 29475 1700 1825 2224 := by decide +kernel
private theorem band48E_74 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24150 29475 1850 1900 2141 := by decide +kernel
private theorem band48E_77 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24175 29475 1925 1950 2101 := by decide +kernel
private theorem band48E_79 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24225 29475 1975 2000 2075 := by decide +kernel
private def bid48E_lower46_49 : Gain.Quote := {lower46_49 with k := 49}
private theorem bid48E_lower46_49_ok : Gain.Good bid48E_lower46_49 :=
  limit_quote lower46_49_ok (k:=49) (by decide)
private theorem band48E_81 :
    Gain.Rows60Rapid.Band bid48E_lower46_49 48 24250 29475 2025 2125 2050 := by decide +kernel
private def bid48E_lower47_50 : Gain.Quote := {lower47_50 with k := 49}
private theorem bid48E_lower47_50_ok : Gain.Good bid48E_lower47_50 :=
  limit_quote lower47_50_ok (k:=49) (by decide)
private theorem band48E_86 :
    Gain.Rows60Rapid.Band bid48E_lower47_50 48 24325 29475 2150 2250 1988 := by decide +kernel
private def bid48E_981 : Gain.Quote := {high981 with k := 49}
private theorem bid48E_981_ok : Gain.Good bid48E_981 :=
  limit_quote high981_ok (k:=49) (by decide)
private theorem band48E_91 :
    Gain.Rows60Rapid.Band bid48E_981 48 24400 29475 2275 2375 1930 := by decide +kernel
private def bid48E_982 : Gain.Quote := {high982 with k := 49}
private theorem bid48E_982_ok : Gain.Good bid48E_982 :=
  limit_quote high982_ok (k:=49) (by decide)
private theorem band48E_96 :
    Gain.Rows60Rapid.Band bid48E_982 48 24500 29475 2400 2675 1874 := by decide +kernel
private theorem band48E_108 :
    Gain.Rows60Rapid.Band bid48E_982 48 24700 29475 2700 2825 1749 := by decide +kernel
private theorem band48E_114 :
    Gain.Rows60Rapid.Band bid48E_982 48 24800 29475 2850 2900 1692 := by decide +kernel
private def bid48E_600 : Gain.Quote := {high600 with k := 49}
private theorem bid48E_600_ok : Gain.Good bid48E_600 :=
  limit_quote high600_ok (k:=49) (by decide)
private theorem band48E_117 :
    Gain.Rows60Rapid.Band bid48E_600 48 24875 29475 2925 3500 1664 := by decide +kernel
private theorem band48E_141 :
    Gain.Rows60Rapid.Band bid48E_600 48 25350 29475 3525 3725 1468 := by decide +kernel

theorem range48E (hp : p.σ=5) (hs : 44 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := cornerSplitJ (d:=29) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := cornerSplitJ (d:=45) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := cornerSplitJ (d:=58) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=68) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=77) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=79) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=81) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower46_49_ok band48E_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h90 : i-j ≤ 90
  · have hj' := cornerSplitJ (d:=86) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower47_50_ok band48E_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=91) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_981_ok band48E_91 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=96) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_96 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := cornerSplitJ (d:=108) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := cornerSplitJ (d:=114) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_114 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=117) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_600_ok band48E_117 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=141) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48E_600_ok band48E_141 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below48 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  by_contra! hk
  have hu := below50 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  rcases lt_or_ge s 44 with hx|hx
  · obtain ⟨hj,hg⟩ := spread45L hp hr hs hS (by omega) hu hn
    rcases lt_or_ge (spanGap i j) 900 with hG|hG
    · exact range48C hp hs hx hj hJ hg hG hk (by omega) hd hc hn
    exact range48D hp hs hx hj hJ hG hk (by omega) hd hc hn
  obtain ⟨hj,hg⟩ := spread45H hp hr hx hS (by omega) hu hn
  exact range48E hp hx hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual48 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.48 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 47 := by
      exact_mod_cast Nat.le_of_lt_succ (below48 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

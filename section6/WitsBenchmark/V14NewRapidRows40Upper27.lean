/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper28
public import WitsBenchmark.V14NewRapidRows40Spread27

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
private def bid27Row40_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row40_lower49_27_ok : Gain.Good bid27Row40_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row40_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row40_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_79 := by decide +kernel
private theorem band27Row40_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_79 bid27Row40_lower49_27 27 22525 25225 88 := by decide +kernel
private def grid27Row40_89 : Gain.Early.Band := ⟨89,28,5644,2835,0⟩
private theorem grid27Row40_89_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_89 := by decide +kernel
private theorem band27Row40_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_89 bid27Row40_lower49_27 27 22525 25225 91 := by decide +kernel
private def grid27Row40_92 : Gain.Early.Band := ⟨92,28,5719,2798,0⟩
private theorem grid27Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_92 := by decide +kernel
private theorem band27Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_92 bid27Row40_lower49_27 27 22550 25225 92 := by decide +kernel
private theorem band27Row40_93 :
    Gain.Rows40LowerCost.Region bid27Row40_lower49_27 27 22575 25225 109 := by decide +kernel
private def bid27Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row40_lower51_29_ok : Gain.Good bid27Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row40_110 :
    Gain.Rows40LowCost.Region bid27Row40_lower51_29 27 22950 25225 112 := by decide +kernel
private def bid27Row40_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row40_lower52_27_ok : Gain.Good bid27Row40_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row40_113 :
    Gain.Rows40LowCost.Region bid27Row40_lower52_27 27 23025 25225 120 := by decide +kernel
private def bid27Row40_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row40_990_ok : Gain.Good bid27Row40_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row40_121 :
    Gain.Rows40LowCost.Region bid27Row40_990 27 23225 25225 125 := by decide +kernel
private def bid27Row40_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row40_589_ok : Gain.Good bid27Row40_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row40_126 :
    Gain.Rows40LowCost.Region bid27Row40_589 27 23325 25225 135 := by decide +kernel
private def bid27Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 27}
private theorem bid27Row40_lower60_30_ok : Gain.Good bid27Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=27) (by decide)
private theorem band27Row40_136 :
    Gain.Rows40LowCost.Region bid27Row40_lower60_30 27 23575 25225 137 := by decide +kernel
private def bid27Row40_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row40_639_ok : Gain.Good bid27Row40_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row40_138 :
    Gain.Rows40LowCost.Region bid27Row40_639 27 23625 25225 146 := by decide +kernel
private def bid27Row40_lower65_30 : Gain.Quote := {lower65_30 with k := 27}
private theorem bid27Row40_lower65_30_ok : Gain.Good bid27Row40_lower65_30 :=
  limit_quote lower65_30_ok (k:=27) (by decide)
private theorem band27Row40_147 :
    Gain.Rows40LowCost.Region bid27Row40_lower65_30 27 23825 25225 148 := by decide +kernel
private def bid27Row40_992 : Gain.Quote := {high992 with k := 27}
private theorem bid27Row40_992_ok : Gain.Good bid27Row40_992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27Row40_149 :
    Gain.Rows40LowCost.Region bid27Row40_992 27 23875 25225 163 := by decide +kernel
private def bid27Row40_709 : Gain.Quote := {high709 with k := 27}
private theorem bid27Row40_709_ok : Gain.Good bid27Row40_709 :=
  limit_quote high709_ok (k:=27) (by decide)
private theorem band27Row40_164 :
    Gain.Rows40LowCost.Region bid27Row40_709 27 24225 25225 165 := by decide +kernel
private def bid27Row40_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row40_993_ok : Gain.Good bid27Row40_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row40_166 :
    Gain.Rows40LowCost.Region bid27Row40_993 27 24275 25225 175 := by decide +kernel

theorem range27Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 43)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_79_ok bid27Row40_lower49_27_ok band27Row40_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_89_ok bid27Row40_lower49_27_ok band27Row40_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=92) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_92_ok bid27Row40_lower49_27_ok band27Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row40_lower49_27_ok band27Row40_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := cornerSplitJ (d:=110) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower51_29_ok band27Row40_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=113) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower52_27_ok band27Row40_113 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=121) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_990_ok band27Row40_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h135 : i-j ≤ 135
  · have hj' := cornerSplitJ (d:=126) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_589_ok band27Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := cornerSplitJ (d:=136) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower60_30_ok band27Row40_136 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=138) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_639_ok band27Row40_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=147) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower65_30_ok band27Row40_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h163 : i-j ≤ 163
  · have hj' := cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_992_ok band27Row40_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h165 : i-j ≤ 165
  · have hj' := cornerSplitJ (d:=164) (t:=169) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_709_ok band27Row40_164 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=166) (t:=171) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row40_993_ok band27Row40_166 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27Row43_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row43_lower49_27_ok : Gain.Good bid27Row43_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row43_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row43_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row43_79 := by decide +kernel
private theorem band27Row43_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row43_79 bid27Row43_lower49_27 27 23275 26725 90 := by decide +kernel
private def grid27Row43_91 : Gain.Early.Band := ⟨91,28,5693,2811,0⟩
private theorem grid27Row43_91_ok : Gain.Early.Rows40Advanced.Raised grid27Row43_91 := by decide +kernel
private theorem band27Row43_91 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row43_91 bid27Row43_lower49_27 27 23275 26725 92 := by decide +kernel
private theorem band27Row43_93 :
    Gain.Rows40LowerCost.Region bid27Row43_lower49_27 27 23325 26725 109 := by decide +kernel
private def bid27Row43_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row43_lower51_29_ok : Gain.Good bid27Row43_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row43_110 :
    Gain.Rows40LowCost.Region bid27Row43_lower51_29 27 23700 26725 113 := by decide +kernel
private def bid27Row43_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row43_lower52_27_ok : Gain.Good bid27Row43_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row43_114 :
    Gain.Rows40LowCost.Region bid27Row43_lower52_27 27 23800 26725 120 := by decide +kernel
private def bid27Row43_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row43_990_ok : Gain.Good bid27Row43_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row43_121 :
    Gain.Rows40LowCost.Region bid27Row43_990 27 23975 26725 126 := by decide +kernel
private def bid27Row43_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row43_589_ok : Gain.Good bid27Row43_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row43_127 :
    Gain.Rows40LowCost.Region bid27Row43_589 27 24100 26725 136 := by decide +kernel
private def bid27Row43_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row43_639_ok : Gain.Good bid27Row43_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row43_137 :
    Gain.Rows40LowCost.Region bid27Row43_639 27 24350 26725 148 := by decide +kernel
private def bid27Row43_992 : Gain.Quote := {high992 with k := 27}
private theorem bid27Row43_992_ok : Gain.Good bid27Row43_992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27Row43_149 :
    Gain.Rows40LowCost.Region bid27Row43_992 27 24625 26725 164 := by decide +kernel
private def bid27Row43_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row43_993_ok : Gain.Good bid27Row43_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row43_165 :
    Gain.Rows40LowCost.Region bid27Row43_993 27 25000 26725 175 := by decide +kernel

theorem range27Row43 (hp : p.σ=5) (hs : 43 ≤ s) (hS : s < 49)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h90 : i-j ≤ 90
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row43_79_ok bid27Row43_lower49_27_ok band27Row43_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=91) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row43_91_ok bid27Row43_lower49_27_ok band27Row43_91 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 91 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row43_lower49_27_ok band27Row43_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := cornerSplitJ (d:=110) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_lower51_29_ok band27Row43_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=114) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_lower52_27_ok band27Row43_114 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h126 : i-j ≤ 126
  · have hj' := cornerSplitJ (d:=121) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_990_ok band27Row43_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := cornerSplitJ (d:=127) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_589_ok band27Row43_127 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=137) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_639_ok band27Row43_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h164 : i-j ≤ 164
  · have hj' := cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_992_ok band27Row43_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=165) (t:=170) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row43_993_ok band27Row43_165 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27Row49_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row49_lower49_27_ok : Gain.Good bid27Row49_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row49_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row49_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row49_79 := by decide +kernel
private theorem band27Row49_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row49_79 bid27Row49_lower49_27 27 24775 29475 92 := by decide +kernel
private theorem band27Row49_93 :
    Gain.Rows40LowerCost.Region bid27Row49_lower49_27 27 24825 29475 111 := by decide +kernel
private def bid27Row49_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row49_lower51_29_ok : Gain.Good bid27Row49_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row49_112 :
    Gain.Rows40LowCost.Region bid27Row49_lower51_29 27 25250 29475 114 := by decide +kernel
private def bid27Row49_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row49_lower52_27_ok : Gain.Good bid27Row49_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row49_115 :
    Gain.Rows40LowCost.Region bid27Row49_lower52_27 27 25325 29475 121 := by decide +kernel
private def bid27Row49_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row49_990_ok : Gain.Good bid27Row49_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row49_122 :
    Gain.Rows40LowCost.Region bid27Row49_990 27 25475 29475 127 := by decide +kernel
private def bid27Row49_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row49_589_ok : Gain.Good bid27Row49_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row49_128 :
    Gain.Rows40LowCost.Region bid27Row49_589 27 25625 29475 139 := by decide +kernel
private def bid27Row49_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row49_639_ok : Gain.Good bid27Row49_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row49_140 :
    Gain.Rows40LowCost.Region bid27Row49_639 27 25900 29475 152 := by decide +kernel
private def bid27Row49_709 : Gain.Quote := {high709 with k := 27}
private theorem bid27Row49_709_ok : Gain.Good bid27Row49_709 :=
  limit_quote high709_ok (k:=27) (by decide)
private theorem band27Row49_153 :
    Gain.Rows40LowCost.Region bid27Row49_709 27 26225 29475 169 := by decide +kernel
private def bid27Row49_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row49_993_ok : Gain.Good bid27Row49_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row49_170 :
    Gain.Rows40LowCost.Region bid27Row49_993 27 26625 29475 175 := by decide +kernel

theorem range27Row49 (hp : p.σ=5) (hs : 49 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row49_79_ok bid27Row49_lower49_27_ok band27Row49_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row49_lower49_27_ok band27Row49_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=112) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_lower51_29_ok band27Row49_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=115) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_lower52_27_ok band27Row49_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := cornerSplitJ (d:=122) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_990_ok band27Row49_122 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h139 : i-j ≤ 139
  · have hj' := cornerSplitJ (d:=128) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_589_ok band27Row49_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h152 : i-j ≤ 152
  · have hj' := cornerSplitJ (d:=140) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_639_ok band27Row49_140 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hj' := cornerSplitJ (d:=153) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_709_ok band27Row49_153 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=170) (t:=175) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row49_993_ok band27Row49_170 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below27 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  have hu := below28 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread27 hp hr hs hS (by omega) (by omega) hn
  by_cases h43 : s < 43
  · exact range27Row40 hp (by omega) h43 hj hJ hg hk (by omega) hd hc hn
  by_cases h49 : s < 49
  · exact range27Row43 hp (by omega) h49 hj hJ hg hk (by omega) hd hc hn
  exact range27Row49 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual27 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 26 := by
      exact_mod_cast Nat.le_of_lt_succ (below27 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

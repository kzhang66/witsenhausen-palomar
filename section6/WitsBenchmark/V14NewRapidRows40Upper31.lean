/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper32
public import WitsBenchmark.V14NewRapidRows40Spread28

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
private def bid31Row40_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31Row40_lower48_31_ok : Gain.Good bid31Row40_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31Row40_73 : Gain.Early.Band := ⟨73,32,5185,3086,101⟩
private theorem grid31Row40_73_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_73 := by decide +kernel
private theorem band31Row40_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_73 bid31Row40_lower48_31 31 22525 25725 99 := by decide +kernel
private def grid31Row40_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31Row40_100_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_100 := by decide +kernel
private theorem band31Row40_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_100 bid31Row40_lower48_31 31 22900 25725 106 := by decide +kernel
private def bid31Row40_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31Row40_lower50_33_ok : Gain.Good bid31Row40_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31Row40_107 : Gain.Early.Band := ⟨107,32,6033,2653,0⟩
private theorem grid31Row40_107_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_107 := by decide +kernel
private theorem band31Row40_107 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_107 bid31Row40_lower50_33 31 23050 25725 110 := by decide +kernel
private def bid31Row40_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31Row40_lower52_33_ok : Gain.Good bid31Row40_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31Row40_111 : Gain.Early.Band := ⟨111,32,6133,2609,0⟩
private theorem grid31Row40_111_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_111 := by decide +kernel
private theorem band31Row40_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_111 bid31Row40_lower52_33 31 23150 25725 117 := by decide +kernel
private def bid31Row40_556 : Gain.Quote := {high556 with k := 31}
private theorem bid31Row40_556_ok : Gain.Good bid31Row40_556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31Row40_118 : Gain.Early.Band := ⟨118,32,6309,2537,0⟩
private theorem grid31Row40_118_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_118 := by decide +kernel
private theorem band31Row40_118 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_118 bid31Row40_556 31 23300 25725 125 := by decide +kernel
private def bid31Row40_596 : Gain.Quote := {high596 with k := 31}
private theorem bid31Row40_596_ok : Gain.Good bid31Row40_596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31Row40_126 : Gain.Early.Band := ⟨126,32,6508,2459,0⟩
private theorem grid31Row40_126_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_126 := by decide +kernel
private theorem band31Row40_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_126 bid31Row40_596 31 23475 25725 140 := by decide +kernel
private def bid31Row40_646 : Gain.Quote := {high646 with k := 31}
private theorem bid31Row40_646_ok : Gain.Good bid31Row40_646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31Row40_141 : Gain.Early.Band := ⟨141,32,6883,2325,0⟩
private theorem grid31Row40_141_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_141 := by decide +kernel
private theorem band31Row40_141 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_141 bid31Row40_646 31 23825 25725 157 := by decide +kernel
private def bid31Row40_733 : Gain.Quote := {high733 with k := 31}
private theorem bid31Row40_733_ok : Gain.Good bid31Row40_733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31Row40_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31Row40_158_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_158 := by decide +kernel
private theorem band31Row40_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_158 bid31Row40_733 31 24225 25725 170 := by decide +kernel

theorem range31Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=32) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 170 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_73_ok bid31Row40_lower48_31_ok band31Row40_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_100_ok bid31Row40_lower48_31_ok band31Row40_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=107) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_107_ok bid31Row40_lower50_33_ok band31Row40_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 107 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h117 : i-j ≤ 117
  · have hj' := cornerSplitJ (d:=111) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_111_ok bid31Row40_lower52_33_ok band31Row40_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=118) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_118_ok bid31Row40_556_ok band31Row40_118 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 118 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=126) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_126_ok bid31Row40_596_ok band31Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := cornerSplitJ (d:=141) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_141_ok bid31Row40_646_ok band31Row40_141 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 141 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_158_ok bid31Row40_733_ok band31Row40_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
private def bid31Row45_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31Row45_lower48_31_ok : Gain.Good bid31Row45_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31Row45_73 : Gain.Early.Band := ⟨73,32,5185,3086,101⟩
private theorem grid31Row45_73_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_73 := by decide +kernel
private theorem band31Row45_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_73 bid31Row45_lower48_31 31 23775 29475 99 := by decide +kernel
private def grid31Row45_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31Row45_100_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_100 := by decide +kernel
private theorem band31Row45_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_100 bid31Row45_lower48_31 31 24150 29475 105 := by decide +kernel
private def bid31Row45_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31Row45_lower50_33_ok : Gain.Good bid31Row45_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31Row45_106 : Gain.Early.Band := ⟨106,32,6006,2665,0⟩
private theorem grid31Row45_106_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_106 := by decide +kernel
private theorem band31Row45_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_106 bid31Row45_lower50_33 31 24275 29475 109 := by decide +kernel
private def bid31Row45_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31Row45_lower52_33_ok : Gain.Good bid31Row45_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31Row45_110 : Gain.Early.Band := ⟨110,32,6108,2620,0⟩
private theorem grid31Row45_110_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_110 := by decide +kernel
private theorem band31Row45_110 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_110 bid31Row45_lower52_33 31 24375 29475 116 := by decide +kernel
private def bid31Row45_556 : Gain.Quote := {high556 with k := 31}
private theorem bid31Row45_556_ok : Gain.Good bid31Row45_556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31Row45_117 : Gain.Early.Band := ⟨117,32,6285,2546,101⟩
private theorem grid31Row45_117_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_117 := by decide +kernel
private theorem band31Row45_117 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_117 bid31Row45_556 31 24525 29475 124 := by decide +kernel
private def bid31Row45_573 : Gain.Quote := {high573 with k := 31}
private theorem bid31Row45_573_ok : Gain.Good bid31Row45_573 :=
  limit_quote high573_ok (k:=31) (by decide)
private def grid31Row45_125 : Gain.Early.Band := ⟨125,32,6484,2468,0⟩
private theorem grid31Row45_125_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_125 := by decide +kernel
private theorem band31Row45_125 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_125 bid31Row45_573 31 24700 29475 131 := by decide +kernel
private def bid31Row45_596 : Gain.Quote := {high596 with k := 31}
private theorem bid31Row45_596_ok : Gain.Good bid31Row45_596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31Row45_132 : Gain.Early.Band := ⟨132,32,6657,2404,0⟩
private theorem grid31Row45_132_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_132 := by decide +kernel
private theorem band31Row45_132 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_132 bid31Row45_596 31 24850 29475 141 := by decide +kernel
private def bid31Row45_646 : Gain.Quote := {high646 with k := 31}
private theorem bid31Row45_646_ok : Gain.Good bid31Row45_646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31Row45_142 : Gain.Early.Band := ⟨142,32,6910,2316,101⟩
private theorem grid31Row45_142_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_142 := by decide +kernel
private theorem band31Row45_142 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_142 bid31Row45_646 31 25100 29475 157 := by decide +kernel
private def bid31Row45_733 : Gain.Quote := {high733 with k := 31}
private theorem bid31Row45_733_ok : Gain.Good bid31Row45_733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31Row45_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31Row45_158_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_158 := by decide +kernel
private theorem band31Row45_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_158 bid31Row45_733 31 25475 29475 170 := by decide +kernel

theorem range31Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=32) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 170 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_73_ok bid31Row45_lower48_31_ok band31Row45_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_100_ok bid31Row45_lower48_31_ok band31Row45_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=106) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_106_ok bid31Row45_lower50_33_ok band31Row45_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := cornerSplitJ (d:=110) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_110_ok bid31Row45_lower52_33_ok band31Row45_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 110 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h124 : i-j ≤ 124
  · have hj' := cornerSplitJ (d:=117) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_117_ok bid31Row45_556_ok band31Row45_117 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 117 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=125) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_125_ok bid31Row45_573_ok band31Row45_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 125 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h141 : i-j ≤ 141
  · have hj' := cornerSplitJ (d:=132) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_132_ok bid31Row45_596_ok band31Row45_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 132 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := cornerSplitJ (d:=142) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_142_ok bid31Row45_646_ok band31Row45_142 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 142 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_158_ok bid31Row45_733_ok band31Row45_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn

theorem below31 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 31 := by
  by_contra! hk
  have hu := below32 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range31Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range31Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual31 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.31 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 30 := by
      exact_mod_cast Nat.le_of_lt_succ (below31 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

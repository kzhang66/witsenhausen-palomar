/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper31
public import WitsBenchmark.V14NewRapidRows40Bid17_T
public import WitsBenchmark.V14NewRapidRows40Bid18_T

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
private def bid30Row40_lower48_30 : Gain.Quote := {lower48_30 with k := 30}
private theorem bid30Row40_lower48_30_ok : Gain.Good bid30Row40_lower48_30 :=
  limit_quote lower48_30_ok (k:=30) (by decide)
private def grid30Row40_73 : Gain.Early.Band := ⟨73,31,5200,3077,0⟩
private theorem grid30Row40_73_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_73 := by decide +kernel
private theorem band30Row40_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_73 bid30Row40_lower48_30 30 22525 25725 96 := by decide +kernel
private def grid30Row40_97 : Gain.Early.Band := ⟨97,31,5800,2759,0⟩
private theorem grid30Row40_97_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_97 := by decide +kernel
private theorem band30Row40_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_97 bid30Row40_lower48_30 30 22800 25725 102 := by decide +kernel
private def bid30Row40_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30Row40_lower49_30_ok : Gain.Good bid30Row40_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private def grid30Row40_103 : Gain.Early.Band := ⟨103,31,5946,2691,0⟩
private theorem grid30Row40_103_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_103 := by decide +kernel
private theorem band30Row40_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_103 bid30Row40_lower49_30 30 22925 25725 107 := by decide +kernel
private def bid30Row40_lower51_30 : Gain.Quote := {lower51_30 with k := 30}
private theorem bid30Row40_lower51_30_ok : Gain.Good bid30Row40_lower51_30 :=
  limit_quote lower51_30_ok (k:=30) (by decide)
private def grid30Row40_108 : Gain.Early.Band := ⟨108,31,6074,2635,0⟩
private theorem grid30Row40_108_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_108 := by decide +kernel
private theorem band30Row40_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_108 bid30Row40_lower51_30 30 23025 25725 115 := by decide +kernel
private def bid30Row40_991 : Gain.Quote := {high991 with k := 30}
private theorem bid30Row40_991_ok : Gain.Good bid30Row40_991 :=
  limit_quote high991_ok (k:=30) (by decide)
private def grid30Row40_116 : Gain.Early.Band := ⟨116,31,6275,2550,0⟩
private theorem grid30Row40_116_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_116 := by decide +kernel
private theorem band30Row40_116 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_116 bid30Row40_991 30 23225 25725 123 := by decide +kernel
private def grid30Row40_124 : Gain.Early.Band := ⟨124,31,6474,2472,0⟩
private theorem grid30Row40_124_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_124 := by decide +kernel
private theorem band30Row40_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_124 bid30Row40_991 30 23400 25725 125 := by decide +kernel
private def bid30Row40_596 : Gain.Quote := {high596 with k := 30}
private theorem bid30Row40_596_ok : Gain.Good bid30Row40_596 :=
  limit_quote high596_ok (k:=30) (by decide)
private def grid30Row40_126 : Gain.Early.Band := ⟨126,31,6525,2453,0⟩
private theorem grid30Row40_126_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_126 := by decide +kernel
private theorem band30Row40_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_126 bid30Row40_596 30 23450 25725 134 := by decide +kernel
private def bid30Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30Row40_lower60_30_ok : Gain.Good bid30Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private def grid30Row40_135 : Gain.Early.Band := ⟨135,31,6748,2372,0⟩
private theorem grid30Row40_135_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_135 := by decide +kernel
private theorem band30Row40_135 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_135 bid30Row40_lower60_30 30 23650 25725 146 := by decide +kernel
private def bid30Row40_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30Row40_lower65_30_ok : Gain.Good bid30Row40_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private def grid30Row40_147 : Gain.Early.Band := ⟨147,31,7047,2271,0⟩
private theorem grid30Row40_147_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_147 := by decide +kernel
private theorem band30Row40_147 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_147 bid30Row40_lower65_30 30 23925 25725 159 := by decide +kernel
private def bid30Row40_733 : Gain.Quote := {high733 with k := 30}
private theorem bid30Row40_733_ok : Gain.Good bid30Row40_733 :=
  limit_quote high733_ok (k:=30) (by decide)
private def grid30Row40_160 : Gain.Early.Band := ⟨160,31,7373,2171,0⟩
private theorem grid30Row40_160_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_160 := by decide +kernel
private theorem band30Row40_160 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_160 bid30Row40_733 30 24225 25725 172 := by decide +kernel

theorem range30Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=31) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 172 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_73_ok bid30Row40_lower48_30_ok band30Row40_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=97) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_97_ok bid30Row40_lower48_30_ok band30Row40_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=103) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_103_ok bid30Row40_lower49_30_ok band30Row40_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := cornerSplitJ (d:=108) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_108_ok bid30Row40_lower51_30_ok band30Row40_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=116) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_116_ok bid30Row40_991_ok band30Row40_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 116 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=124) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_124_ok bid30Row40_991_ok band30Row40_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h134 : i-j ≤ 134
  · have hj' := cornerSplitJ (d:=126) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_126_ok bid30Row40_596_ok band30Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=135) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_135_ok bid30Row40_lower60_30_ok band30Row40_135 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 135 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h159 : i-j ≤ 159
  · have hj' := cornerSplitJ (d:=147) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_147_ok bid30Row40_lower65_30_ok band30Row40_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 147 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  have hj' := cornerSplitJ (d:=160) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_160_ok bid30Row40_733_ok band30Row40_160 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 160 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
private def bid30Row45_lower48_30 : Gain.Quote := {lower48_30 with k := 30}
private theorem bid30Row45_lower48_30_ok : Gain.Good bid30Row45_lower48_30 :=
  limit_quote lower48_30_ok (k:=30) (by decide)
private def grid30Row45_73 : Gain.Early.Band := ⟨73,31,5200,3077,0⟩
private theorem grid30Row45_73_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_73 := by decide +kernel
private theorem band30Row45_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_73 bid30Row45_lower48_30 30 23775 29475 96 := by decide +kernel
private def grid30Row45_97 : Gain.Early.Band := ⟨97,31,5800,2759,0⟩
private theorem grid30Row45_97_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_97 := by decide +kernel
private theorem band30Row45_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_97 bid30Row45_lower48_30 30 24050 29475 102 := by decide +kernel
private def bid30Row45_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30Row45_lower49_30_ok : Gain.Good bid30Row45_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private def grid30Row45_103 : Gain.Early.Band := ⟨103,31,5946,2691,0⟩
private theorem grid30Row45_103_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_103 := by decide +kernel
private theorem band30Row45_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_103 bid30Row45_lower49_30 30 24175 29475 106 := by decide +kernel
private def grid30Row45_107 : Gain.Early.Band := ⟨107,31,6050,2645,0⟩
private theorem grid30Row45_107_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_107 := by decide +kernel
private theorem band30Row45_107 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_107 bid30Row45_lower49_30 30 24275 29475 107 := by decide +kernel
private def bid30Row45_lower51_30 : Gain.Quote := {lower51_30 with k := 30}
private theorem bid30Row45_lower51_30_ok : Gain.Good bid30Row45_lower51_30 :=
  limit_quote lower51_30_ok (k:=30) (by decide)
private def grid30Row45_108 : Gain.Early.Band := ⟨108,31,6074,2635,0⟩
private theorem grid30Row45_108_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_108 := by decide +kernel
private theorem band30Row45_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_108 bid30Row45_lower51_30 30 24275 29475 114 := by decide +kernel
private def bid30Row45_991 : Gain.Quote := {high991 with k := 30}
private theorem bid30Row45_991_ok : Gain.Good bid30Row45_991 :=
  limit_quote high991_ok (k:=30) (by decide)
private def grid30Row45_115 : Gain.Early.Band := ⟨115,31,6250,2560,0⟩
private theorem grid30Row45_115_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_115 := by decide +kernel
private theorem band30Row45_115 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_115 bid30Row45_991 30 24450 29475 123 := by decide +kernel
private def grid30Row45_124 : Gain.Early.Band := ⟨124,31,6474,2472,0⟩
private theorem grid30Row45_124_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_124 := by decide +kernel
private theorem band30Row45_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_124 bid30Row45_991 30 24650 29475 125 := by decide +kernel
private def bid30Row45_596 : Gain.Quote := {high596 with k := 30}
private theorem bid30Row45_596_ok : Gain.Good bid30Row45_596 :=
  limit_quote high596_ok (k:=30) (by decide)
private def grid30Row45_126 : Gain.Early.Band := ⟨126,31,6525,2453,0⟩
private theorem grid30Row45_126_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_126 := by decide +kernel
private theorem band30Row45_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_126 bid30Row45_596 30 24700 29475 134 := by decide +kernel
private def bid30Row45_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30Row45_lower60_30_ok : Gain.Good bid30Row45_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private def grid30Row45_135 : Gain.Early.Band := ⟨135,31,6748,2372,0⟩
private theorem grid30Row45_135_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_135 := by decide +kernel
private theorem band30Row45_135 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_135 bid30Row45_lower60_30 30 24900 29475 146 := by decide +kernel
private def bid30Row45_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30Row45_lower65_30_ok : Gain.Good bid30Row45_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private def grid30Row45_147 : Gain.Early.Band := ⟨147,31,7047,2271,0⟩
private theorem grid30Row45_147_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_147 := by decide +kernel
private theorem band30Row45_147 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_147 bid30Row45_lower65_30 30 25175 29475 159 := by decide +kernel
private def bid30Row45_733 : Gain.Quote := {high733 with k := 30}
private theorem bid30Row45_733_ok : Gain.Good bid30Row45_733 :=
  limit_quote high733_ok (k:=30) (by decide)
private def grid30Row45_160 : Gain.Early.Band := ⟨160,31,7373,2171,0⟩
private theorem grid30Row45_160_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_160 := by decide +kernel
private theorem band30Row45_160 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_160 bid30Row45_733 30 25475 29475 172 := by decide +kernel

theorem range30Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=31) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 172 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_73_ok bid30Row45_lower48_30_ok band30Row45_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=97) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_97_ok bid30Row45_lower48_30_ok band30Row45_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=103) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_103_ok bid30Row45_lower49_30_ok band30Row45_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=107) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_107_ok bid30Row45_lower49_30_ok band30Row45_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 107 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=108) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_108_ok bid30Row45_lower51_30_ok band30Row45_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=115) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_115_ok bid30Row45_991_ok band30Row45_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 115 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=124) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_124_ok bid30Row45_991_ok band30Row45_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h134 : i-j ≤ 134
  · have hj' := cornerSplitJ (d:=126) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_126_ok bid30Row45_596_ok band30Row45_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=135) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_135_ok bid30Row45_lower60_30_ok band30Row45_135 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 135 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h159 : i-j ≤ 159
  · have hj' := cornerSplitJ (d:=147) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_147_ok bid30Row45_lower65_30_ok band30Row45_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 147 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  have hj' := cornerSplitJ (d:=160) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_160_ok bid30Row45_733_ok band30Row45_160 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 160 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn

theorem below30 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 30 := by
  by_contra! hk
  have hu := below31 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range30Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range30Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual30 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.30 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 29 := by
      exact_mod_cast Nat.le_of_lt_succ (below30 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

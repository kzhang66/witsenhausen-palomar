/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper41
public import WitsBenchmark.V14NewRapidRows40Spread36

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
private def bid36F_lower46_42 : Gain.Quote := {lower46_42 with k := 36}
private theorem bid36F_lower46_42_ok : Gain.Good bid36F_lower46_42 :=
  limit_quote lower46_42_ok (k:=36) (by decide)
private def grid36F_62 : Gain.Early.Band := ⟨62,37,4000,4000,25120101⟩
private theorem grid36F_62_ok : Gain.Early.Rows40Advanced.Raised grid36F_62 := by decide +kernel
private theorem band36F_62 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_62 bid36F_lower46_42 36 22525 29475 71 := by decide +kernel
private def grid36F_72 : Gain.Early.Band := ⟨72,37,4398,3639,1299229⟩
private theorem grid36F_72_ok : Gain.Early.Rows40Advanced.Raised grid36F_72 := by decide +kernel
private theorem band36F_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_72 bid36F_lower46_42 36 22575 29475 87 := by decide +kernel
private def grid36F_88 : Gain.Early.Band := ⟨88,37,5485,2918,2000101⟩
private theorem grid36F_88_ok : Gain.Early.Rows40Advanced.Raised grid36F_88 := by decide +kernel
private theorem band36F_88 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_88 bid36F_lower46_42 36 22875 29475 94 := by decide +kernel
private def grid36F_95 : Gain.Early.Band := ⟨95,37,5658,2828,1932396⟩
private theorem grid36F_95_ok : Gain.Early.Rows40Advanced.Raised grid36F_95 := by decide +kernel
private theorem band36F_95 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_95 bid36F_lower46_42 36 23000 29475 96 := by decide +kernel
private def bid36F_lower48_44 : Gain.Quote := {lower48_44 with k := 36}
private theorem bid36F_lower48_44_ok : Gain.Good bid36F_lower48_44 :=
  limit_quote lower48_44_ok (k:=36) (by decide)
private def grid36F_97 : Gain.Early.Band := ⟨97,37,5709,2803,1918541⟩
private theorem grid36F_97_ok : Gain.Early.Rows40Advanced.Raised grid36F_97 := by decide +kernel
private theorem band36F_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_97 bid36F_lower48_44 36 23050 29475 99 := by decide +kernel
private def grid36F_100 : Gain.Early.Band := ⟨100,37,5782,2768,1896280⟩
private theorem grid36F_100_ok : Gain.Early.Rows40Advanced.Raised grid36F_100 := by decide +kernel
private theorem band36F_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_100 bid36F_lower48_44 36 23100 29475 100 := by decide +kernel
private def bid36F_983 : Gain.Quote := {high983 with k := 36}
private theorem bid36F_983_ok : Gain.Good bid36F_983 :=
  limit_quote high983_ok (k:=36) (by decide)
private def grid36F_101 : Gain.Early.Band := ⟨101,37,5809,2755,1892585⟩
private theorem grid36F_101_ok : Gain.Early.Rows40Advanced.Raised grid36F_101 := by decide +kernel
private theorem band36F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_101 bid36F_983 36 23125 29475 108 := by decide +kernel
private def bid36F_995 : Gain.Quote := {high995 with k := 36}
private theorem bid36F_995_ok : Gain.Good bid36F_995 :=
  limit_quote high995_ok (k:=36) (by decide)
private def grid36F_109 : Gain.Early.Band := ⟨109,37,6006,2665,1846097⟩
private theorem grid36F_109_ok : Gain.Early.Rows40Advanced.Raised grid36F_109 := by decide +kernel
private theorem band36F_109 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_109 bid36F_995 36 23300 29475 133 := by decide +kernel
private def bid36F_646 : Gain.Quote := {high646 with k := 36}
private theorem bid36F_646_ok : Gain.Good bid36F_646 :=
  limit_quote high646_ok (k:=36) (by decide)
private def grid36F_134 : Gain.Early.Band := ⟨134,37,6632,2413,1772716⟩
private theorem grid36F_134_ok : Gain.Early.Rows40Advanced.Raised grid36F_134 := by decide +kernel
private theorem band36F_134 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_134 bid36F_646 36 23825 29475 164 := by decide +kernel

theorem range36F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 36 ≤ k) (hK : k ≤ 36) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 62 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=37) (J:=154) (Z:=62) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 164 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=62) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_62_ok bid36F_lower46_42_ok band36F_62 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 62 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=72) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_72_ok bid36F_lower46_42_ok band36F_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h94 : i-j ≤ 94
  · have hj' := cornerSplitJ (d:=88) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_88_ok bid36F_lower46_42_ok band36F_88 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 88 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=95) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_95_ok bid36F_lower46_42_ok band36F_95 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 95 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=97) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_97_ok bid36F_lower48_44_ok band36F_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=100) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_100_ok bid36F_lower48_44_ok band36F_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := cornerSplitJ (d:=101) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_101_ok bid36F_983_ok band36F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h133 : i-j ≤ 133
  · have hj' := cornerSplitJ (d:=109) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_109_ok bid36F_995_ok band36F_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 109 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  have hj' := cornerSplitJ (d:=134) (t:=153) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_134_ok bid36F_646_ok band36F_134 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 134 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
private def bid37F_lower46_42 : Gain.Quote := {lower46_42 with k := 38}
private theorem bid37F_lower46_42_ok : Gain.Good bid37F_lower46_42 :=
  limit_quote lower46_42_ok (k:=38) (by decide)
private def grid37F_61 : Gain.Early.Band := ⟨61,39,4000,4000,49000101⟩
private theorem grid37F_61_ok : Gain.Early.Rows40Advanced.Raised grid37F_61 := by decide +kernel
private theorem band37F_61 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_61 bid37F_lower46_42 37 22525 29475 63 := by decide +kernel
private def grid37F_64 : Gain.Early.Band := ⟨64,39,4000,4000,37360101⟩
private theorem grid37F_64_ok : Gain.Early.Rows40Advanced.Raised grid37F_64 := by decide +kernel
private theorem band37F_64 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_64 bid37F_lower46_42 37 22525 29475 68 := by decide +kernel
private def grid37F_69 : Gain.Early.Band := ⟨69,39,4000,4000,17960101⟩
private theorem grid37F_69_ok : Gain.Early.Rows40Advanced.Raised grid37F_69 := by decide +kernel
private theorem band37F_69 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_69 bid37F_lower46_42 37 22575 29475 79 := by decide +kernel
private def grid37F_80 : Gain.Early.Band := ⟨80,39,4880,3279,8399781⟩
private theorem grid37F_80_ok : Gain.Early.Rows40Advanced.Raised grid37F_80 := by decide +kernel
private theorem band37F_80 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_80 bid37F_lower46_42 37 22775 29475 91 := by decide +kernel
private def grid37F_92 : Gain.Early.Band := ⟨92,39,5560,2878,8592148⟩
private theorem grid37F_92_ok : Gain.Early.Rows40Advanced.Raised grid37F_92 := by decide +kernel
private theorem band37F_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_92 bid37F_lower46_42 37 23000 29475 96 := by decide +kernel
private def bid37F_lower48_44 : Gain.Quote := {lower48_44 with k := 38}
private theorem bid37F_lower48_44_ok : Gain.Good bid37F_lower48_44 :=
  limit_quote lower48_44_ok (k:=38) (by decide)
private def grid37F_97 : Gain.Early.Band := ⟨97,39,5688,2813,8126483⟩
private theorem grid37F_97_ok : Gain.Early.Rows40Advanced.Raised grid37F_97 := by decide +kernel
private theorem band37F_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_97 bid37F_lower48_44 37 23100 29475 100 := by decide +kernel
private def bid37F_983 : Gain.Quote := {high983 with k := 38}
private theorem bid37F_983_ok : Gain.Good bid37F_983 :=
  limit_quote high983_ok (k:=38) (by decide)
private def grid37F_101 : Gain.Early.Band := ⟨101,39,5787,2765,7790356⟩
private theorem grid37F_101_ok : Gain.Early.Rows40Advanced.Raised grid37F_101 := by decide +kernel
private theorem band37F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_101 bid37F_983 37 23175 29475 109 := by decide +kernel
private def bid37F_541 : Gain.Quote := {high541 with k := 38}
private theorem bid37F_541_ok : Gain.Good bid37F_541 :=
  limit_quote high541_ok (k:=38) (by decide)
private def grid37F_110 : Gain.Early.Band := ⟨110,39,6011,2662,7161325⟩
private theorem grid37F_110_ok : Gain.Early.Rows40Advanced.Raised grid37F_110 := by decide +kernel
private theorem band37F_110 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_110 bid37F_541 37 23350 29475 137 := by decide +kernel
private def bid37F_650 : Gain.Quote := {high650 with k := 38}
private theorem bid37F_650_ok : Gain.Good bid37F_650 :=
  limit_quote high650_ok (k:=38) (by decide)
private def grid37F_138 : Gain.Early.Band := ⟨138,39,6709,2385,5908429⟩
private theorem grid37F_138_ok : Gain.Early.Rows40Advanced.Raised grid37F_138 := by decide +kernel
private theorem band37F_138 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_138 bid37F_650 37 23950 29475 163 := by decide +kernel

theorem range37F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 37 ≤ k) (hK : k ≤ 38) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 61 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=39) (J:=156) (Z:=61) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 163 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h63 : i-j ≤ 63
  · have hj' := cornerSplitJ (d:=61) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_61_ok bid37F_lower46_42_ok band37F_61 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 61 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := cornerSplitJ (d:=64) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_64_ok bid37F_lower46_42_ok band37F_64 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 64 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=69) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_69_ok bid37F_lower46_42_ok band37F_69 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 69 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=80) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_80_ok bid37F_lower46_42_ok band37F_80 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 80 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=92) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_92_ok bid37F_lower46_42_ok band37F_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=97) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_97_ok bid37F_lower48_44_ok band37F_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=101) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_101_ok bid37F_983_ok band37F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := cornerSplitJ (d:=110) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_110_ok bid37F_541_ok band37F_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 110 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  have hj' := cornerSplitJ (d:=138) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_138_ok bid37F_650_ok band37F_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 138 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
private def bid39F_lower46_42 : Gain.Quote := {lower46_42 with k := 40}
private theorem bid39F_lower46_42_ok : Gain.Good bid39F_lower46_42 :=
  limit_quote lower46_42_ok (k:=40) (by decide)
private theorem band39F_59 :
    Gain.Rows40Harm.HarmBand bid39F_lower46_42 39 22525 29475 1475 1625 1617 := by decide +kernel
private def grid39F_66 : Gain.Early.Band := ⟨66,41,4000,4000,49600101⟩
private theorem grid39F_66_ok : Gain.Early.Rows40Advanced.Raised grid39F_66 := by decide +kernel
private theorem band39F_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_66 bid39F_lower46_42 39 22625 29475 71 := by decide +kernel
private def grid39F_72 : Gain.Early.Band := ⟨72,41,4000,4000,26320101⟩
private theorem grid39F_72_ok : Gain.Early.Rows40Advanced.Raised grid39F_72 := by decide +kernel
private theorem band39F_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_72 bid39F_lower46_42 39 22725 29475 83 := by decide +kernel
private def grid39F_84 : Gain.Early.Band := ⟨84,41,5231,3059,28467452⟩
private theorem grid39F_84_ok : Gain.Early.Rows40Advanced.Raised grid39F_84 := by decide +kernel
private theorem band39F_84 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_84 bid39F_lower46_42 39 22925 29475 92 := by decide +kernel
private def bid39F_lower48_44 : Gain.Quote := {lower48_44 with k := 40}
private theorem bid39F_lower48_44_ok : Gain.Good bid39F_lower48_44 :=
  limit_quote lower48_44_ok (k:=40) (by decide)
private def grid39F_93 : Gain.Early.Band := ⟨93,41,5575,2870,24811849⟩
private theorem grid39F_93_ok : Gain.Early.Rows40Advanced.Raised grid39F_93 := by decide +kernel
private theorem band39F_93 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_93 bid39F_lower48_44 39 23100 29475 100 := by decide +kernel
private def bid39F_994 : Gain.Quote := {high994 with k := 40}
private theorem bid39F_994_ok : Gain.Good bid39F_994 :=
  limit_quote high994_ok (k:=40) (by decide)
private def grid39F_101 : Gain.Early.Band := ⟨101,41,5777,2770,21736998⟩
private theorem grid39F_101_ok : Gain.Early.Rows40Advanced.Raised grid39F_101 := by decide +kernel
private theorem band39F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_101 bid39F_994 39 23250 29475 120 := by decide +kernel
private def bid39F_560 : Gain.Quote := {high560 with k := 40}
private theorem bid39F_560_ok : Gain.Good bid39F_560 :=
  limit_quote high560_ok (k:=40) (by decide)
private def grid39F_121 : Gain.Early.Band := ⟨121,41,6270,2552,16816469⟩
private theorem grid39F_121_ok : Gain.Early.Rows40Advanced.Raised grid39F_121 := by decide +kernel
private theorem band39F_121 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_121 bid39F_560 39 23650 29475 150 := by decide +kernel
private def bid39F_lower70_44 : Gain.Quote := {lower70_44 with k := 40}
private theorem bid39F_lower70_44_ok : Gain.Good bid39F_lower70_44 :=
  limit_quote lower70_44_ok (k:=40) (by decide)
private def grid39F_151 : Gain.Early.Band := ⟨151,41,7006,2284,12908472⟩
private theorem grid39F_151_ok : Gain.Early.Rows40Advanced.Raised grid39F_151 := by decide +kernel
private theorem band39F_151 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_151 bid39F_lower70_44 39 24300 29475 161 := by decide +kernel

theorem range39F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 39 ≤ k) (hK : k ≤ 40) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 59 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=41) (J:=158) (Z:=59) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 161 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h65 : i-j ≤ 65
  · have hj' := cornerSplitJ (d:=59) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid39F_lower46_42_ok band39F_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=66) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_66_ok bid39F_lower46_42_ok band39F_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := cornerSplitJ (d:=72) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_72_ok bid39F_lower46_42_ok band39F_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=84) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_84_ok bid39F_lower46_42_ok band39F_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 84 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=93) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_93_ok bid39F_lower48_44_ok band39F_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 93 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=101) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_101_ok bid39F_994_ok band39F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=121) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1120 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_121_ok bid39F_560_ok band39F_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 121 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  have hj' := cornerSplitJ (d:=151) (t:=172) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_151_ok bid39F_lower70_44_ok band39F_151 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 151 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn

theorem below36 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 36 := by
  by_contra! hk
  have hu := below41 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread36 hp hr hs hS hk hu hn
  by_cases h39 : 39 ≤ k
  · exact range39F hp hs hS hj hJ hg h39 (by omega) hd hc hn
  by_cases h37 : 37 ≤ k
  · exact range37F hp hs hS hj hJ hg h37 (by omega) hd hc hn
  exact range36F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual36 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.36 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 35 := by
      exact_mod_cast Nat.le_of_lt_succ (below36 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

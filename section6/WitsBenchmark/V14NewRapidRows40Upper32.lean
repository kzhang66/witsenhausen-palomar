/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper36
public import WitsBenchmark.V14NewRapidRows40Spread32
public import WitsBenchmark.V14NewRapidRows40Bid15_T
public import WitsBenchmark.V14NewRapidRows40Bid16_T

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
private def bid32F_lower47_33 : Gain.Quote := {lower47_33 with k := 33}
private theorem bid32F_lower47_33_ok : Gain.Good bid32F_lower47_33 :=
  limit_quote lower47_33_ok (k:=33) (by decide)
private def grid32F_68 : Gain.Early.Band := ⟨68,34,4749,3370,29465⟩
private theorem grid32F_68_ok : Gain.Early.Rows40Advanced.Raised grid32F_68 := by decide +kernel
private theorem band32F_68 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_68 bid32F_lower47_33 32 22525 29475 89 := by decide +kernel
private def grid32F_90 : Gain.Early.Band := ⟨90,34,5575,2870,445⟩
private theorem grid32F_90_ok : Gain.Early.Rows40Advanced.Raised grid32F_90 := by decide +kernel
private theorem band32F_90 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_90 bid32F_lower47_33 32 22750 29475 97 := by decide +kernel
private def grid32F_98 : Gain.Early.Band := ⟨98,34,5777,2770,2060⟩
private theorem grid32F_98_ok : Gain.Early.Rows40Advanced.Raised grid32F_98 := by decide +kernel
private theorem band32F_98 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_98 bid32F_lower47_33 32 22900 29475 99 := by decide +kernel
private def bid32F_lower48_33 : Gain.Quote := {lower48_33 with k := 33}
private theorem bid32F_lower48_33_ok : Gain.Good bid32F_lower48_33 :=
  limit_quote lower48_33_ok (k:=33) (by decide)
private def grid32F_100 : Gain.Early.Band := ⟨100,34,5825,2747,2717⟩
private theorem grid32F_100_ok : Gain.Early.Rows40Advanced.Raised grid32F_100 := by decide +kernel
private theorem band32F_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_100 bid32F_lower48_33 32 22950 29475 103 := by decide +kernel
private def bid32F_lower50_33 : Gain.Quote := {lower50_33 with k := 33}
private theorem bid32F_lower50_33_ok : Gain.Good bid32F_lower50_33 :=
  limit_quote lower50_33_ok (k:=33) (by decide)
private def grid32F_104 : Gain.Early.Band := ⟨104,34,5928,2700,4213⟩
private theorem grid32F_104_ok : Gain.Early.Rows40Advanced.Raised grid32F_104 := by decide +kernel
private theorem band32F_104 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_104 bid32F_lower50_33 32 23025 29475 110 := by decide +kernel
private def bid32F_lower52_33 : Gain.Quote := {lower52_33 with k := 33}
private theorem bid32F_lower52_33_ok : Gain.Good bid32F_lower52_33 :=
  limit_quote lower52_33_ok (k:=33) (by decide)
private def grid32F_111 : Gain.Early.Band := ⟨111,34,6103,2622,7826⟩
private theorem grid32F_111_ok : Gain.Early.Rows40Advanced.Raised grid32F_111 := by decide +kernel
private theorem band32F_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_111 bid32F_lower52_33 32 23175 29475 118 := by decide +kernel
private def bid32F_556 : Gain.Quote := {high556 with k := 33}
private theorem bid32F_556_ok : Gain.Good bid32F_556 :=
  limit_quote high556_ok (k:=33) (by decide)
private def grid32F_119 : Gain.Early.Band := ⟨119,34,6299,2541,13353⟩
private theorem grid32F_119_ok : Gain.Early.Rows40Advanced.Raised grid32F_119 := by decide +kernel
private theorem band32F_119 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_119 bid32F_556 32 23350 29475 127 := by decide +kernel
private def bid32F_596 : Gain.Quote := {high596 with k := 33}
private theorem bid32F_596_ok : Gain.Good bid32F_596 :=
  limit_quote high596_ok (k:=33) (by decide)
private def grid32F_128 : Gain.Early.Band := ⟨128,34,6528,2451,21652⟩
private theorem grid32F_128_ok : Gain.Early.Rows40Advanced.Raised grid32F_128 := by decide +kernel
private theorem band32F_128 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_128 bid32F_596 32 23550 29475 143 := by decide +kernel
private def bid32F_646 : Gain.Quote := {high646 with k := 33}
private theorem bid32F_646_ok : Gain.Good bid32F_646 :=
  limit_quote high646_ok (k:=33) (by decide)
private def grid32F_144 : Gain.Early.Band := ⟨144,34,6928,2310,40087⟩
private theorem grid32F_144_ok : Gain.Early.Rows40Advanced.Raised grid32F_144 := by decide +kernel
private theorem band32F_144 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_144 bid32F_646 32 23925 29475 161 := by decide +kernel
private def bid32F_733 : Gain.Quote := {high733 with k := 33}
private theorem bid32F_733_ok : Gain.Good bid32F_733 :=
  limit_quote high733_ok (k:=33) (by decide)
private def grid32F_162 : Gain.Early.Band := ⟨162,34,7378,2169,66374⟩
private theorem grid32F_162_ok : Gain.Early.Rows40Advanced.Raised grid32F_162 := by decide +kernel
private theorem band32F_162 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_162 bid32F_733 32 24325 29475 169 := by decide +kernel

theorem range32F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 940 ≤ spanGap i j)
    (hk : 32 ≤ k) (hK : k ≤ 33) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 68 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=34) (J:=152) (Z:=68) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 169 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h89 : i-j ≤ 89
  · have hj' := cornerSplitJ (d:=68) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_68_ok bid32F_lower47_33_ok band32F_68 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 68 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := cornerSplitJ (d:=90) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_90_ok bid32F_lower47_33_ok band32F_90 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 90 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=98) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_98_ok bid32F_lower47_33_ok band32F_98 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 98 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := cornerSplitJ (d:=100) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_100_ok bid32F_lower48_33_ok band32F_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=104) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_104_ok bid32F_lower50_33_ok band32F_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 104 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=111) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_111_ok bid32F_lower52_33_ok band32F_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := cornerSplitJ (d:=119) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_119_ok bid32F_556_ok band32F_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 119 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h143 : i-j ≤ 143
  · have hj' := cornerSplitJ (d:=128) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_128_ok bid32F_596_ok band32F_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 128 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h161 : i-j ≤ 161
  · have hj' := cornerSplitJ (d:=144) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_144_ok bid32F_646_ok band32F_144 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 144 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  have hj' := cornerSplitJ (d:=162) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_162_ok bid32F_733_ok band32F_162 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 162 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
private def bid34F_lower47_35 : Gain.Quote := {lower47_35 with k := 35}
private theorem bid34F_lower47_35_ok : Gain.Good bid34F_lower47_35 :=
  limit_quote lower47_35_ok (k:=35) (by decide)
private def grid34F_66 : Gain.Early.Band := ⟨66,36,4015,3986,164641⟩
private theorem grid34F_66_ok : Gain.Early.Rows40Advanced.Raised grid34F_66 := by decide +kernel
private theorem band34F_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_66 bid34F_lower47_35 34 22525 29475 88 := by decide +kernel
private def grid34F_89 : Gain.Early.Band := ⟨89,36,5520,2899,632197⟩
private theorem grid34F_89_ok : Gain.Early.Rows40Advanced.Raised grid34F_89 := by decide +kernel
private theorem band34F_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_89 bid34F_lower47_35 34 22800 29475 102 := by decide +kernel
private def grid34F_103 : Gain.Early.Band := ⟨103,36,5869,2727,662507⟩
private theorem grid34F_103_ok : Gain.Early.Rows40Advanced.Raised grid34F_103 := by decide +kernel
private theorem band34F_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_103 bid34F_lower47_35 34 23100 29475 105 := by decide +kernel
private def bid34F_994 : Gain.Quote := {high994 with k := 35}
private theorem bid34F_994_ok : Gain.Good bid34F_994 :=
  limit_quote high994_ok (k:=35) (by decide)
private def grid34F_106 : Gain.Early.Band := ⟨106,36,5946,2691,670989⟩
private theorem grid34F_106_ok : Gain.Early.Rows40Advanced.Raised grid34F_106 := by decide +kernel
private theorem band34F_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_106 bid34F_994 34 23150 29475 110 := by decide +kernel
private def bid34F_995 : Gain.Quote := {high995 with k := 35}
private theorem bid34F_995_ok : Gain.Good bid34F_995 :=
  limit_quote high995_ok (k:=35) (by decide)
private def grid34F_111 : Gain.Early.Band := ⟨111,36,6069,2637,682053⟩
private theorem grid34F_111_ok : Gain.Early.Rows40Advanced.Raised grid34F_111 := by decide +kernel
private theorem band34F_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_111 bid34F_995 34 23250 29475 123 := by decide +kernel
private def bid34F_596 : Gain.Quote := {high596 with k := 35}
private theorem bid34F_596_ok : Gain.Good bid34F_596 :=
  limit_quote high596_ok (k:=35) (by decide)
private def grid34F_124 : Gain.Early.Band := ⟨124,36,6397,2502,715705⟩
private theorem grid34F_124_ok : Gain.Early.Rows40Advanced.Raised grid34F_124 := by decide +kernel
private theorem band34F_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_124 bid34F_596 34 23550 29475 154 := by decide +kernel
private def bid34F_650 : Gain.Quote := {high650 with k := 35}
private theorem bid34F_650_ok : Gain.Good bid34F_650 :=
  limit_quote high650_ok (k:=35) (by decide)
private def grid34F_155 : Gain.Early.Band := ⟨155,36,7173,2231,799780⟩
private theorem grid34F_155_ok : Gain.Early.Rows40Advanced.Raised grid34F_155 := by decide +kernel
private theorem band34F_155 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_155 bid34F_650 34 24225 29475 167 := by decide +kernel

theorem range34F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 940 ≤ spanGap i j)
    (hk : 34 ≤ k) (hK : k ≤ 35) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 66 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=36) (J:=154) (Z:=66) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 167 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=66) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_66_ok bid34F_lower47_35_ok band34F_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=89) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_89_ok bid34F_lower47_35_ok band34F_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := cornerSplitJ (d:=103) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_103_ok bid34F_lower47_35_ok band34F_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=106) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_106_ok bid34F_994_ok band34F_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=111) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_111_ok bid34F_995_ok band34F_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h154 : i-j ≤ 154
  · have hj' := cornerSplitJ (d:=124) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_124_ok bid34F_596_ok band34F_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  have hj' := cornerSplitJ (d:=155) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_155_ok bid34F_650_ok band34F_155 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 155 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn

theorem below32 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 32 := by
  by_contra! hk
  have hu := below36 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread32 hp hr hs hS hk hu hn
  by_cases h34 : 34 ≤ k
  · exact range34F hp hs hS hj hJ hg h34 (by omega) hd hc hn
  exact range32F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual32 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.32 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 31 := by
      exact_mod_cast Nat.le_of_lt_succ (below32 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

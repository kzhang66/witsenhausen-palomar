/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper29
public import WitsBenchmark.V14NewRapidRows40Lower
public import WitsBenchmark.V14NewRapidRows40Bid19_T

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
private def bid28Row40_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28Row40_lower48_28_ok : Gain.Good bid28Row40_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28Row40_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28Row40_75_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_75 := by decide +kernel
private theorem band28Row40_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_75 bid28Row40_lower48_28 28 22525 25725 88 := by decide +kernel
private def grid28Row40_89 : Gain.Early.Band := ⟨89,29,5631,2842,0⟩
private theorem grid28Row40_89_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_89 := by decide +kernel
private theorem band28Row40_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_89 bid28Row40_lower48_28 28 22525 25725 91 := by decide +kernel
private def grid28Row40_92 : Gain.Early.Band := ⟨92,29,5704,2806,0⟩
private theorem grid28Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_92 := by decide +kernel
private theorem band28Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_92 bid28Row40_lower48_28 28 22600 25725 92 := by decide +kernel
private theorem band28Row40_93 :
    Gain.Rows40LowerCost.Region bid28Row40_lower48_28 28 22625 25725 109 := by decide +kernel
private def bid28Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28Row40_lower51_29_ok : Gain.Good bid28Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28Row40_110 :
    Gain.Rows40LowCost.Region bid28Row40_lower51_29 28 23000 25725 118 := by decide +kernel
private def bid28Row40_990 : Gain.Quote := {high990 with k := 28}
private theorem bid28Row40_990_ok : Gain.Good bid28Row40_990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28Row40_119 :
    Gain.Rows40LowCost.Region bid28Row40_990 28 23200 25725 131 := by decide +kernel
private def bid28Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 28}
private theorem bid28Row40_lower60_30_ok : Gain.Good bid28Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=28) (by decide)
private theorem band28Row40_132 :
    Gain.Rows40LowCost.Region bid28Row40_lower60_30 28 23500 25725 142 := by decide +kernel
private def bid28Row40_639 : Gain.Quote := {high639 with k := 28}
private theorem bid28Row40_639_ok : Gain.Good bid28Row40_639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28Row40_143 :
    Gain.Rows40LowCost.Region bid28Row40_639 28 23775 25725 154 := by decide +kernel
private def bid28Row40_709 : Gain.Quote := {high709 with k := 28}
private theorem bid28Row40_709_ok : Gain.Good bid28Row40_709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28Row40_155 :
    Gain.Rows40LowCost.Region bid28Row40_709 28 24050 25725 172 := by decide +kernel
private def bid28Row40_780 : Gain.Quote := {high780 with k := 28}
private theorem bid28Row40_780_ok : Gain.Good bid28Row40_780 :=
  limit_quote high780_ok (k:=28) (by decide)
private theorem band28Row40_173 :
    Gain.Rows40LowCost.Region bid28Row40_780 28 24475 25725 174 := by decide +kernel

theorem range28Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 174 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_75_ok bid28Row40_lower48_28_ok band28Row40_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_89_ok bid28Row40_lower48_28_ok band28Row40_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=92) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_92_ok bid28Row40_lower48_28_ok band28Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid28Row40_lower48_28_ok band28Row40_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=110) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_lower51_29_ok band28Row40_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=119) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_990_ok band28Row40_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h142 : i-j ≤ 142
  · have hj' := cornerSplitJ (d:=132) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_lower60_30_ok band28Row40_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h154 : i-j ≤ 154
  · have hj' := cornerSplitJ (d:=143) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_639_ok band28Row40_143 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h172 : i-j ≤ 172
  · have hj' := cornerSplitJ (d:=155) (t:=162) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_709_ok band28Row40_155 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=173) (t:=179) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1560 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28Row40_780_ok band28Row40_173 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid28Row45_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28Row45_lower48_28_ok : Gain.Good bid28Row45_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28Row45_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28Row45_75_ok : Gain.Early.Rows40Advanced.Raised grid28Row45_75 := by decide +kernel
private theorem band28Row45_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row45_75 bid28Row45_lower48_28 28 23775 29475 88 := by decide +kernel
private def grid28Row45_89 : Gain.Early.Band := ⟨89,29,5631,2842,0⟩
private theorem grid28Row45_89_ok : Gain.Early.Rows40Advanced.Raised grid28Row45_89 := by decide +kernel
private theorem band28Row45_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row45_89 bid28Row45_lower48_28 28 23775 29475 92 := by decide +kernel
private theorem band28Row45_93 :
    Gain.Rows40LowerCost.Region bid28Row45_lower48_28 28 23875 29475 108 := by decide +kernel
private def bid28Row45_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28Row45_lower51_29_ok : Gain.Good bid28Row45_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28Row45_109 :
    Gain.Rows40LowCost.Region bid28Row45_lower51_29 28 24225 29475 117 := by decide +kernel
private def bid28Row45_990 : Gain.Quote := {high990 with k := 28}
private theorem bid28Row45_990_ok : Gain.Good bid28Row45_990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28Row45_118 :
    Gain.Rows40LowCost.Region bid28Row45_990 28 24425 29475 131 := by decide +kernel
private def bid28Row45_589 : Gain.Quote := {high589 with k := 28}
private theorem bid28Row45_589_ok : Gain.Good bid28Row45_589 :=
  limit_quote high589_ok (k:=28) (by decide)
private theorem band28Row45_132 :
    Gain.Rows40LowCost.Region bid28Row45_589 28 24750 29475 143 := by decide +kernel
private def bid28Row45_639 : Gain.Quote := {high639 with k := 28}
private theorem bid28Row45_639_ok : Gain.Good bid28Row45_639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28Row45_144 :
    Gain.Rows40LowCost.Region bid28Row45_639 28 25050 29475 156 := by decide +kernel
private def bid28Row45_709 : Gain.Quote := {high709 with k := 28}
private theorem bid28Row45_709_ok : Gain.Good bid28Row45_709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28Row45_157 :
    Gain.Rows40LowCost.Region bid28Row45_709 28 25350 29475 174 := by decide +kernel

theorem range28Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 174 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row45_75_ok bid28Row45_lower48_28_ok band28Row45_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row45_89_ok bid28Row45_lower48_28_ok band28Row45_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := cornerSplitJ (d:=93) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid28Row45_lower48_28_ok band28Row45_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h117 : i-j ≤ 117
  · have hj' := cornerSplitJ (d:=109) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_lower51_29_ok band28Row45_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=118) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_990_ok band28Row45_118 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h143 : i-j ≤ 143
  · have hj' := cornerSplitJ (d:=132) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_589_ok band28Row45_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h156 : i-j ≤ 156
  · have hj' := cornerSplitJ (d:=144) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_639_ok band28Row45_144 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=157) (t:=164) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28Row45_709_ok band28Row45_157 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below28 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 28 := by
  by_contra! hk
  have hu := below29 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range28Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range28Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual28 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.28 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 27 := by
      exact_mod_cast Nat.le_of_lt_succ (below28 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

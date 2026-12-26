/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper30
public import WitsBenchmark.V14NewRapidRows40LowBand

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
private def bid29Row40_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29Row40_lower48_30_ok : Gain.Good bid29Row40_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private def grid29Row40_74 : Gain.Early.Band := ⟨74,30,5241,3053,0⟩
private theorem grid29Row40_74_ok : Gain.Early.Rows40Advanced.Raised grid29Row40_74 := by decide +kernel
private theorem band29Row40_74 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row40_74 bid29Row40_lower48_30 29 22525 25725 91 := by decide +kernel
private def grid29Row40_92 : Gain.Early.Band := ⟨92,30,5688,2813,0⟩
private theorem grid29Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid29Row40_92 := by decide +kernel
private theorem band29Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row40_92 bid29Row40_lower48_30 29 22650 25725 95 := by decide +kernel
private theorem band29Row40_96 :
    Gain.Rows40LowCost.Region bid29Row40_lower48_30 29 22725 25725 111 := by decide +kernel
private def bid29Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29Row40_lower51_29_ok : Gain.Good bid29Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29Row40_112 :
    Gain.Rows40LowCost.Region bid29Row40_lower51_29 29 23075 25725 124 := by decide +kernel
private def bid29Row40_589 : Gain.Quote := {high589 with k := 29}
private theorem bid29Row40_589_ok : Gain.Good bid29Row40_589 :=
  limit_quote high589_ok (k:=29) (by decide)
private theorem band29Row40_125 :
    Gain.Rows40LowCost.Region bid29Row40_589 29 23375 25725 149 := by decide +kernel
private def bid29Row40_639 : Gain.Quote := {high639 with k := 29}
private theorem bid29Row40_639_ok : Gain.Good bid29Row40_639 :=
  limit_quote high639_ok (k:=29) (by decide)
private theorem band29Row40_150 :
    Gain.Rows40LowCost.Region bid29Row40_639 29 23975 25725 163 := by decide +kernel
private def bid29Row40_733 : Gain.Quote := {high733 with k := 29}
private theorem bid29Row40_733_ok : Gain.Good bid29Row40_733 :=
  limit_quote high733_ok (k:=29) (by decide)
private theorem band29Row40_164 :
    Gain.Rows40LowCost.Region bid29Row40_733 29 24300 25725 173 := by decide +kernel

theorem range29Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 74 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=30) (J:=149) (Z:=74) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 173 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=74) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row40_74_ok bid29Row40_lower48_30_ok band29Row40_74 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 74 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=92) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row40_92_ok bid29Row40_lower48_30_ok band29Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := cornerSplitJ (d:=96) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_lower48_30_ok band29Row40_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h124 : i-j ≤ 124
  · have hj' := cornerSplitJ (d:=112) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_lower51_29_ok band29Row40_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h149 : i-j ≤ 149
  · have hj' := cornerSplitJ (d:=125) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_589_ok band29Row40_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h163 : i-j ≤ 163
  · have hj' := cornerSplitJ (d:=150) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_639_ok band29Row40_150 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=164) (t:=172) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29Row40_733_ok band29Row40_164 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid29Row45_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29Row45_lower48_30_ok : Gain.Good bid29Row45_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private def grid29Row45_74 : Gain.Early.Band := ⟨74,30,5241,3053,0⟩
private theorem grid29Row45_74_ok : Gain.Early.Rows40Advanced.Raised grid29Row45_74 := by decide +kernel
private theorem band29Row45_74 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row45_74 bid29Row45_lower48_30 29 23775 29475 91 := by decide +kernel
private def grid29Row45_92 : Gain.Early.Band := ⟨92,30,5688,2813,0⟩
private theorem grid29Row45_92_ok : Gain.Early.Rows40Advanced.Raised grid29Row45_92 := by decide +kernel
private theorem band29Row45_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row45_92 bid29Row45_lower48_30 29 23900 29475 95 := by decide +kernel
private theorem band29Row45_96 :
    Gain.Rows40LowCost.Region bid29Row45_lower48_30 29 23975 29475 110 := by decide +kernel
private def bid29Row45_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29Row45_lower51_29_ok : Gain.Good bid29Row45_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29Row45_111 :
    Gain.Rows40LowCost.Region bid29Row45_lower51_29 29 24300 29475 123 := by decide +kernel
private def bid29Row45_579 : Gain.Quote := {high579 with k := 29}
private theorem bid29Row45_579_ok : Gain.Good bid29Row45_579 :=
  limit_quote high579_ok (k:=29) (by decide)
private theorem band29Row45_124 :
    Gain.Rows40LowCost.Region bid29Row45_579 29 24600 29475 145 := by decide +kernel
private def bid29Row45_639 : Gain.Quote := {high639 with k := 29}
private theorem bid29Row45_639_ok : Gain.Good bid29Row45_639 :=
  limit_quote high639_ok (k:=29) (by decide)
private theorem band29Row45_146 :
    Gain.Rows40LowCost.Region bid29Row45_639 29 25125 29475 164 := by decide +kernel
private def bid29Row45_733 : Gain.Quote := {high733 with k := 29}
private theorem bid29Row45_733_ok : Gain.Good bid29Row45_733 :=
  limit_quote high733_ok (k:=29) (by decide)
private theorem band29Row45_165 :
    Gain.Rows40LowCost.Region bid29Row45_733 29 25575 29475 173 := by decide +kernel

theorem range29Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 74 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=30) (J:=149) (Z:=74) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 173 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=74) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row45_74_ok bid29Row45_lower48_30_ok band29Row45_74 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 74 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=92) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row45_92_ok bid29Row45_lower48_30_ok band29Row45_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=96) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_lower48_30_ok band29Row45_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=111) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_lower51_29_ok band29Row45_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h145 : i-j ≤ 145
  · have hj' := cornerSplitJ (d:=124) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_579_ok band29Row45_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h164 : i-j ≤ 164
  · have hj' := cornerSplitJ (d:=146) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_639_ok band29Row45_146 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=165) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29Row45_733_ok band29Row45_165 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below29 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 29 := by
  by_contra! hk
  have hu := below30 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range29Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range29Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual29 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.29 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 28 := by
      exact_mod_cast Nat.le_of_lt_succ (below29 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

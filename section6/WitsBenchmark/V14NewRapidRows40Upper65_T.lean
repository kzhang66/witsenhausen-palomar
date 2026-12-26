/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows60Pass_T
public import WitsBenchmark.V14NewRapidRows40Bid3_T
public import WitsBenchmark.V14NewRapidRows40Upper69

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
private def bid65_lower40_68 : Gain.Quote := {lower40_68 with k := 68}
private theorem bid65_lower40_68_ok : Gain.Good bid65_lower40_68 :=
  limit_quote lower40_68_ok (k:=68) (by decide)
private theorem band65_1 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23275 29475 25 250 4129 := by decide +kernel
private theorem band65_11 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23275 29475 275 475 3888 := by decide +kernel
private theorem band65_20 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23300 29475 500 700 3684 := by decide +kernel
private theorem band65_29 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23350 29475 725 900 3492 := by decide +kernel
private theorem band65_37 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23400 29475 925 1050 3331 := by decide +kernel
private theorem band65_43 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23450 29475 1075 1175 3216 := by decide +kernel
private theorem band65_48 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23475 29475 1200 1275 3124 := by decide +kernel
private theorem band65_52 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23525 29475 1300 1350 3053 := by decide +kernel
private def bid65_lower42_69 : Gain.Quote := {lower42_69 with k := 68}
private theorem bid65_lower42_69_ok : Gain.Good bid65_lower42_69 :=
  limit_quote lower42_69_ok (k:=68) (by decide)
private theorem band65_55 :
    Gain.Rows60Rapid.Band bid65_lower42_69 65 23550 29475 1375 1750 3001 := by decide +kernel
private def bid65_451 : Gain.Quote := {high451 with k := 68}
private theorem bid65_451_ok : Gain.Good bid65_451 :=
  limit_quote high451_ok (k:=68) (by decide)
private theorem band65_71 :
    Gain.Rows60Rapid.Band bid65_451 65 23725 29475 1775 2200 2742 := by decide +kernel
private def bid65_51 : Gain.Quote := {high51 with k := 68}
private theorem bid65_51_ok : Gain.Good bid65_51 :=
  limit_quote high51_ok (k:=68) (by decide)
private theorem band65_89 :
    Gain.Rows60Rapid.Band bid65_51 65 23950 29475 2225 3100 2487 := by decide +kernel

theorem range65 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 65 ≤ k) (hK : k ≤ 68) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 124 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h10 : i-j ≤ 10
  · have hj' := cornerJ (d:=1) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h19 : i-j ≤ 19
  · have hj' := cornerJ (d:=11) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_11 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h28 : i-j ≤ 28
  · have hj' := cornerJ (d:=20) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_20 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h36 : i-j ≤ 36
  · have hj' := cornerJ (d:=29) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h42 : i-j ≤ 42
  · have hj' := cornerJ (d:=37) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_37 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := cornerJ (d:=43) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h51 : i-j ≤ 51
  · have hj' := cornerJ (d:=48) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h54 : i-j ≤ 54
  · have hj' := cornerJ (d:=52) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := cornerJ (d:=55) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower42_69_ok band65_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerJ (d:=71) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_451_ok band65_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=89) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid65_51_ok band65_89 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below65 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  obtain ⟨hj,hg⟩ := high_span hp hr hs hS (by omega) hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  have hu := below69 hp hr hs hS hn
  exact range65 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual65 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.65 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 64 := by
      exact_mod_cast Nat.le_of_lt_succ (below65 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)



end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

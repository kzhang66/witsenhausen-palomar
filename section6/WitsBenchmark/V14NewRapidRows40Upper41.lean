/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper42
public import WitsBenchmark.V14NewRapidRows40Advanced
public import WitsBenchmark.V14NewRapidRows40Spread41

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
theorem cornerLower {K J Z : ℕ} (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+Z) (hk : k < K) (h : 2000*K+5*Z^2 ≤ 4*J^2) : j < J := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ Z) 2
  have ht := pow_le_pow_left₀ (by omega : 0 ≤ (J:ℤ))
    (by omega : (J:ℤ) ≤ j) 2
  have hs : 2000*(K:ℤ)+5*(Z:ℤ)^2 ≤ 4*(J:ℤ)^2 := by exact_mod_cast h
  have hk' : (k:ℤ)+1 ≤ K := by omega
  linarith only [hh,hb,ht,hk',hs]


private def bid41F_lower45_44 : Gain.Quote := {lower45_44 with k := 41}
private theorem bid41F_lower45_44_ok : Gain.Good bid41F_lower45_44 :=
  limit_quote lower45_44_ok (k:=41) (by decide)
private theorem band41F_55 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22575 29475 1375 1575 1726 := by decide +kernel
private theorem band41F_64 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22700 29475 1600 1725 1590 := by decide +kernel
private theorem band41F_70 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22775 29475 1750 1850 1508 := by decide +kernel
private theorem band41F_75 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22875 29475 1875 1925 1444 := by decide +kernel
private theorem band41F_78 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22900 29475 1950 1950 1407 := by decide +kernel
private theorem band41F_79 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22925 29475 1975 1975 1395 := by decide +kernel
private def grid41F_80 : Gain.Early.Band := ⟨80,42,4000,4000,37869905⟩
private theorem grid41F_80_ok : Gain.Early.Rows40Advanced.Raised grid41F_80 := by decide +kernel
private theorem band41F_80 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_80 bid41F_lower45_44 41 22950 29475 80 := by decide +kernel
private def grid41F_81 : Gain.Early.Band := ⟨81,42,4000,4000,34035838⟩
private theorem grid41F_81_ok : Gain.Early.Rows40Advanced.Raised grid41F_81 := by decide +kernel
private theorem band41F_81 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_81 bid41F_lower45_44 41 22975 29475 82 := by decide +kernel
private def grid41F_83 : Gain.Early.Band := ⟨83,42,4183,3826,33224862⟩
private theorem grid41F_83_ok : Gain.Early.Rows40Advanced.Raised grid41F_83 := by decide +kernel
private theorem band41F_83 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_83 bid41F_lower45_44 41 23000 29475 84 := by decide +kernel
private def grid41F_85 : Gain.Early.Band := ⟨85,42,4408,3630,33971769⟩
private theorem grid41F_85_ok : Gain.Early.Rows40Advanced.Raised grid41F_85 := by decide +kernel
private theorem band41F_85 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_85 bid41F_lower45_44 41 23025 29475 86 := by decide +kernel
private def bid41F_lower46_42 : Gain.Quote := {lower46_42 with k := 41}
private theorem bid41F_lower46_42_ok : Gain.Good bid41F_lower46_42 :=
  limit_quote lower46_42_ok (k:=41) (by decide)
private def grid41F_87 : Gain.Early.Band := ⟨87,42,4627,3458,34632277⟩
private theorem grid41F_87_ok : Gain.Early.Rows40Advanced.Raised grid41F_87 := by decide +kernel
private theorem band41F_87 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_87 bid41F_lower46_42 41 23075 29475 93 := by decide +kernel
private def bid41F_lower48_44 : Gain.Quote := {lower48_44 with k := 41}
private theorem bid41F_lower48_44_ok : Gain.Good bid41F_lower48_44 :=
  limit_quote lower48_44_ok (k:=41) (by decide)
private def grid41F_94 : Gain.Early.Band := ⟨94,42,5065,3159,32667865⟩
private theorem grid41F_94_ok : Gain.Early.Rows40Advanced.Raised grid41F_94 := by decide +kernel
private theorem band41F_94 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_94 bid41F_lower48_44 41 23200 29475 101 := by decide +kernel
private def bid41F_994 : Gain.Quote := {high994 with k := 41}
private theorem bid41F_994_ok : Gain.Good bid41F_994 :=
  limit_quote high994_ok (k:=41) (by decide)
private def grid41F_102 : Gain.Early.Band := ⟨102,42,5448,2937,29913301⟩
private theorem grid41F_102_ok : Gain.Early.Rows40Advanced.Raised grid41F_102 := by decide +kernel
private theorem band41F_102 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_102 bid41F_994 41 23350 29475 122 := by decide +kernel
private def bid41F_560 : Gain.Quote := {high560 with k := 41}
private theorem bid41F_560_ok : Gain.Good bid41F_560 :=
  limit_quote high560_ok (k:=41) (by decide)
private def grid41F_123 : Gain.Early.Band := ⟨123,42,6314,2535,24556987⟩
private theorem grid41F_123_ok : Gain.Early.Rows40Advanced.Raised grid41F_123 := by decide +kernel
private theorem band41F_123 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_123 bid41F_560 41 23750 29475 155 := by decide +kernel
private def bid41F_lower70_44 : Gain.Quote := {lower70_44 with k := 41}
private theorem bid41F_lower70_44_ok : Gain.Good bid41F_lower70_44 :=
  limit_quote lower70_44_ok (k:=41) (by decide)
private def grid41F_156 : Gain.Early.Band := ⟨156,42,7128,2245,17824233⟩
private theorem grid41F_156_ok : Gain.Early.Rows40Advanced.Raised grid41F_156 := by decide +kernel
private theorem band41F_156 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_156 bid41F_lower70_44 41 24450 29475 158 := by decide +kernel

theorem range41F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 41 ≤ k) (hK : k ≤ 41) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 55 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=42) (J:=158) (Z:=55) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 158 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h63 : i-j ≤ 63
  · have hj' := cornerSplitJ (d:=55) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=64) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := cornerSplitJ (d:=70) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := cornerSplitJ (d:=75) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=78) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=79) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=80) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_80_ok bid41F_lower45_44_ok band41F_80 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 80 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := cornerSplitJ (d:=81) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_81_ok bid41F_lower45_44_ok band41F_81 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 81 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := cornerSplitJ (d:=83) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_83_ok bid41F_lower45_44_ok band41F_83 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 83 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=85) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_85_ok bid41F_lower45_44_ok band41F_85 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 85 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h93 : i-j ≤ 93
  · have hj' := cornerSplitJ (d:=87) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_87_ok bid41F_lower46_42_ok band41F_87 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 87 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := cornerSplitJ (d:=94) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_94_ok bid41F_lower48_44_ok band41F_94 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 94 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := cornerSplitJ (d:=102) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_102_ok bid41F_994_ok band41F_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 102 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h155 : i-j ≤ 155
  · have hj' := cornerSplitJ (d:=123) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1120 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_123_ok bid41F_560_ok band41F_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 123 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  have hj' := cornerSplitJ (d:=156) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_156_ok bid41F_lower70_44_ok band41F_156 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 156 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn

theorem below41 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 41 := by
  by_contra! hk
  have hu := below42 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread41 hp hr hs hS hk hu hn
  exact range41F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.41 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 40 := by
      exact_mod_cast Nat.le_of_lt_succ (below41 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40

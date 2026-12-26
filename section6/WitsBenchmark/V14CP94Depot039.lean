/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof014_T
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot025_T
public import WitsBenchmark.V14CP94Depot024_T
public import WitsBenchmark.V14CP94Depot038
public import WitsBenchmark.V14CP94Depot032
public import WitsBenchmark.V14CP94Depot033_T

@[expose] public section

/- V14NewRapidHighNextVal81 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_747_long80_37zone126 : Gain.Rapid.Band high573 37 33325 36600 3150 3300 1286 := by decide +kernel
private theorem p94_747_long80_37zone133 : Gain.Rapid.Band high573 37 33325 36600 3325 3350 1237 := by decide +kernel
private def p94_747_long80_37cut640 : Gain.Quote := {high640 with k := 38}
private theorem p94_747_long80_37cut640_ok : Gain.Good p94_747_long80_37cut640 := limit_quote high640_ok (k:=38) (by decide)
private theorem p94_747_long80_37zone135 : Gain.Rapid.Band p94_747_long80_37cut640 37 33325 36600 3375 3525 1223 := by decide +kernel
private def p94_747_long80_37cut650 : Gain.Quote := {high650 with k := 38}
private theorem p94_747_long80_37cut650_ok : Gain.Good p94_747_long80_37cut650 := limit_quote high650_ok (k:=38) (by decide)
private theorem p94_747_long80_37zone142 : Gain.Rapid.Band p94_747_long80_37cut650 37 33325 36600 3550 3875 1178 := by decide +kernel
private theorem p94_747_long80_37zone156 : Gain.Rapid.Band high733 37 33325 36600 3900 4325 1097 := by decide +kernel

theorem long80_37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 173)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h132 : i-j ≤ 132
  · have hg : 1140 ≤ spanGap i j := corner (d:=126) (t:=147) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_747_long80_37zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1140 ≤ spanGap i j := corner (d:=133) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_747_long80_37zone133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h141 : i-j ≤ 141
  · have hg : 1280 ≤ spanGap i j := corner (d:=135) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_747_long80_37cut640_ok p94_747_long80_37zone135 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h155 : i-j ≤ 155
  · have hg : 1300 ≤ spanGap i j := corner (d:=142) (t:=161) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_747_long80_37cut650_ok p94_747_long80_37zone142 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=156) (t:=174) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high733_ok p94_747_long80_37zone156 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private theorem p94_747_long80_39zone126 : Gain.Rapid.Band high560 39 33325 36600 3150 3275 1370 := by decide +kernel
private theorem p94_747_long80_39zone132 : Gain.Rapid.Band high560 39 33325 36600 3300 3325 1325 := by decide +kernel
private def p94_747_long80_39cut640 : Gain.Quote := {high640 with k := 41}
private theorem p94_747_long80_39cut640_ok : Gain.Good p94_747_long80_39cut640 := limit_quote high640_ok (k:=41) (by decide)
private theorem p94_747_long80_39zone134 : Gain.Rapid.Band p94_747_long80_39cut640 39 33325 36600 3350 3700 1311 := by decide +kernel
private theorem p94_747_long80_39zone149 : Gain.Rapid.Band high650 39 33325 36600 3725 4175 1213 := by decide +kernel
private theorem p94_747_long80_39zone168 : Gain.Rapid.Band high650 39 33325 36600 4200 4275 1105 := by decide +kernel

theorem long80_39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 42)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 171)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : i-j ≤ 131
  · have hg : 1120 ≤ spanGap i j := corner (d:=126) (t:=150) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high560_ok p94_747_long80_39zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1120 ≤ spanGap i j := corner (d:=132) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high560_ok p94_747_long80_39zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h148 : i-j ≤ 148
  · have hg : 1280 ≤ spanGap i j := corner (d:=134) (t:=157) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_747_long80_39cut640_ok p94_747_long80_39zone134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h167 : i-j ≤ 167
  · have hg : 1300 ≤ spanGap i j := corner (d:=149) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high650_ok p94_747_long80_39zone149 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  have hg : 1300 ≤ spanGap i j := corner (d:=168) (t:=187) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high650_ok p94_747_long80_39zone168 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 41 by omega) (by simp) hn

private def p94_747_long80_42cut600 : Gain.Quote := {high600 with k := 48}
private theorem p94_747_long80_42cut600_ok : Gain.Good p94_747_long80_42cut600 := limit_quote high600_ok (k:=48) (by decide)
private theorem p94_747_long80_42zone126 : Gain.Rapid.Band p94_747_long80_42cut600 42 33325 36600 3150 3275 1559 := by decide +kernel
private theorem p94_747_long80_42zone132 : Gain.Rapid.Band high640 42 33325 36600 3300 3875 1511 := by decide +kernel
private theorem p94_747_long80_42zone156 : Gain.Rapid.Band high640 42 33325 36600 3900 4150 1341 := by decide +kernel
private theorem p94_747_long80_42zone167 : Gain.Rapid.Band high640 42 33325 36600 4175 4175 1273 := by decide +kernel

theorem long80_42 (hp : p.σ=5) (hk : 42 ≤ k) (hu : k < 49)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 167)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : i-j ≤ 131
  · have hg : 1200 ≤ spanGap i j := corner (d:=126) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_747_long80_42cut600_ok p94_747_long80_42zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h155 : i-j ≤ 155
  · have hg : 1280 ≤ spanGap i j := corner (d:=132) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_747_long80_42zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h166 : i-j ≤ 166
  · have hg : 1280 ≤ spanGap i j := corner (d:=156) (t:=179) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_747_long80_42zone156 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=167) (t:=189) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high640_ok p94_747_long80_42zone167 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 48 by omega) (by simp) hn

private theorem p94_747_long80_49zone126 : Gain.Rapid.Band high600 49 33325 36600 3150 3925 1843 := by decide +kernel
private theorem p94_747_long80_49zone158 : Gain.Rapid.Band high600 49 33325 36600 3950 3975 1582 := by decide +kernel

theorem long80_49 (hp : p.σ=5) (hk : 49 ≤ k) (hu : k < 60)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h157 : i-j ≤ 157
  · have hg : 1200 ≤ spanGap i j := corner (d:=126) (t:=163) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high600_ok p94_747_long80_49zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=158) (t:=189) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high600_ok p94_747_long80_49zone158 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

private theorem p94_747_long80_60zone126 : Gain.Rapid.Band high50 60 33325 36600 3150 3600 2321 := by decide +kernel

theorem long80_60 (hp : p.σ=5) (hk : 60 ≤ k) (hu : k < 80)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 144)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hg : 1100 ≤ spanGap i j := corner (d:=126) (t:=176) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high50_ok p94_747_long80_60zone126 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextLong80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem long_risk80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hd : 126 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  obtain ⟨hr,hR,hi,h₀,he⟩ := far80 hp hc hs hu hk hd hn
  rcases lt_or_ge k 30 with hl|hk27
  · exact long80_27 hp (by omega) (by omega) hr hR hi hd he hn
  rcases lt_or_ge k 31 with hl|hk30
  · have hd' : i-j ≤ 181 := cap80 hp hc hs hu (show 30 ≤ k by omega)
      (by decide) hn
    exact long80_30 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 35 with hl|hk31
  · have hd' : i-j ≤ 180 := cap80 hp hc hs hu (show 31 ≤ k by omega)
      (by decide) hn
    exact long80_31 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 37 with hl|hk35
  · have hd' : i-j ≤ 175 := cap80 hp hc hs hu (show 35 ≤ k by omega)
      (by decide) hn
    exact long80_35 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 39 with hl|hk37
  · have hd' : i-j ≤ 173 := cap80 hp hc hs hu (show 37 ≤ k by omega)
      (by decide) hn
    exact long80_37 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 42 with hl|hk39
  · have hd' : i-j ≤ 171 := cap80 hp hc hs hu (show 39 ≤ k by omega)
      (by decide) hn
    exact long80_39 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 49 with hl|hk42
  · have hd' : i-j ≤ 167 := cap80 hp hc hs hu (show 42 ≤ k by omega)
      (by decide) hn
    exact long80_42 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 60 with hl|hk49
  · have hd' : i-j ≤ 159 := cap80 hp hc hs hu (show 49 ≤ k by omega)
      (by decide) hn
    exact long80_49 hp (by omega) (by omega) hr hR hi hd hd' hn
  have hd' : i-j ≤ 144 := cap80 hp hc hs hu (show 60 ≤ k by omega)
    (by decide) hn
  exact long80_60 hp (by omega) (by omega) hr hR hi hd hd' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal82 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_749_central80_27zone76 : FirstGrid.Region FirstGrid.band30 high579 27 33325 36600 110 := by decide +kernel
private theorem p94_749_central80_27zone111 : FirstGrid.Region FirstGrid.band91 high579 27 33325 36600 117 := by decide +kernel
private theorem p94_749_central80_27zone118 : FirstGrid.Region FirstGrid.band115 high579 27 33325 36600 125 := by decide +kernel

theorem central80_27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 30)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1140 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h110 : i-j ≤ 110
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high579_ok p94_749_central80_27zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 30 by omega) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high579_ok p94_749_central80_27zone111 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1140 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high579_ok p94_749_central80_27zone118 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
    (show k < 35 by omega) hn

private theorem p94_749_central80_30zone76 : FirstGrid.Region FirstGrid.band32 high556 30 33325 36600 95 := by decide +kernel
private theorem p94_749_central80_30zone96 : FirstGrid.Region FirstGrid.band91 high556 30 33325 36600 117 := by decide +kernel
private theorem p94_749_central80_30zone118 : FirstGrid.Region FirstGrid.band115 high556 30 33325 36600 125 := by decide +kernel

theorem central80_30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 32)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h95 : i-j ≤ 95
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid32 high556_ok p94_749_central80_30zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high556_ok p94_749_central80_30zone96 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1100 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high556_ok p94_749_central80_30zone118 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private theorem p94_749_central80_32zone76 : FirstGrid.Region FirstGrid.band34 high556 32 33325 36600 90 := by decide +kernel
private theorem p94_749_central80_32zone91 : FirstGrid.Region FirstGrid.band91 high556 32 33325 36600 125 := by decide +kernel

theorem central80_32 (hp : p.σ=5) (hk : 32 ≤ k) (hu : k < 34)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h90 : i-j ≤ 90
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid34 high556_ok p94_749_central80_32zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 34 by omega) hn
  have hg : 1100 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid91 high556_ok p94_749_central80_32zone91 hg (by omega) hi hr hR
    (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_749_central80_34cut556 : Gain.Quote := {high556 with k := 34}
private theorem p94_749_central80_34cut556_ok : Gain.Good p94_749_central80_34cut556 := limit_quote high556_ok (k:=34) (by decide)
private theorem p94_749_central80_34zone76 : Gain.Rapid.Band p94_749_central80_34cut556 34 33325 36600 1900 2350 1616 := by decide +kernel
private theorem p94_749_central80_34zone95 : FirstGrid.Region FirstGrid.band91 high556 34 33325 36600 125 := by decide +kernel

theorem central80_34 (hp : p.σ=5) (hk : 34 ≤ k) (hu : k < 35)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h94 : i-j ≤ 94
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_749_central80_34cut556_ok p94_749_central80_34zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 34 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid91 high556_ok p94_749_central80_34zone95 hg (by omega) hi hr hR
    (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_749_central80_35cut556 : Gain.Quote := {high556 with k := 35}
private theorem p94_749_central80_35cut556_ok : Gain.Good p94_749_central80_35cut556 := limit_quote high556_ok (k:=35) (by decide)
private theorem p94_749_central80_35zone76 : Gain.Rapid.Band p94_749_central80_35cut556 35 33325 36600 1900 2450 1652 := by decide +kernel
private theorem p94_749_central80_35zone99 : Gain.Rapid.Band p94_749_central80_35cut556 35 33325 36600 2475 2750 1415 := by decide +kernel
private theorem p94_749_central80_35zone111 : Gain.Rapid.Band p94_749_central80_35cut556 35 33325 36600 2775 2875 1312 := by decide +kernel
private theorem p94_749_central80_35zone116 : Gain.Rapid.Band p94_749_central80_35cut556 35 33325 36600 2900 2925 1273 := by decide +kernel
private def p94_749_central80_35cut573 : Gain.Quote := {high573 with k := 35}
private theorem p94_749_central80_35cut573_ok : Gain.Good p94_749_central80_35cut573 := limit_quote high573_ok (k:=35) (by decide)
private theorem p94_749_central80_35zone118 : Gain.Rapid.Band p94_749_central80_35cut573 35 33325 36600 2950 3025 1258 := by decide +kernel
private theorem p94_749_central80_35zone122 : Gain.Rapid.Band p94_749_central80_35cut573 35 33325 36600 3050 3075 1229 := by decide +kernel
private def p94_749_central80_35cut596 : Gain.Quote := {high596 with k := 35}
private theorem p94_749_central80_35cut596_ok : Gain.Good p94_749_central80_35cut596 := limit_quote high596_ok (k:=35) (by decide)
private theorem p94_749_central80_35zone124 : Gain.Rapid.Band p94_749_central80_35cut596 35 33325 36600 3100 3125 1214 := by decide +kernel

theorem central80_35 (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 36)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h98 : i-j ≤ 98
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_749_central80_35cut556_ok p94_749_central80_35zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_749_central80_35cut556_ok p94_749_central80_35zone99 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_749_central80_35cut556_ok p94_749_central80_35zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_749_central80_35cut556_ok p94_749_central80_35zone116 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_749_central80_35cut573_ok p94_749_central80_35zone118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_749_central80_35cut573_ok p94_749_central80_35zone122 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  have hg : 1180 ≤ spanGap i j := corner (d:=124) (t:=143) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_749_central80_35cut596_ok p94_749_central80_35zone124 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 35 by omega) (by simp) hn

private theorem p94_749_central80_36zone76 : Gain.Rapid.Band high556 36 33325 36600 1900 2575 1687 := by decide +kernel
private theorem p94_749_central80_36zone104 : Gain.Rapid.Band high556 36 33325 36600 2600 2925 1402 := by decide +kernel
private def p94_749_central80_36cut573 : Gain.Quote := {high573 with k := 36}
private theorem p94_749_central80_36cut573_ok : Gain.Good p94_749_central80_36cut573 := limit_quote high573_ok (k:=36) (by decide)
private theorem p94_749_central80_36zone118 : Gain.Rapid.Band p94_749_central80_36cut573 36 33325 36600 2950 3125 1288 := by decide +kernel

theorem central80_36 (hp : p.σ=5) (hk : 36 ≤ k) (hu : k < 37)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h103 : i-j ≤ 103
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_749_central80_36zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_749_central80_36zone104 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=139) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_749_central80_36cut573_ok p94_749_central80_36zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal83 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_750_central80_37zone76 : Gain.Rapid.Band high558 37 33325 36600 1900 2525 1756 := by decide +kernel
private theorem p94_750_central80_37zone102 : Gain.Rapid.Band high558 37 33325 36600 2550 2875 1482 := by decide +kernel
private theorem p94_750_central80_37zone116 : Gain.Rapid.Band high558 37 33325 36600 2900 3050 1362 := by decide +kernel
private theorem p94_750_central80_37zone123 : Gain.Rapid.Band high573 37 33325 36600 3075 3125 1308 := by decide +kernel

theorem central80_37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h101 : i-j ≤ 101
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high558_ok p94_750_central80_37zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high558_ok p94_750_central80_37zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high558_ok p94_750_central80_37zone116 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  have hg : 1140 ≤ spanGap i j := corner (d:=123) (t:=145) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high573_ok p94_750_central80_37zone123 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private theorem p94_750_central80_39zone76 : Gain.Rapid.Band high541 39 33325 36600 1900 2550 1857 := by decide +kernel
private theorem p94_750_central80_39zone103 : Gain.Rapid.Band high541 39 33325 36600 2575 2900 1564 := by decide +kernel
private theorem p94_750_central80_39zone117 : Gain.Rapid.Band high560 39 33325 36600 2925 3125 1441 := by decide +kernel

theorem central80_39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 42)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h102 : i-j ≤ 102
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high541_ok p94_750_central80_39zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high541_ok p94_750_central80_39zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  have hg : 1120 ≤ spanGap i j := corner (d:=117) (t:=143) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high560_ok p94_750_central80_39zone117 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 41 by omega) (by simp) hn

private theorem p94_750_central80_42zone76 : Gain.Rapid.Band high548 42 33325 36600 1900 2550 2083 := by decide +kernel
private theorem p94_750_central80_42zone103 : Gain.Rapid.Band high548 42 33325 36600 2575 2850 1771 := by decide +kernel
private theorem p94_750_central80_42zone115 : Gain.Rapid.Band high550 42 33325 36600 2875 3075 1655 := by decide +kernel
private def p94_750_central80_42cut600 : Gain.Quote := {high600 with k := 48}
private theorem p94_750_central80_42cut600_ok : Gain.Good p94_750_central80_42cut600 := limit_quote high600_ok (k:=48) (by decide)
private theorem p94_750_central80_42zone124 : Gain.Rapid.Band p94_750_central80_42cut600 42 33325 36600 3100 3125 1576 := by decide +kernel

theorem central80_42 (hp : p.σ=5) (hk : 42 ≤ k) (hu : k < 49)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h102 : i-j ≤ 102
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_750_central80_42zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_750_central80_42zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1100 ≤ spanGap i j := corner (d:=115) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high550_ok p94_750_central80_42zone115 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=124) (t:=152) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_750_central80_42cut600_ok p94_750_central80_42zone124 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 48 by omega) (by simp) hn

private theorem p94_750_central80_49zone76 : Gain.Rapid.Band high500 49 33325 36600 1900 2425 2414 := by decide +kernel
private theorem p94_750_central80_49zone98 : Gain.Rapid.Band high500 49 33325 36600 2450 2700 2133 := by decide +kernel
private theorem p94_750_central80_49zone109 : Gain.Rapid.Band high500 49 33325 36600 2725 2825 2011 := by decide +kernel
private theorem p94_750_central80_49zone114 : Gain.Rapid.Band high500 49 33325 36600 2850 2875 1959 := by decide +kernel
private theorem p94_750_central80_49zone116 : Gain.Rapid.Band high500 49 33325 36600 2900 2900 1939 := by decide +kernel
private theorem p94_750_central80_49zone117 : Gain.Rapid.Band high600 49 33325 36600 2925 3125 1929 := by decide +kernel

theorem central80_49 (hp : p.σ=5) (hk : 49 ≤ k) (hu : k < 60)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h97 : i-j ≤ 97
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_central80_49zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h108 : i-j ≤ 108
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_central80_49zone98 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_central80_49zone109 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_central80_49zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_central80_49zone116 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=117) (t:=156) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high600_ok p94_750_central80_49zone117 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

private theorem p94_750_central80_60zone76 : Gain.Rapid.Band high51 60 33325 36600 1900 2775 2960 := by decide +kernel
private theorem p94_750_central80_60zone112 : Gain.Rapid.Band high50 60 33325 36600 2800 3125 2477 := by decide +kernel

theorem central80_60 (hp : p.σ=5) (hk : 60 ≤ k) (hu : k < 80)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h111 : i-j ≤ 111
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high51_ok p94_750_central80_60zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := corner (d:=112) (t:=166) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high50_ok p94_750_central80_60zone112 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn

private theorem p94_750_central80_80zone76 : Gain.Rapid.Band high104 80 33325 36600 1900 2825 3565 := by decide +kernel

theorem central80_80 (hp : p.σ=5) (hk : 80 ≤ k) (hu : k < 105)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 113)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hg : 1000 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high104_ok p94_750_central80_80zone76 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 104 by omega) (by simp) hn

private theorem p94_750_brief80_49zone37 : Gain.Rapid.Band high500 49 33325 36600 925 1800 3057 := by decide +kernel
private theorem p94_750_brief80_49zone73 : Gain.Rapid.Band high500 49 33325 36600 1825 1875 2457 := by decide +kernel

theorem brief80_49 (hp : p.σ=5) (hk : 49 ≤ k) (hu : k < 60)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 37 ≤ i-j) (hd' : i-j ≤ 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h72 : i-j ≤ 72
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_750_brief80_49zone37 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  have hg : 1000 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high500_ok p94_750_brief80_49zone73 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

private def p94_750_brief80_60cut51 : Gain.Quote := {high51 with k := 64}
private theorem p94_750_brief80_60cut51_ok : Gain.Good p94_750_brief80_60cut51 := limit_quote high51_ok (k:=64) (by decide)
private theorem p94_750_brief80_60zone37 : Gain.Rapid.Band p94_750_brief80_60cut51 60 33325 36600 925 1875 3211 := by decide +kernel

theorem brief80_60 (hp : p.σ=5) (hk : 60 ≤ k) (hu : k < 65)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 37 ≤ i-j) (hd' : i-j ≤ 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hg : 1000 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp p94_750_brief80_60cut51_ok p94_750_brief80_60zone37 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 64 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextCheck83 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_751_limit80row157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 174) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=78) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  by_cases h244 : i ≤ 244
  · exact discard (K:=49) (l:=232) (u:=244) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · exact discard (K:=49) (l:=245) (u:=248) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=249) (u:=249) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_751_limit80row175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 178) (_hd : j+37 ≤ i) (_hu : i-j < 76) (_hg : 1000 ≤ spanGap i j) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=85) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  by_cases h251 : i ≤ 251
  · exact discard (K:=49) (l:=236) (u:=251) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=252) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem limit80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 178) (hd : j+37 ≤ i) (hu : i-j < 76) (hg : 1000 ≤ spanGap i j) (hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h174 : j ≤ 174
  · exact p94_751_limit80row157 hp hc hs (by omega) h174 hd hu hg hk hn
  exact p94_751_limit80row175 hp hc hs (by omega) hh hd hu hg hk hn

private theorem p94_751_gap1080row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 140) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h237 : i ≤ 237
  · exact discard (K:=49) (l:=227) (u:=237) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=238) (u:=241) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=242) (u:=243) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=244) (u:=244) (K:=45) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_751_gap1080row141 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 141 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=73) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h241 : i ≤ 241
  · exact discard (K:=49) (l:=229) (u:=241) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=242) (u:=244) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_751_gap1080row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=49) (l:=230) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=243) (u:=245) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_751_gap1080row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 159) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h243 : i ≤ 243
  · exact discard (K:=49) (l:=231) (u:=243) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h246 : i ≤ 246
  · exact discard (K:=49) (l:=244) (u:=246) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=247) (u:=247) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_751_gap1080row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 174) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h246 : i ≤ 246
  · exact discard (K:=49) (l:=236) (u:=246) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h249 : i ≤ 249
  · exact discard (K:=49) (l:=247) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=49) (l:=250) (u:=250) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_751_gap1080row175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 175) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=85) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=49) (l:=251) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem gap1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 175) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j) (ht : spanGap i j < 1080) (hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h140 : j ≤ 140
  · exact p94_751_gap1080row133 hp hc hs (by omega) h140 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_751_gap1080row141 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_751_gap1080row145 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_751_gap1080row150 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h174 : j ≤ 174
  · exact p94_751_gap1080row160 hp hc hs (by omega) h174 hd hu hg ht hk hn
  exact p94_751_gap1080row175 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextCheck84 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_752_gap1100row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=39) (l:=243) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=248) (u:=248) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1100row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 164) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h250 : i ≤ 250
  · exact discard (K:=39) (l:=246) (u:=250) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h251 : i ≤ 251
  · exact discard (K:=39) (l:=251) (u:=251) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=39) (l:=252) (u:=252) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1100row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 180) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=39) (l:=250) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem gap1100 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 180) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1080 ≤ spanGap i j) (ht : spanGap i j < 1100) (hk : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h144 : j ≤ 144
  · exact p94_752_gap1100row133 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h164 : j ≤ 164
  · exact p94_752_gap1100row145 hp hc hs (by omega) h164 hd hu hg ht hk hn
  exact p94_752_gap1100row165 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_752_gap1120row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h250 : i ≤ 250
  · exact discard (K:=35) (l:=247) (u:=250) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=35) (l:=251) (u:=251) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1120row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=73) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h252 : i ≤ 252
  · exact discard (K:=35) (l:=249) (u:=252) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=35) (l:=253) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1120row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h255 : i ≤ 255
  · exact discard (K:=35) (l:=251) (u:=255) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=35) (l:=256) (u:=257) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1120row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 185) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=35) (l:=255) (u:=261) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem gap1120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 185) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1100 ≤ spanGap i j) (ht : spanGap i j < 1120) (hk : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h139 : j ≤ 139
  · exact p94_752_gap1120row133 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_752_gap1120row140 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_752_gap1120row150 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact p94_752_gap1120row170 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_752_gap1140row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h255 : i ≤ 255
  · exact discard (K:=30) (l:=251) (u:=255) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=30) (l:=256) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1140row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 159) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h258 : i ≤ 258
  · exact discard (K:=30) (l:=254) (u:=258) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=30) (l:=259) (u:=259) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1140row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 184) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h262 : i ≤ 262
  · exact discard (K:=30) (l:=257) (u:=262) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=30) (l:=263) (u:=264) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_752_gap1140row185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 190) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=88) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=30) (l:=262) (u:=266) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem gap1140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 190) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1120 ≤ spanGap i j) (ht : spanGap i j < 1140) (hk : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h144 : j ≤ 144
  · exact p94_752_gap1140row133 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_752_gap1140row145 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h184 : j ≤ 184
  · exact p94_752_gap1140row160 hp hc hs (by omega) h184 hd hu hg ht hk hn
  exact p94_752_gap1140row185 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextClose80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem stride80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+76 ≤ i := by
  rcases le_or_gt 87 s with hu|hu
  · exact wide_stride hp hc hu hn
  by_contra! hd
  obtain ⟨_,hj',hg,hr,hR,hi⟩ := geometry80 hp hc hs hu (by omega) hn
  have ht : 157 ≤ j := by unfold spanGap at hg; omega
  have hd₀ : j+37 ≤ i := by unfold spanGap at hg; omega
  have hk : k < 49 := by
    by_contra! hk
    have h₀ : k < 65 := by
      by_contra! h
      exact not_le.mpr (retained hp hc hn (by omega) h).1 hg
    rcases le_or_gt 60 k with h|h
    · exact brief80_60 hp h h₀ hr hR hi hg (by omega) (by omega) hn
    exact brief80_49 hp hk h hr hR hi hg (by omega) (by omega) hn
  have hh := small_price hn.gate (by omega) hd hk
  exact Tight.Window.limit80 hp hc hs ht hh hd₀ (by omega) hg hk hn

theorem risk80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  rcases le_or_gt 87 s with hu|hu
  · exact wide_risk hp hc hu hn
  rcases le_or_gt 126 (i-j) with hd|hd
  · exact long_risk80 hp hc hs hu hd hn
  by_contra! hk
  have he : k < 105 := by
    by_contra! h
    have ht : i-j ≤ 75 := cap80 hp hc hs hu h (by decide) hn
    have hw := stride80 hp hc hs hn
    omega
  obtain ⟨hj,_,g1000,hr,hR,hi⟩ := geometry80 hp hc hs hu hd hn
  have hw := stride80 hp hc hs hn
  rcases le_or_gt 80 k with h80|h80
  · have h₁ : i-j ≤ 113 := cap80 hp hc hs hu h80 (by decide) hn
    exact central80_80 hp (by omega) (by omega) hr hR hi g1000 (by omega) (by omega) hn
  rcases le_or_gt 60 k with h60|h60
  · exact central80_60 hp (by omega) (by omega) hr hR hi g1000 (by omega) (by omega) hn
  rcases le_or_gt 49 k with h49|h49
  · exact central80_49 hp (by omega) (by omega) hr hR hi g1000 (by omega) (by omega) hn
  have g1080 : 1080 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.gap1080 hp hc hs hj (by unfold spanGap at hx; omega)
      hw hd g1000 hx (by omega) hn
  rcases le_or_gt 42 k with h42|h42
  · exact central80_42 hp (by omega) (by omega) hr hR hi g1080 (by omega) (by omega) hn
  rcases le_or_gt 39 k with h39|h39
  · exact central80_39 hp (by omega) (by omega) hr hR hi g1080 (by omega) (by omega) hn
  have g1100 : 1100 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.gap1100 hp hc hs hj (by unfold spanGap at hx; omega)
      hw hd g1080 hx (by omega) hn
  rcases le_or_gt 37 k with h37|h37
  · exact central80_37 hp (by omega) (by omega) hr hR hi g1100 (by omega) (by omega) hn
  rcases le_or_gt 36 k with h36|h36
  · exact central80_36 hp (by omega) (by omega) hr hR hi g1100 (by omega) (by omega) hn
  rcases le_or_gt 35 k with h35|h35
  · exact central80_35 hp (by omega) (by omega) hr hR hi g1100 (by omega) (by omega) hn
  have g1120 : 1120 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.gap1120 hp hc hs hj (by unfold spanGap at hx; omega)
      hw hd g1100 hx (by omega) hn
  rcases le_or_gt 34 k with h34|h34
  · exact central80_34 hp (by omega) (by omega) hr hR hi g1120 (by omega) (by omega) hn
  rcases le_or_gt 32 k with h32|h32
  · exact central80_32 hp (by omega) (by omega) hr hR hi g1120 (by omega) (by omega) hn
  rcases le_or_gt 30 k with h30|h30
  · exact central80_30 hp (by omega) (by omega) hr hR hi g1120 (by omega) (by omega) hn
  have g1140 : 1140 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.gap1140 hp hc hs hj (by unfold spanGap at hx; omega)
      hw hd g1120 hx (by omega) hn
  exact central80_27 hp (by omega) (by omega) hr hR hi g1140 (by omega) (by omega) hn

theorem first80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  have hj := front80 hp hc hs hn
  have hk := risk80 hp hc hs hn
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) (by omega) hk hn)

def Before80 (p : Parameters) : Prop :=
  ∀ s < 80, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    ¬ firstOK i j k → ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p false s i j k m L β ξ c y w

theorem remaining_iff_before80 (hp : p.σ=5) : Remaining p false ↔ Before80 p := by
  constructor
  · intro h s hs i j k hm hg
    exact h s (by omega) i j k hm hg
  intro h s _ i j k hm hg m L β ξ c hc y w hn
  rcases le_or_gt 80 s with hs|hs
  · exact (show ¬ firstOK i j k from hg) ((first_exact i j k).mpr (first80 hp hc hs hn))
  exact h s hs i j k hm hg m L β ξ c hc y w hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewAtlasLowTrace -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Tight Tight.Short
set_option maxHeartbeats 4800000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem low_trace (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.27) :
    2.325 ≤ q ∧ 12.459 < a+q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
    4.2 < u-leftSignal T (a+q) ∧ T (a+q) = u ∧ deriv (R (p.fit T)) u < 0 := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hm := active_cell ht hi.risk hq hc hh hn
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  obtain ⟨hgap,_,hd,_⟩ := passes hh hg ((first_risk_only hp hr hm hn).mpr hk')
  obtain ⟨hl,hy,hd',_⟩ := Tight.Short.clearance ht hp hk hi ha ho hq hu hc hv
  exact ⟨hl,hy,⟨hd.1,hd'.2⟩,hgap,
    Saving.trace_after_pass ht (by rw [hk];norm_num) hc.chosen hd.1 hv⟩

theorem risk_criterion (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) :
    PassOne T (R (p.fit T)) a q ↔
      ∀ u, Candidate T (R (p.fit T)) a q u → R (p.fit T) u < 0.27 := by
  refine ⟨fun h u hc => (h u hc).2.2.2,?_⟩
  intro h u hc
  have hv := h u hc
  obtain ⟨hl,_,hd,hgap,_⟩ := low_trace ht hp hk hi ha ho hq hu hc hv
  exact ⟨hgap,by linarith only [hl],⟨hd.1,by linarith only [hd.2]⟩,hv⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasFrames -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Rapid Gain.Rapid.FareGrid.After
set_option maxHeartbeats 29000000
set_option maxRecDepth 49000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ}

def Risk80 (p : Parameters) : Prop :=
  ∀ s < 80, ∀ i j k : ℕ, (j,i,k) ∈ cells s true → 27 ≤ k →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ y v, ¬ Necessary p false s i j k m L β ξ c y v

theorem remaining_iff_risk80 (hp : p.σ=5) :
    Remaining p false ↔ Risk80 p := by
  rw [Below.remaining_iff_before80 hp]
  constructor
  · intro h s hs i j k hm hk
    exact h s hs i j k hm (fun hf => (not_lt_of_ge hk) hf.2.2.2.2)
  intro h s hs i j k hm hx m L β ξ c hr y v hn
  rcases lt_or_ge k 27 with hk|hk
  · exact hx ((first_exact i j k).mpr ((first_risk_only hp hr hm hn).mpr hk))
  exact h s hs i j k hm hk m L β ξ c hr y v hn

structure Frame (s i j k : ℕ) : Prop where
  lo : 93 ≤ j
  hi : j ≤ 217
  ample : 8400 < exactGap i j
  left : j+76 ≤ i
  right : i ≤ j+187
  limit : 400*k+(i-j)*(i-j) < intercept s+(j+1)*(j+1)

theorem early_frame (hp : p.σ=5) (he : EarlyBand s b)
    (hg : Key true s b i j k) (hn : check p true s b i j k) : Frame s i j k := by
  have hs : s < 22 := by unfold EarlyBand at he;omega
  obtain ⟨hm,hj,hl,_,_⟩ := firstOK_true hg
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hu : j ≤ 217 := by
    have h₁ := hh.early (by omega)
    unfold node at h₁
    have hx : (j:ℝ) < 218 := by linarith only [h₁]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have hd : i ≤ j+187 := by
    have h' := Calc.Ray.length_limit hp (pack hg.2.1) hh
    unfold lengthMilli at h'
    split_ifs at h' <;> omega
  refine ⟨hj,hu,by unfold exactGap;omega,hl,hd,?_⟩
  have h := (Finset.mem_Ico.mp hg.2.2.2.2.2.1).2.trans_le Fee.last_le
  rw [FineGate.hi,if_pos rfl] at h
  have he' := (lt_min_iff.mp h).1
  unfold upperN at he'
  rw [Nat.sub_eq_zero_of_le (by omega : j ≤ i+1),Nat.add_zero] at he'
  dsimp only at he'
  have hf : riskUnits s j ≤ intercept s := min_le_left _ _
  omega

variable {a A d D f F J M : ℕ}
def Block (a A d D f F : ℕ) : Prop :=
  ∀ {p : Parameters} {s b i j k : ℕ}, p.σ=5 → Key true s b i j k → check p true s b i j k →
    Frame s i j k → a ≤ s → s ≤ A → d ≤ i-j → i-j ≤ D → f ≤ k → k ≤ F → False

theorem at_least (h : Frame s i j k) (hs : s ≤ A) (hd : d ≤ i-j) (hf : f ≤ k)
    (hJ : J ≤ 93 ∨ intercept A + J*J ≤ 400*f+d*d) : J ≤ j := by
  rcases hJ with hJ|hJ
  · exact hJ.trans h.lo
  by_contra! h'
  have hc : intercept s ≤ intercept A := by unfold intercept;split_ifs <;> omega
  have hx := Nat.mul_le_mul (show j+1 ≤ J by omega) (show j+1 ≤ J by omega)
  have hy := Nat.mul_le_mul hd hd
  have hz := h.limit
  omega

theorem use_block (h : Clear (10000+250*a+25*J) (10000+250*A+25*217) d D f F M)
    (hJ : J ≤ 93 ∨ intercept A + J*J ≤ 400*f+d*d)
    (hM : M ≤ 8401 ∨ (M+9 ≤ 50*d+41*J ∧ M+10 ≤ 50*d+40*max 120 J)) :
    Block a A d D f F := by
  intro p s b i j k hp _ hn hw hs hS hd hD hf hF
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hj := at_least hw hS hd hf hJ
  have hl := hw.left
  have hu := hw.hi
  have hg : M ≤ exactGap i j := by
    rcases hM with hM|⟨hM,hN⟩
    · exact hM.trans hw.ample
    unfold exactGap
    split <;> omega
  exact h hp (by omega) (by have := hw.right;omega) hg
    (by unfold Gain.Rapid.radius;omega) (by unfold Gain.Rapid.radius;omega) hd hD hf hF hh

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasFences -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
open Tight.Dense
open Gain.Rapid.FareGrid.After (exactGap)
set_option maxHeartbeats 26000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w a lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (a i j : ℕ) : ℕ :=
  if a=7 then
    if j<101 ∨ (j+81 ≤ i ∧ narrowSpan i j < 8800) then 25
    else if j+85 ≤ i ∧ narrowSpan i j < 9000 then 23 else 0
  else if a=5 then
    if j<105 ∨ (j+81 ≤ i ∧ narrowSpan i j < 8800) then 23
    else if j+85 ≤ i ∧ narrowSpan i j < 9000 then 22 else 0
  else if j<104 ∨ (j+77 ≤ i ∧ narrowSpan i j < 8600) then 23
  else if j+81 ≤ i ∧ narrowSpan i j < 8800 then 22 else 0

def cap (a i j : ℕ) :=
  min (ask a i j + 1)
      ((intercept a+399+(j+1)*(j+1)-(i-j)*(i-j))/400)

def ValidAt (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin a ∧ 0 < t.z ∧
    Certified (25*(origin a-w)) (25*(origin a+t.l)) t.z ∧
    t.f ≤ Tight.Dense.score t.z (i+b)

def Enough (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ cap a i j ≤ narrowSpan i j ^ 2 * t.f / (40000*Wits.Gaussian.V14.Outer.Gap.unit)

def PaidAt (a b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, ValidAt a b w i t) ∧
  ∀ u : Fin 27, let j := 93 + u.val
                j+76 ≤ i → 8400 < narrowSpan i j → 22 < cap a i j →
                ∃ t ∈ xs, Enough a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (ValidAt a b w i t) := by unfold ValidAt;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Enough a i j t) := by unfold Enough;infer_instance
instance (a b w i : ℕ) (xs : List Mark) : Decidable (PaidAt a b w i xs) := by
  unfold PaidAt
  infer_instance

def Coverage (a b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, PaidAt a b w i xs

theorem join {x : ℕ} (hl : Coverage a b w lo x) (hr : Coverage a b w (x+1) hi) :
    Coverage a b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem certify (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), PaidAt a b w (lo+u.val) (f (lo+u.val))) :
    Coverage a b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

theorem charge (hp : p.σ=5) (hs : a ≤ s) (hc : intercept s ≤ intercept a)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hf : Frame s i j k) (hk : 22 ≤ k) (hu : j ≤ 119) (hi : i ≤ 212)
    (ht : Coverage a b w 169 212) (hn : Necessary p true s i j k m L β ξ e y v) :
    ask a i j < k := by
  by_contra! hx
  have hL := hf.left
  have hj := hf.lo
  have hg : 8400 < narrowSpan i j := by
    have ha := hf.ample
    unfold exactGap at ha
    rw [if_pos (by omega : j < 120)] at ha
    exact ha
  have hv : k < cap a i j := by
    have hl := hf.limit
    unfold cap
    omega
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hi
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hL hg (lt_of_le_of_lt hk hv)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Tight.Dense.mass hp hw hm hmass).trans (north hp hs hj' hm')
  apply Tight.Dense.reject hb hM hz hu _ hn
  unfold Tight.Dense.radius
  exact hv.trans_le (hq.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ he)))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
end
end

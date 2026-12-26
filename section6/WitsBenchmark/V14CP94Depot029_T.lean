/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot028_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHigh556Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High556
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_599_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High556
end

/- V14NewRapidHigh558Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High558
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_605_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High558
end

/- V14NewRapidHigh541Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High541
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_611_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High541
end

/- V14NewRapidHigh579Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High579
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_617_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High579
end

/- V14NewRapidHighNextReceipts -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_618_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high548 : Quote := ⟨54,48,31,1106804644422573056,248608714460331619,678,359,68,105898025150340399104⟩
theorem high548_ok : Good high548 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_618_use_entries (q:=high548) (h:=640) (by decide +kernel) Acc.High548.trialOK_here Acc.High548.pricing⟩


def high556 : Quote := ⟨55,36,24,1452681095804627200,183950061384839332,647,363,62,117035417677800275968⟩
theorem high556_ok : Good high556 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_618_use_entries (q:=high556) (h:=610) (by decide +kernel) Acc.High556.trialOK_here Acc.High556.pricing⟩


def high558 : Quote := ⟨55,38,23,1567973246265312000,183992347357340406,652,362,63,114145802919501070336⟩
theorem high558_ok : Good high558 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_618_use_entries (q:=high558) (h:=615) (by decide +kernel) Acc.High558.trialOK_here Acc.High558.pricing⟩


def high541 : Quote := ⟨54,41,25,1452681095804627200,211958402993498171,663,362,65,114145802919501070336⟩
theorem high541_ok : Good high541 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_618_use_entries (q:=high541) (h:=625) (by decide +kernel) Acc.High541.trialOK_here Acc.High541.pricing⟩


def high579 : Quote := ⟨57,29,17,2029141848108050688,115408360955028963,621,365,57,123035951856966811648⟩
theorem high579_ok : Good high579 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_618_use_entries (q:=high579) (h:=585) (by decide +kernel) Acc.High579.trialOK_here Acc.High579.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighNextShort -/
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
private def p94_619_small84 : Gain.Early.Band := ⟨84,35,4000,4000,24080001⟩
private theorem p94_619_small84_ok : Gain.Early.Paid p94_619_small84 := by decide +kernel

private theorem p94_619_nearBound27_76 : FirstGrid.Region FirstGrid.band30 high579 27 35075 39000 90 := by decide +kernel
private theorem p94_619_nearBound27_91 : FirstGrid.Region FirstGrid.band91 high579 27 35075 39000 114 := by decide +kernel
private theorem p94_619_nearBound27_115 : FirstGrid.Region FirstGrid.band115 high579 27 35075 39000 125 := by decide +kernel

theorem near27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 30)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1140 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h90 : i-j ≤ 90
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high579_ok p94_619_nearBound27_76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 30 by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high579_ok p94_619_nearBound27_91 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1140 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high579_ok p94_619_nearBound27_115 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
    (show k < 35 by omega) hn

private theorem p94_619_nearBound30_76 : FirstGrid.Region FirstGrid.band32 high560 30 35075 39000 90 := by decide +kernel
private theorem p94_619_nearBound30_91 : FirstGrid.Region FirstGrid.band91 high560 30 35075 39000 114 := by decide +kernel
private theorem p94_619_nearBound30_115 : FirstGrid.Region FirstGrid.band115 high560 30 35075 39000 125 := by decide +kernel

theorem near30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 32)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h90 : i-j ≤ 90
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid32 high560_ok p94_619_nearBound30_76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 32 by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high560_ok p94_619_nearBound30_91 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  have hg : 1120 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high560_ok p94_619_nearBound30_115 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
    (show k < 35 by omega) hn

private theorem p94_619_nearBound32_76 : FirstGrid.Region FirstGrid.band34 high560 32 35075 39000 85 := by decide +kernel
private theorem p94_619_nearBound32_86 : FirstGrid.Region p94_619_small84 high560 32 35075 39000 90 := by decide +kernel
private theorem p94_619_nearBound32_91 : FirstGrid.Region FirstGrid.band91 high560 32 35075 39000 114 := by decide +kernel
private theorem p94_619_nearBound32_115 : FirstGrid.Region FirstGrid.band115 high560 32 35075 39000 125 := by decide +kernel

theorem near32 (hp : p.σ=5) (hk : 32 ≤ k) (hu : k < 34)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h85 : i-j ≤ 85
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid34 high560_ok p94_619_nearBound32_76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 34 by omega) hn
  by_cases h90 : i-j ≤ 90
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_619_small84_ok high560_ok p94_619_nearBound32_86 hg (by omega) hi hr hR
      (show 84 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high560_ok p94_619_nearBound32_91 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  have hg : 1120 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high560_ok p94_619_nearBound32_115 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
    (show k < 35 by omega) hn

private theorem p94_619_nearBound34_76 : FirstGrid.Region FirstGrid.band35 high560 34 35075 39000 85 := by decide +kernel
private theorem p94_619_nearBound34_86 : FirstGrid.Region p94_619_small84 high560 34 35075 39000 90 := by decide +kernel
private theorem p94_619_nearBound34_91 : FirstGrid.Region FirstGrid.band91 high560 34 35075 39000 114 := by decide +kernel
private theorem p94_619_nearBound34_115 : FirstGrid.Region FirstGrid.band115 high560 34 35075 39000 125 := by decide +kernel

theorem near34 (hp : p.σ=5) (hk : 34 ≤ k) (hu : k < 35)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h85 : i-j ≤ 85
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid35 high560_ok p94_619_nearBound34_76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  by_cases h90 : i-j ≤ 90
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_619_small84_ok high560_ok p94_619_nearBound34_86 hg (by omega) hi hr hR
      (show 84 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1120 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid91 high560_ok p94_619_nearBound34_91 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  have hg : 1120 ≤ spanGap i j := by omega
  exact FirstGrid.reject hp FirstGrid.paid115 high560_ok p94_619_nearBound34_115 hg (by omega) hi hr hR
    (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
    (show k < 35 by omega) hn

private theorem p94_619_nearBound35_76 : Gain.Rapid.Band high556 35 35075 39000 1900 2475 1687 := by decide +kernel
private theorem p94_619_nearBound35_100 : Gain.Rapid.Band high556 35 35075 39000 2500 2775 1438 := by decide +kernel
private theorem p94_619_nearBound35_112 : Gain.Rapid.Band high556 35 35075 39000 2800 2900 1335 := by decide +kernel
private theorem p94_619_nearBound35_117 : Gain.Rapid.Band high556 35 35075 39000 2925 2925 1295 := by decide +kernel
private theorem p94_619_nearBound35_118 : Gain.Rapid.Band high572 35 35075 39000 2950 3025 1288 := by decide +kernel
private theorem p94_619_nearBound35_122 : Gain.Rapid.Band high572 35 35075 39000 3050 3050 1258 := by decide +kernel
private theorem p94_619_nearBound35_123 : Gain.Rapid.Band high596 35 35075 39000 3075 3125 1251 := by decide +kernel

theorem near35 (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 37)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h99 : i-j ≤ 99
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_619_nearBound35_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h111 : i-j ≤ 111
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_619_nearBound35_100 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_619_nearBound35_112 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high556_ok p94_619_nearBound35_117 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high572_ok p94_619_nearBound35_118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high572_ok p94_619_nearBound35_122 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1180 ≤ spanGap i j := corner (d:=123) (t:=142) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high596_ok p94_619_nearBound35_123 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextHigh -/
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
private theorem p94_620_nearBound37_76 : Gain.Rapid.Band high558 37 35075 39000 1900 2600 1756 := by decide +kernel
private theorem p94_620_nearBound37_105 : Gain.Rapid.Band high558 37 35075 39000 2625 2975 1455 := by decide +kernel
private theorem p94_620_nearBound37_120 : Gain.Rapid.Band high558 37 35075 39000 3000 3125 1331 := by decide +kernel

theorem near37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h104 : i-j ≤ 104
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high558_ok p94_620_nearBound37_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h119 : i-j ≤ 119
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high558_ok p94_620_nearBound37_105 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high558_ok p94_620_nearBound37_120 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private theorem p94_620_nearBound39_76 : Gain.Rapid.Band high541 39 35075 39000 1900 2625 1857 := by decide +kernel
private theorem p94_620_nearBound39_106 : Gain.Rapid.Band high541 39 35075 39000 2650 2975 1536 := by decide +kernel
private theorem p94_620_nearBound39_120 : Gain.Rapid.Band high541 39 35075 39000 3000 3125 1416 := by decide +kernel

theorem near39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 42)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h105 : i-j ≤ 105
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high541_ok p94_620_nearBound39_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h119 : i-j ≤ 119
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high541_ok p94_620_nearBound39_106 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  have hg : 1080 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high541_ok p94_620_nearBound39_120 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 41 by omega) (by simp) hn

private theorem p94_620_nearBound42_76 : Gain.Rapid.Band high548 42 35075 39000 1900 2600 2083 := by decide +kernel
private theorem p94_620_nearBound42_105 : Gain.Rapid.Band high548 42 35075 39000 2625 2900 1751 := by decide +kernel
private theorem p94_620_nearBound42_117 : Gain.Rapid.Band high548 42 35075 39000 2925 3000 1637 := by decide +kernel
private theorem p94_620_nearBound42_121 : Gain.Rapid.Band high548 42 35075 39000 3025 3025 1602 := by decide +kernel
private theorem p94_620_nearBound42_122 : Gain.Rapid.Band high550 42 35075 39000 3050 3125 1593 := by decide +kernel

theorem near42 (hp : p.σ=5) (hk : 42 ≤ k) (hu : k < 49)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1080 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h104 : i-j ≤ 104
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_620_nearBound42_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_620_nearBound42_105 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_620_nearBound42_117 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1080 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high548_ok p94_620_nearBound42_121 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := corner (d:=122) (t:=151) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high550_ok p94_620_nearBound42_122 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 48 by omega) (by simp) hn

private theorem p94_620_nearBound49_76 : Gain.Rapid.Band high500 49 35075 39000 1900 2500 2414 := by decide +kernel
private theorem p94_620_nearBound49_101 : Gain.Rapid.Band high500 49 35075 39000 2525 2800 2099 := by decide +kernel
private theorem p94_620_nearBound49_113 : Gain.Rapid.Band high500 49 35075 39000 2825 2900 1969 := by decide +kernel
private theorem p94_620_nearBound49_117 : Gain.Rapid.Band high600 49 35075 39000 2925 3125 1929 := by decide +kernel

theorem near49 (hp : p.σ=5) (hk : 49 ≤ k) (hu : k < 60)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h100 : i-j ≤ 100
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_620_nearBound49_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_620_nearBound49_101 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high500_ok p94_620_nearBound49_113 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=117) (t:=156) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high600_ok p94_620_nearBound49_117 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

private theorem p94_620_nearBound60_76 : Gain.Rapid.Band high51 60 35075 39000 1900 2825 2960 := by decide +kernel
private theorem p94_620_nearBound60_114 : Gain.Rapid.Band high51 60 35075 39000 2850 3125 2454 := by decide +kernel

theorem near60 (hp : p.σ=5) (hk : 60 ≤ k) (hu : k < 80)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high51_ok p94_620_nearBound60_76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  have hg : 1000 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high51_ok p94_620_nearBound60_114 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn

private theorem p94_620_nearBound80_76 : Gain.Rapid.Band high104 80 35075 39000 1900 3125 3565 := by decide +kernel

theorem near80 (hp : p.σ=5) (hk : 80 ≤ k) (hu : k < 105)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hm : 1000 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 125)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hg : 1000 ≤ spanGap i j := by omega
  exact Gain.Rapid.exclude hp high104_ok p94_620_nearBound80_76 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 104 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextPressure -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_621_shortTile (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hb : β ≤ 0.20)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ lowerRisk z l u h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact coarse hc hm hz hl hi hu hj (Or.inl hb) hr hk (fromCell hn)



private theorem p94_621_firstPrice (hj : j ≤ h) (hi : l ≤ i) (hk : 27 ≤ k)
    (hx : 8800+(h+1)*(h+1) ≤ 400*27+(l-h)*(l-h))
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  omega


private theorem p94_621_tile2000_48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 114) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 0 ≤ spanGap i j) (_ht : spanGap i j < 2000) (_hk : 27 ≤ k) (_he : k < 160)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=46) (n:=0) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h155 : i ≤ 155
  · exact p94_621_shortTile (l:=124) (u:=155) (K:=55) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h182 : i ≤ 182
  · exact p94_621_shortTile (l:=156) (u:=182) (K:=51) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h199 : i ≤ 199
  · exact p94_621_shortTile (l:=183) (u:=199) (K:=44) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact p94_621_shortTile (l:=200) (u:=209) (K:=37) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h215 : i ≤ 215
  · exact p94_621_shortTile (l:=210) (u:=215) (K:=33) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h219 : i ≤ 219
  · exact p94_621_shortTile (l:=216) (u:=219) (K:=30) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_621_firstPrice (l:=220) hh (by omega) _hk (by decide) hn

private theorem p94_621_tile2000_115 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 115 ≤ j) (hh : j ≤ 129) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 0 ≤ spanGap i j) (_ht : spanGap i j < 2000) (_hk : 27 ≤ k) (_he : k < 160)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h220 : i ≤ 220
  · exact p94_621_shortTile (l:=191) (u:=220) (K:=55) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact p94_621_shortTile (l:=221) (u:=235) (K:=44) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact p94_621_shortTile (l:=236) (u:=243) (K:=36) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h248 : i ≤ 248
  · exact p94_621_shortTile (l:=244) (u:=248) (K:=32) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h251 : i ≤ 251
  · exact p94_621_shortTile (l:=249) (u:=251) (K:=29) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_621_firstPrice (l:=252) hh (by omega) _hk (by decide) hn

private theorem p94_621_tile2000_130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 132) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 0 ≤ spanGap i j) (_ht : spanGap i j < 2000) (_hk : 27 ≤ k) (_he : k < 160)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=73) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h231 : i ≤ 231
  · exact p94_621_shortTile (l:=206) (u:=231) (K:=53) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact p94_621_shortTile (l:=232) (u:=243) (K:=42) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h250 : i ≤ 250
  · exact p94_621_shortTile (l:=244) (u:=250) (K:=35) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h255 : i ≤ 255
  · exact p94_621_shortTile (l:=251) (u:=255) (K:=31) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_621_shortTile (l:=256) (u:=257) (K:=28) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem floor (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 48 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 0 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 160) (hn : Necessary p false s i j k m L β ξ c y w) :
    133 ≤ j := by
  by_contra! ht
  have ht' : spanGap i j < 2000 := by unfold spanGap; omega
  by_cases h114 : j ≤ 114
  · exact p94_621_tile2000_48 hp hc hs (by omega) h114 hd hu hg ht' hk he hn
  by_cases h129 : j ≤ 129
  · exact p94_621_tile2000_115 hp hc hs (by omega) h129 hd hu hg ht' hk he hn
  by_cases h132 : j ≤ 132
  · exact p94_621_tile2000_130 hp hc hs (by omega) h132 hd hu hg ht' hk he hn
  omega

private theorem p94_621_tile1000_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 152) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 0 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : 27 ≤ k) (_he : k < 160)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h223 : i ≤ 223
  · exact p94_621_shortTile (l:=209) (u:=223) (K:=73) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact p94_621_shortTile (l:=224) (u:=229) (K:=68) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_621_shortTile (l:=230) (u:=230) (K:=66) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_621_tile1000_153 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 153 ≤ j) (hh : j ≤ 155) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 0 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : 27 ≤ k) (_he : k < 160)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=82) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact p94_621_shortTile (l:=229) (u:=231) (K:=70) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem gap1000 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 0 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 160) (hn : Necessary p false s i j k m L β ξ c y w) :
    1000 ≤ spanGap i j := by
  by_contra! ht
  have ht' := ht
  by_cases h152 : j ≤ 152
  · exact p94_621_tile1000_133 hp hc hs (by omega) h152 hd hu hg ht' hk he hn
  by_cases h155 : j ≤ 155
  · exact p94_621_tile1000_153 hp hc hs (by omega) h155 hd hu hg ht' hk he hn
  unfold spanGap at ht
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
end

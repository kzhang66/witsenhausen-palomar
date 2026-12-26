/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60FromGate
public import WitsBenchmark.V14NewRapidRows60UpperQuotes
public import WitsBenchmark.V14NewRapidRows60Gain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem offset60_55zone10 : Gain.Rows60Rapid.Band high980 55 28275 35000 250 1700 3567 := by decide +kernel
private theorem offset60_55zone69 : Gain.Rows60Rapid.Band high980 55 28275 35000 1725 2650 2456 := by decide +kernel
private def offset60_55cut500 : Gain.Quote := {high500 with k := 57}
private theorem offset60_55cut500_ok : Gain.Good offset60_55cut500 := limit_quote high500_ok (k:=57) (by decide)
private theorem offset60_55zone107 : Gain.Rows60Rapid.Band offset60_55cut500 55 28275 35000 2675 3275 1979 := by decide +kernel
private def offset60_55cut600 : Gain.Quote := {high600 with k := 57}
private theorem offset60_55cut600_ok : Gain.Good offset60_55cut600 := limit_quote high600_ok (k:=57) (by decide)
private theorem offset60_55zone132 : Gain.Rows60Rapid.Band offset60_55cut600 55 28275 35000 3300 3500 1739 := by decide +kernel

theorem offset60_55 (hp : p.σ=5) (hk : 55 ≤ k) (hu : k < 58)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 960 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 140)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h68 : i-j ≤ 68
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high980_ok offset60_55zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high980_ok offset60_55zone69 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=107) (t:=157) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_55cut500_ok offset60_55zone107 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=132) (t:=174) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_55cut600_ok offset60_55zone132 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 57 by omega) (by simp) hn

private theorem offset60_51zone10 : Gain.Rows60Rapid.Band high981 51 28275 35000 250 1525 3467 := by decide +kernel
private theorem offset60_51zone62 : Gain.Rows60Rapid.Band high981 51 28275 35000 1550 2375 2470 := by decide +kernel
private theorem offset60_51zone96 : Gain.Rows60Rapid.Band high981 51 28275 35000 2400 2750 2018 := by decide +kernel
private def offset60_51cut500 : Gain.Quote := {high500 with k := 54}
private theorem offset60_51cut500_ok : Gain.Good offset60_51cut500 := limit_quote high500_ok (k:=54) (by decide)
private theorem offset60_51zone111 : Gain.Rows60Rapid.Band offset60_51cut500 51 28275 35000 2775 2925 1857 := by decide +kernel
private def offset60_51cut600 : Gain.Quote := {high600 with k := 54}
private theorem offset60_51cut600_ok : Gain.Good offset60_51cut600 := limit_quote high600_ok (k:=54) (by decide)
private theorem offset60_51zone118 : Gain.Rows60Rapid.Band offset60_51cut600 51 28275 35000 2950 3625 1789 := by decide +kernel

theorem offset60_51 (hp : p.σ=5) (hk : 51 ≤ k) (hu : k < 55)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 980 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 145)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=111) (t:=154) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_51cut500_ok offset60_51zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=118) (t:=159) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_51cut600_ok offset60_51zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 54 by omega) (by simp) hn

private def offset60_50cut981 : Gain.Quote := {high981 with k := 50}
private theorem offset60_50cut981_ok : Gain.Good offset60_50cut981 := limit_quote high981_ok (k:=50) (by decide)
private theorem offset60_50zone10 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 250 1525 3330 := by decide +kernel
private theorem offset60_50zone62 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 1550 2375 2343 := by decide +kernel
private theorem offset60_50zone96 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 2400 2750 1903 := by decide +kernel
private def offset60_50cut500 : Gain.Quote := {high500 with k := 50}
private theorem offset60_50cut500_ok : Gain.Good offset60_50cut500 := limit_quote high500_ok (k:=50) (by decide)
private theorem offset60_50zone111 : Gain.Rows60Rapid.Band offset60_50cut500 50 28275 35000 2775 2925 1748 := by decide +kernel
private def offset60_50cut600 : Gain.Quote := {high600 with k := 50}
private theorem offset60_50cut600_ok : Gain.Good offset60_50cut600 := limit_quote high600_ok (k:=50) (by decide)
private theorem offset60_50zone118 : Gain.Rows60Rapid.Band offset60_50cut600 50 28275 35000 2950 3675 1682 := by decide +kernel

theorem offset60_50 (hp : p.σ=5) (hk : 50 ≤ k) (hu : k < 51)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 147)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut500_ok offset60_50zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=118) (t:=158) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_50cut600_ok offset60_50zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 50 by omega) (by simp) hn

private theorem offset60_48zone10 : Gain.Rows60Rapid.Band high982 48 28275 35000 250 1425 3295 := by decide +kernel
private theorem offset60_48zone58 : Gain.Rows60Rapid.Band high982 48 28275 35000 1450 2350 2372 := by decide +kernel
private theorem offset60_48zone95 : Gain.Rows60Rapid.Band high982 48 28275 35000 2375 2825 1885 := by decide +kernel
private theorem offset60_48zone114 : Gain.Rows60Rapid.Band high982 48 28275 35000 2850 3000 1692 := by decide +kernel
private def offset60_48cut600 : Gain.Quote := {high600 with k := 49}
private theorem offset60_48cut600_ok : Gain.Good offset60_48cut600 := limit_quote high600_ok (k:=49) (by decide)
private theorem offset60_48zone121 : Gain.Rows60Rapid.Band offset60_48cut600 48 28275 35000 3025 3725 1629 := by decide +kernel

theorem offset60_48 (hp : p.σ=5) (hk : 48 ≤ k) (hu : k < 50)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 149)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h57 : i-j ≤ 57
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h94 : i-j ≤ 94
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone58 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone95 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=121) (t:=158) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_48cut600_ok offset60_48zone121 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 49 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

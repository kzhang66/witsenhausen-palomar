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
private def offset60_58cut451 : Gain.Quote := {high451 with k := 64}
private theorem offset60_58cut451_ok : Gain.Good offset60_58cut451 := limit_quote high451_ok (k:=64) (by decide)
private theorem offset60_58zone10 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 250 950 3789 := by decide +kernel
private theorem offset60_58zone39 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 975 1475 3173 := by decide +kernel
private theorem offset60_58zone60 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1500 1800 2802 := by decide +kernel
private theorem offset60_58zone73 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1825 1950 2601 := by decide +kernel
private theorem offset60_58zone79 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1975 2025 2514 := by decide +kernel
private theorem offset60_58zone82 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 2050 2075 2473 := by decide +kernel
private def offset60_58cut51 : Gain.Quote := {high51 with k := 64}
private theorem offset60_58cut51_ok : Gain.Good offset60_58cut51 := limit_quote high51_ok (k:=64) (by decide)
private theorem offset60_58zone84 : Gain.Rows60Rapid.Band offset60_58cut51 58 28275 35000 2100 2675 2446 := by decide +kernel
private def offset60_58cut50 : Gain.Quote := {high50 with k := 64}
private theorem offset60_58cut50_ok : Gain.Good offset60_58cut50 := limit_quote high50_ok (k:=64) (by decide)
private theorem offset60_58zone108 : Gain.Rows60Rapid.Band offset60_58cut50 58 28275 35000 2700 3375 2152 := by decide +kernel

theorem offset60_58 (hp : p.σ=5) (hk : 58 ≤ k) (hu : k < 65)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 900 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 135)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h38 : i-j ≤ 38
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone39 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone60 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone73 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone79 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone82 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=84) (t:=146) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_58cut51_ok offset60_58zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=108) (t:=161) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_58cut50_ok offset60_58zone108 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 64 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below

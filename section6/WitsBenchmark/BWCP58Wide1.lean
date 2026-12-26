/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWBeat
public import WitsBenchmark.V14CP57Band

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain Gain.Rows60Rapid.FirstGrid
set_option maxHeartbeats 85000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {i k : ℕ} {y w : ℝ}
variable {s b : ℕ}

private theorem split1 (hs : s ≤ 1) (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h60 : Clear s b 101 161 170 34)
    (h70 : Clear s b 101 171 177 30)
    (h77 : Clear s b 101 178 178 28)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  unfold spanGap at hg
  have hu := dual_bound hs (le_refl 101) (by omega) hn
  rw [show topRisk 1 + (101+1)*(101+1) = 16804 by decide] at hu
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact h60 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact h70 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 178
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact h77 hp (by omega) h (by omega) hn
  have hm := Nat.mul_le_mul (show 78 ≤ i-101 by omega) (show 78 ≤ i-101 by omega)
  omega

private def H1D60 : Early.Band := ⟨60,34,4442,3602,19515213⟩
private theorem raisedH1D60 : Early.Rows40Advanced.Raised H1D60 := BW.Fee.raised_of (by decide +kernel)

private def H1D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH1D70 : Early.Rows40Advanced.Raised H1D70 := BW.Fee.raised_of (by decide +kernel)

private def H1D77 : Early.Band := ⟨77,28,5343,2995,0⟩
private theorem raisedH1D77 : Early.Rows40Advanced.Raised H1D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS1B5 : Room 1 5 101 90 360 7937 14034 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B5L60 : Clear 1 5 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B5L70 : Clear 1 5 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B5L77 : Clear 1 5 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 5:ℝ)/40) (span 1 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split1 (by decide) hp hk hg clearS1B5L60 clearS1B5L70 clearS1B5L77

private theorem roomS1B7 : Room 1 7 101 152 322 11339 14050 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B7L60 : Clear 1 7 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B7L70 : Clear 1 7 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B7L77 : Clear 1 7 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 7:ℝ)/40) (span 1 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split1 (by decide) hp hk hg clearS1B7L60 clearS1B7L70 clearS1B7L77

private theorem roomS1B10 : Room 1 10 101 162 332 16593 14103 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B10L60 : Clear 1 10 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B10L70 : Clear 1 10 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B10L77 : Clear 1 10 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 10:ℝ)/40) (span 1 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split1 (by decide) hp hk hg clearS1B10L60 clearS1B10L70 clearS1B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

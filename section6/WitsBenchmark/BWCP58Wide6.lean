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

private theorem split6 (hs : s ≤ 6) (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h60 : Clear s b 101 161 170 35)
    (h70 : Clear s b 101 171 177 31)
    (h77 : Clear s b 101 178 181 29)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  unfold spanGap at hg
  have hu := dual_bound hs (le_refl 101) (by omega) hn
  rw [show topRisk 6 + (101+1)*(101+1) = 17204 by decide] at hu
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact h60 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact h70 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 181
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact h77 hp (by omega) h (by omega) hn
  have hm := Nat.mul_le_mul (show 81 ≤ i-101 by omega) (show 81 ≤ i-101 by omega)
  omega

private def H6D60 : Early.Band := ⟨60,35,4205,3805,20595481⟩
private theorem raisedH6D60 : Early.Rows40Advanced.Raised H6D60 := BW.Fee.raised_of (by decide +kernel)

private def H6D70 : Early.Band := ⟨70,31,5122,3124,0⟩
private theorem raisedH6D70 : Early.Rows40Advanced.Raised H6D70 := BW.Fee.raised_of (by decide +kernel)

private def H6D77 : Early.Band := ⟨77,29,5331,3002,0⟩
private theorem raisedH6D77 : Early.Rows40Advanced.Raised H6D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS6B5 : Room 6 5 101 147 317 9901 14354 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B5L60 : Clear 6 5 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B5L70 : Clear 6 5 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B5L77 : Clear 6 5 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 5:ℝ)/40) (span 6 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split6 (by decide) hp hk hg clearS6B5L60 clearS6B5L70 clearS6B5L77

private theorem roomS6B7 : Room 6 7 101 159 329 14581 14450 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B7L60 : Clear 6 7 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B7L70 : Clear 6 7 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B7L77 : Clear 6 7 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 7:ℝ)/40) (span 6 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split6 (by decide) hp hk hg clearS6B7L60 clearS6B7L70 clearS6B7L77

private theorem roomS6B10 : Room 6 10 101 169 339 22135 14655 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B10L60 : Clear 6 10 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B10L70 : Clear 6 10 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B10L77 : Clear 6 10 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 10:ℝ)/40) (span 6 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split6 (by decide) hp hk hg clearS6B10L60 clearS6B10L70 clearS6B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

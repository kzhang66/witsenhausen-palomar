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

private def H5D60 : Early.Band := ⟨60,35,4243,3771,22025649⟩
private theorem raisedH5D60 : Early.Rows40Advanced.Raised H5D60 := BW.Fee.raised_of (by decide +kernel)

private def H5D70 : Early.Band := ⟨70,31,5122,3124,0⟩
private theorem raisedH5D70 : Early.Rows40Advanced.Raised H5D70 := BW.Fee.raised_of (by decide +kernel)

private def H5D77 : Early.Band := ⟨77,29,5331,3002,0⟩
private theorem raisedH5D77 : Early.Rows40Advanced.Raised H5D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS5B5 : Room 5 5 101 146 316 9474 14291 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B5L60 : Clear 5 5 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B5L70 : Clear 5 5 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B5L77 : Clear 5 5 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 5:ℝ)/40) (span 5 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split6 (by decide) hp hk hg clearS5B5L60 clearS5B5L70 clearS5B5L77

private theorem roomS5B7 : Room 5 7 101 158 328 13867 14364 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B7L60 : Clear 5 7 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B7L70 : Clear 5 7 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B7L77 : Clear 5 7 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 7:ℝ)/40) (span 5 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split6 (by decide) hp hk hg clearS5B7L60 clearS5B7L70 clearS5B7L77

private theorem roomS5B10 : Room 5 10 101 168 338 20894 14539 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B10L60 : Clear 5 10 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B10L70 : Clear 5 10 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B10L77 : Clear 5 10 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 10:ℝ)/40) (span 5 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split6 (by decide) hp hk hg clearS5B10L60 clearS5B10L70 clearS5B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

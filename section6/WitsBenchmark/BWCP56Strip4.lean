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

private def H4D60 : Early.Band := ⟨60,34,4299,3722,14133265⟩
private theorem raisedH4D60 : Early.Rows40Advanced.Raised H4D60 := BW.Fee.raised_of (by decide +kernel)

private def H4D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH4D70 : Early.Rows40Advanced.Raised H4D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS4B5 : Room 4 5 101 144 314 9065 14232 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B5L60 : Clear 4 5 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B5
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B5L70 : Clear 4 5 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B5
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 5:ℝ)/40) (span 4 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS4B5L60 clearS4B5L70

private theorem roomS4B7 : Room 4 7 101 156 326 13187 14281 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B7L60 : Clear 4 7 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B7
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B7L70 : Clear 4 7 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B7
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 7:ℝ)/40) (span 4 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS4B7L60 clearS4B7L70

private theorem roomS4B10 : Room 4 10 101 166 336 19724 14422 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B10L60 : Clear 4 10 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B10
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B10L70 : Clear 4 10 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B10
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 10:ℝ)/40) (span 4 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS4B10L60 clearS4B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

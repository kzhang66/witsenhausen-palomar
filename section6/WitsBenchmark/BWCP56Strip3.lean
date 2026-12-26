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

private def H3D60 : Early.Band := ⟨60,34,4374,3658,16955965⟩
private theorem raisedH3D60 : Early.Rows40Advanced.Raised H3D60 := BW.Fee.raised_of (by decide +kernel)

private def H3D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH3D70 : Early.Rows40Advanced.Raised H3D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS3B5 : Room 3 5 101 143 313 8673 14176 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B5L60 : Clear 3 5 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B5
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B5L70 : Clear 3 5 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B5
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 5:ℝ)/40) (span 3 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS3B5L60 clearS3B5L70

private theorem roomS3B7 : Room 3 7 101 155 325 12540 14197 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B7L60 : Clear 3 7 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B7
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B7L70 : Clear 3 7 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B7
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 7:ℝ)/40) (span 3 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS3B7L60 clearS3B7L70

private theorem roomS3B10 : Room 3 10 101 165 335 18619 14312 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B10L60 : Clear 3 10 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B10
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B10L70 : Clear 3 10 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B10
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 10:ℝ)/40) (span 3 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS3B10L60 clearS3B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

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

private def H2D60 : Early.Band := ⟨60,34,4431,3611,19101217⟩
private theorem raisedH2D60 : Early.Rows40Advanced.Raised H2D60 := BW.Fee.raised_of (by decide +kernel)

private def H2D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH2D70 : Early.Rows40Advanced.Raised H2D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS2B5 : Room 2 5 101 141 311 8297 14126 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B5L60 : Clear 2 5 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B5
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B5L70 : Clear 2 5 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B5
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 5:ℝ)/40) (span 2 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS2B5L60 clearS2B5L70

private theorem roomS2B7 : Room 2 7 101 153 323 11925 14122 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B7L60 : Clear 2 7 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B7
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B7L70 : Clear 2 7 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B7
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 7:ℝ)/40) (span 2 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS2B7L60 clearS2B7L70

private theorem roomS2B10 : Room 2 10 101 163 333 17577 14206 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B10L60 : Clear 2 10 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B10
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B10L70 : Clear 2 10 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B10
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 10:ℝ)/40) (span 2 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS2B10L60 clearS2B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

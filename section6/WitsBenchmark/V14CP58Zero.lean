/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP58Balance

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

private def H0D60 : Early.Band := ⟨60,34,4519,3541,22413185⟩
private theorem raisedH0D60 : Early.Rows40Advanced.Raised H0D60 := by decide +kernel

private def H0D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH0D70 : Early.Rows40Advanced.Raised H0D70 := by decide +kernel

private def H0D77 : Early.Band := ⟨77,28,5343,2995,0⟩
private theorem raisedH0D77 : Early.Rows40Advanced.Raised H0D77 := by decide +kernel

private theorem roomS0B5 : Budget 0 5 101 113 333 13995 := by decide +kernel

private theorem clearS0B5L60 : Flat 0 5 101 161 170 34 7763 := by
  apply flat_band (H:=H0D60) (by decide) raisedH0D60 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,by decide +kernel⟩
  · exact ⟨6339,1572,by decide +kernel⟩
  · exact ⟨6315,1544,by decide +kernel⟩
  · exact ⟨6290,1515,by decide +kernel⟩
  · exact ⟨6266,1488,by decide +kernel⟩
  · exact ⟨6242,1461,by decide +kernel⟩
  · exact ⟨6217,1434,by decide +kernel⟩
  · exact ⟨6193,1408,by decide +kernel⟩
  · exact ⟨6170,1383,by decide +kernel⟩
  · exact ⟨6146,1358,by decide +kernel⟩

private theorem clearS0B5L70 : Flat 0 5 101 171 177 30 7763 := by
  apply flat_band (H:=H0D70) (by decide) raisedH0D70 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,by decide +kernel⟩
  · exact ⟨6099,1308,by decide +kernel⟩
  · exact ⟨6075,1284,by decide +kernel⟩
  · exact ⟨6052,1261,by decide +kernel⟩
  · exact ⟨6029,1238,by decide +kernel⟩
  · exact ⟨6006,1215,by decide +kernel⟩
  · exact ⟨5983,1193,by decide +kernel⟩

private theorem clearS0B5L77 : Flat 0 5 101 178 178 28 7763 := by
  apply flat_band (H:=H0D77) (by decide) raisedH0D77 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,by decide +kernel⟩


theorem no_short_zero (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (hbal : Balanced p 0 5 i 101 k 7763) : False := by
  have hu : 400*k+(i-101)*(i-101)<16804 := by
    unfold spanGap at hg
    obtain ⟨_,_,_,hn,_⟩ := hbal
    exact dual_bound (le_refl 0) (le_refl 101) (by omega) hn
  unfold spanGap at hg
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact clearS0B5L60 hp (by omega) h (by omega) hbal
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact clearS0B5L70 hp (by omega) h (by omega) hbal
  by_cases h : i ≤ 178
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact clearS0B5L77 hp (by omega) h (by omega) hbal
  have hm := Nat.mul_le_mul (show 78 ≤ i-101 by omega) (show 78 ≤ i-101 by omega)
  omega
private theorem roomS0B7 : Room 0 7 101 150 320 10782 13982 := by decide +kernel

private theorem clearS0B7L60 : Clear 0 7 101 161 170 34 := by
  apply band (H:=H0D60) (by decide) (by decide) raisedH0D60 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,by decide +kernel⟩
  · exact ⟨6339,1572,by decide +kernel⟩
  · exact ⟨6315,1544,by decide +kernel⟩
  · exact ⟨6290,1515,by decide +kernel⟩
  · exact ⟨6266,1488,by decide +kernel⟩
  · exact ⟨6242,1461,by decide +kernel⟩
  · exact ⟨6217,1434,by decide +kernel⟩
  · exact ⟨6193,1408,by decide +kernel⟩
  · exact ⟨6170,1383,by decide +kernel⟩
  · exact ⟨6146,1358,by decide +kernel⟩

private theorem clearS0B7L70 : Clear 0 7 101 171 177 30 := by
  apply band (H:=H0D70) (by decide) (by decide) raisedH0D70 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,by decide +kernel⟩
  · exact ⟨6099,1308,by decide +kernel⟩
  · exact ⟨6075,1284,by decide +kernel⟩
  · exact ⟨6052,1261,by decide +kernel⟩
  · exact ⟨6029,1238,by decide +kernel⟩
  · exact ⟨6006,1215,by decide +kernel⟩
  · exact ⟨5983,1193,by decide +kernel⟩

private theorem clearS0B7L77 : Clear 0 7 101 178 178 28 := by
  apply band (H:=H0D77) (by decide) (by decide) raisedH0D77 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,by decide +kernel⟩

theorem allS0B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 0 i 101 k ((width 7:ℝ)/40) (span 0 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split1 (by decide) hp hk hg clearS0B7L60 clearS0B7L70 clearS0B7L77

private theorem roomS0B10 : Room 0 10 101 160 330 15665 14000 := by decide +kernel

private theorem clearS0B10L60 : Clear 0 10 101 161 170 34 := by
  apply band (H:=H0D60) (by decide) (by decide) raisedH0D60 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,by decide +kernel⟩
  · exact ⟨6339,1572,by decide +kernel⟩
  · exact ⟨6315,1544,by decide +kernel⟩
  · exact ⟨6290,1515,by decide +kernel⟩
  · exact ⟨6266,1488,by decide +kernel⟩
  · exact ⟨6242,1461,by decide +kernel⟩
  · exact ⟨6217,1434,by decide +kernel⟩
  · exact ⟨6193,1408,by decide +kernel⟩
  · exact ⟨6170,1383,by decide +kernel⟩
  · exact ⟨6146,1358,by decide +kernel⟩

private theorem clearS0B10L70 : Clear 0 10 101 171 177 30 := by
  apply band (H:=H0D70) (by decide) (by decide) raisedH0D70 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,by decide +kernel⟩
  · exact ⟨6099,1308,by decide +kernel⟩
  · exact ⟨6075,1284,by decide +kernel⟩
  · exact ⟨6052,1261,by decide +kernel⟩
  · exact ⟨6029,1238,by decide +kernel⟩
  · exact ⟨6006,1215,by decide +kernel⟩
  · exact ⟨5983,1193,by decide +kernel⟩

private theorem clearS0B10L77 : Clear 0 10 101 178 178 28 := by
  apply band (H:=H0D77) (by decide) (by decide) raisedH0D77 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,by decide +kernel⟩

theorem allS0B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 0 i 101 k ((width 10:ℝ)/40) (span 0 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split1 (by decide) hp hk hg clearS0B10L60 clearS0B10L70 clearS0B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal

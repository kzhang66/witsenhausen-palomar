/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketWindow
public import WitsBenchmark.PracPocketQuantiles

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

theorem central_floor (hp : p.σ=5) : 0.285 < share p 1.5 6.5 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (1.5:ℝ)/5=0.3 by norm_num, show (6.5:ℝ)/5=1.3 by norm_num]
  linarith only [at30000,at130000]

theorem outer_floor (hp : p.σ=5) : 0.034 < share p 8.9 13.55 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (8.9:ℝ)/5=1.78 by norm_num, show (13.55:ℝ)/5=2.71 by norm_num]
  linarith only [at178000,at271000]

theorem baseline (hp : p.σ=5) : right p 6.15 ≤ 0.405*share p 1.5 6.15 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (1.5:ℝ)/5=0.3 by norm_num, show (6.15:ℝ)/5=1.23 by norm_num]
  linarith only [at30000,at123000]

theorem centered_right (hp : p.σ=5) (ha : 0 ≤ a) (hb : a ≤ 4) :
    0.285 < share p (a-2.5) (a+2.5) := by
  have h := slide_window hp (t:=5) (x:=a-2.5) (y:=1.5) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])
  rw [show (1.5:ℝ)+5=6.5 by norm_num,show a-2.5+5=a+2.5 by ring] at h
  exact (central_floor hp).trans_le h

theorem centered (hp : p.σ=5) (ha : |a| ≤ 4) (hl : l ≤ a-2.5) (hr : a+2.5 ≤ r) :
    0.285 < share p l r := by
  apply lt_of_lt_of_le _ (measureReal_mono (Ioo_subset_Ioo hl hr))
  change 0.285 < share p (a-2.5) (a+2.5)
  rcases le_total 0 a with h|h
  · exact centered_right hp h (abs_le.mp ha).2
  have hh := centered_right hp (neg_nonneg.mpr h) (by linarith only [(abs_le.mp ha).1])
  rw [← reflect_share p (a-2.5) (a+2.5),
    show -(a+2.5) = -a-2.5 by ring,show -(a-2.5) = -a+2.5 by ring]
  exact hh

theorem exterior_floor (hp : p.σ=5) (ha : 4 ≤ a) (hb : a ≤ 11.4) :
    0.034 < share p (a-2.5) (a+2.15) := by
  have h := slide_window hp (t:=4.65) (x:=a-2.5) (y:=8.9) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])
  rw [show (8.9:ℝ)+4.65=13.55 by norm_num,show a-2.5+4.65=a+2.15 by ring] at h
  exact (outer_floor hp).trans_le h

end Wits.Gaussian.Local.Scatter.Narrow

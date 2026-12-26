/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.I94

@[expose] public section

open MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Reference
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
private theorem radius0 : size pc0.2.2 ≤ 45 := by norm_num [pc0,size,abs_div]
private theorem radius1 : size pc1.2.2 ≤ 45 := by norm_num [pc1,size,abs_div]
private theorem radius2 : size pc2.2.2 ≤ 45 := by norm_num [pc2,size,abs_div]
private theorem radius3 : size pc3.2.2 ≤ 45 := by norm_num [pc3,size,abs_div]
private theorem radius4 : size pc4.2.2 ≤ 45 := by norm_num [pc4,size,abs_div]
private theorem radius5 : size pc5.2.2 ≤ 45 := by norm_num [pc5,size,abs_div]
private theorem radius6 : size pc6.2.2 ≤ 45 := by norm_num [pc6,size,abs_div]

theorem reference45 {x : ℝ} (hx : |x| ≤ 49.4) : |I94 x| ≤ 45 := by
  have H : |choose tail pieces (|x|)| ≤ 45 := by
    have hh : |x| < pc6.2.1 := hx.trans_lt (by norm_num [pc6])
    simp only [pieces,choose,if_pos hh]
    split
    · exact (cheb_abs _ _ _).trans radius0
    split
    · exact (cheb_abs _ _ _).trans radius1
    split
    · exact (cheb_abs _ _ _).trans radius2
    split
    · exact (cheb_abs _ _ _).trans radius3
    split
    · exact (cheb_abs _ _ _).trans radius4
    split
    · exact (cheb_abs _ _ _).trans radius5
    exact (cheb_abs _ _ _).trans radius6
  unfold I94 Reference.odd
  split
  · norm_num
  split
  next h => rwa [abs_of_pos h] at H
  next h => rw [abs_neg]; rwa [abs_of_nonpos (le_of_not_gt h)] at H

end Wits.Gaussian.V14.Inward

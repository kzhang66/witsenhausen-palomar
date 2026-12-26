/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathRadialBounds_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem same_integral :
    IntervalIntegrable sameTest volume 0 2.15 ∧
      (0.01:ℝ) < ∫ x in (0:ℝ)..2.15, sameTest x := by
  have h0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1.2) : threshold x = 0.044 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u0 := test_interval (by norm_num) h0
  have p0 := panel_0.trans_le start_lower
  have h1 (x : ℝ) (hx : x ∈ Ioo (1.2:ℝ) 1.4) : threshold x = 0.044 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u1 := test_interval (by norm_num) h1
  have p1 := panel_1.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h1)
  have s1 := u0.trans u1
  have h2 (x : ℝ) (hx : x ∈ Ioo (1.4:ℝ) 1.6) : threshold x = 0.183 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u2 := test_interval (by norm_num) h2
  have p2 := panel_2.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h2)
  have s2 := s1.trans u2
  have h3 (x : ℝ) (hx : x ∈ Ioo (1.6:ℝ) 1.8) : threshold x = 0.976 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u3 := test_interval (by norm_num) h3
  have p3 := panel_3.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h3)
  have s3 := s2.trans u3
  have h4 (x : ℝ) (hx : x ∈ Ioo (1.8:ℝ) 1.95) : threshold x = 3.416 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u4 := test_interval (by norm_num) h4
  have p4 := panel_4.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h4)
  have s4 := s3.trans u4
  have h5 (x : ℝ) (hx : x ∈ Ioo (1.95:ℝ) 2.05) : threshold x = 7.808 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u5 := test_interval (by norm_num) h5
  have p5 := panel_5.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h5)
  have s5 := s4.trans u5
  have h6 (x : ℝ) (hx : x ∈ Ioo (2.05:ℝ) 2.15) : threshold x = 17.812 := by
    obtain ⟨hx,hx'⟩ := hx
    unfold threshold
    split_ifs <;> first | rfl | linarith
  have u6 := test_interval (by norm_num) h6
  have p6 := panel_6.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h6)
  have s6 := s5.trans u6
  refine ⟨s6,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals s5 u6,
    ←intervalIntegral.integral_add_adjacent_intervals s4 u5,
    ←intervalIntegral.integral_add_adjacent_intervals s3 u4,
    ←intervalIntegral.integral_add_adjacent_intervals s2 u3,
    ←intervalIntegral.integral_add_adjacent_intervals s1 u2,
    ←intervalIntegral.integral_add_adjacent_intervals u0 u1]
  linarith only [p0,p1,p2,p3,p4,p5,p6]

end Wits.Gaussian.V13.FixedPath

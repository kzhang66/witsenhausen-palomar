/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterWidePanel0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem same_integral :
    IntervalIntegrable sameTest volume 0 2.3 ∧
      (0.12420:ℝ) < ∫ x in (0:ℝ)..2.3, sameTest x := by
  have h0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1.1354) : threshold x = 0.0271 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u0 := test_interval (by norm_num) h0
  have p0 := panel_0.trans_le start_lower
  have h1 (x : ℝ) (hx : x ∈ Ioo (1.1354:ℝ) 1.4) : threshold x = 0.0271 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_pos (by linarith)]
  have u1 := test_interval (by norm_num) h1
  have p1 := panel_1.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h1)
  have s1 := u0.trans u1
  have h2 (x : ℝ) (hx : x ∈ Ioo (1.4:ℝ) 1.65) : threshold x = 0.1953 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_pos (by linarith)]
  have u2 := test_interval (by norm_num) h2
  have p2 := panel_2.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h2)
  have s2 := s1.trans u2
  have h3 (x : ℝ) (hx : x ∈ Ioo (1.65:ℝ) 1.7) : threshold x = 0.2901 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u3 := test_interval (by norm_num) h3
  have p3 := panel_3.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h3)
  have s3 := s2.trans u3
  have h4 (x : ℝ) (hx : x ∈ Ioo (1.7:ℝ) 1.75) : threshold x = 0.4310 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u4 := test_interval (by norm_num) h4
  have p4 := panel_4.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h4)
  have s4 := s3.trans u4
  have h5 (x : ℝ) (hx : x ∈ Ioo (1.75:ℝ) 1.8) : threshold x = 0.6404 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u5 := test_interval (by norm_num) h5
  have p5 := panel_5.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h5)
  have s5 := s4.trans u5
  have h6 (x : ℝ) (hx : x ∈ Ioo (1.8:ℝ) 1.85) : threshold x = 0.9515 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u6 := test_interval (by norm_num) h6
  have p6 := panel_6.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h6)
  have s6 := s5.trans u6
  have h7 (x : ℝ) (hx : x ∈ Ioo (1.85:ℝ) 1.9) : threshold x = 1.4137 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u7 := test_interval (by norm_num) h7
  have p7 := panel_7.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h7)
  have s7 := s6.trans u7
  have h8 (x : ℝ) (hx : x ∈ Ioo (1.9:ℝ) 1.95) : threshold x = 2.1005 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u8 := test_interval (by norm_num) h8
  have p8 := panel_8.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h8)
  have s8 := s7.trans u8
  have h9 (x : ℝ) (hx : x ∈ Ioo (1.95:ℝ) 2) : threshold x = 3.1210 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u9 := test_interval (by norm_num) h9
  have p9 := panel_9.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h9)
  have s9 := s8.trans u9
  have h10 (x : ℝ) (hx : x ∈ Ioo (2:ℝ) 2.1) : threshold x = 6.8904 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u10 := test_interval (by norm_num) h10
  have p10 := panel_10.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h10)
  have s10 := s9.trans u10
  have h11 (x : ℝ) (hx : x ∈ Ioo (2.1:ℝ) 2.2) : threshold x = 15.2124 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
  have u11 := test_interval (by norm_num) h11
  have p11 := panel_11.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h11)
  have s11 := s10.trans u11
  have h12 (x : ℝ) (hx : x ∈ Ioo (2.2:ℝ) 2.3) : threshold x = 33.5859 := by
    obtain ⟨hx,hx'⟩ := hx
    rw [threshold,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
  have u12 := test_interval (by norm_num) h12
  have p12 := panel_12.trans_le (panel_lower (by norm_num) (by norm_num) (by norm_num) h12)
  have s12 := s11.trans u12
  refine ⟨s12,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals s11 u12,
    ←intervalIntegral.integral_add_adjacent_intervals s10 u11,
    ←intervalIntegral.integral_add_adjacent_intervals s9 u10,
    ←intervalIntegral.integral_add_adjacent_intervals s8 u9,
    ←intervalIntegral.integral_add_adjacent_intervals s7 u8,
    ←intervalIntegral.integral_add_adjacent_intervals s6 u7,
    ←intervalIntegral.integral_add_adjacent_intervals s5 u6,
    ←intervalIntegral.integral_add_adjacent_intervals s4 u5,
    ←intervalIntegral.integral_add_adjacent_intervals s3 u4,
    ←intervalIntegral.integral_add_adjacent_intervals s2 u3,
    ←intervalIntegral.integral_add_adjacent_intervals s1 u2,
    ←intervalIntegral.integral_add_adjacent_intervals u0 u1]
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]

end Wits.Gaussian.V14.Outer.Wide

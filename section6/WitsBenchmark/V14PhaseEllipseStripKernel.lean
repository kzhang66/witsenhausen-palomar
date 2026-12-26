/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def testFactor (q : Bool) (h z u : ℂ) := if q then 1+(u-h)*(z-u) else u-h
def endpointFactor (h z u : ℂ) := (u-h)*(1+(u-h)*(z-u)/2)

variable {h z : ℂ} {u : ℝ}

theorem columnMax_large (x : ℝ) : 1000 ≤ columnMax x := by
  have hd : 1 ≤ damp x := Real.one_le_exp (by positivity)
  unfold columnMax
  have hw := mul_le_mul (width_min x) hd (by norm_num) (by linarith only [width_min x])
  linarith only [hd,hw]

theorem testFactor_size (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084)
    (hu : |u| ≤ 45) (q : Bool) : ‖testFactor q h z u‖ ≤ 252*(1+|z.re-u|) := by
  obtain ⟨he,hd,_⟩ := shifted_d_bounds hh hz hu
  cases q
  · exact he.trans (by linarith only [abs_nonneg (z.re-u)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num)]

theorem endpointFactor_size (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084) (hu : |u| ≤ 45) :
    ‖endpointFactor h z u‖ ≤ 252*(1+|z.re-u|)*columnMax z.re := by
  obtain ⟨he,hd,_⟩ := shifted_d_bounds hh hz hu
  rw [endpointFactor,norm_mul]
  refine (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (columnMax_large _) (by positivity))
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

variable {H : ℂ → ℂ}

theorem analytic_testFactor (ha : AnalyticAt ℂ H z) (u : ℝ) (q : Bool) :
    AnalyticAt ℂ (fun p => testFactor q (H p) p u) z := by
  have he : AnalyticAt ℂ (fun p => (u:ℂ)-H p) z := analyticAt_const.sub ha
  have hd : AnalyticAt ℂ (fun p : ℂ => p-u) z := analyticAt_id.sub analyticAt_const
  cases q
  · exact he
  exact analyticAt_const.add (he.mul hd)

theorem analytic_endpointFactor (ha : AnalyticAt ℂ H z) (u : ℝ) :
    AnalyticAt ℂ (fun p => endpointFactor (H p) p u) z := by
  have he : AnalyticAt ℂ (fun p => (u:ℂ)-H p) z := analyticAt_const.sub ha
  have hd : AnalyticAt ℂ (fun p : ℂ => p-u) z := analyticAt_id.sub analyticAt_const
  exact he.mul (analyticAt_const.add ((he.mul hd).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)))

end Ellipse

end Wits.Gaussian.V14.Phase

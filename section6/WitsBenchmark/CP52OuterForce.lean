/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP49Eight_T
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! Uniform, unconditioned 13-cell quadrature on the wide force panel.
The wider interval needs its own center bound and positivity argument. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {h : ℝ → ℝ} {z : ℂ}

theorem wide_width_pos (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    0 < spanW (phaseCut θ) i :=
  (by norm_num : (0:ℝ) < 6.58).trans (length_full ht i).1

theorem wide_series_range (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (hx : |x| ≤ 1) :
    |cellSeries θ i x| ≤ 45 := by
  have hb := (phase_node_bounds (disk_real ht) hx i).2.2.1
  rwa [profile_extension,Complex.norm_real,Real.norm_eq_abs] at hb

theorem center_cap : ∀ i : Fin 13,
    (∑ k ∈ Finset.range 21, (atIndex (coeffRow i 0) k).natAbs) ≤ 45*arcScale := by
  decide +kernel

theorem wide_center (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    |phaseCenter θ i| ≤ 45 := by
  have hs : |phaseVar θ| ≤ 1 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
    exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht
  have hc : (∑ k ∈ Finset.range 21, ((atIndex (coeffRow i 0) k).natAbs:ℝ)) ≤
      45*arcScale := by exact_mod_cast center_cap i
  rw [phaseCenter,arcSeries,abs_div,abs_of_pos arith_scale,div_le_iff₀ arith_scale]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex (coeffRow i 0) k:ℝ)*cheb k (phaseVar θ))) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hc
  rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hs)

theorem wide_complex_coordinate (ht : |θ-pinned| ≤ 0.004)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) : ‖complexNode (phaseCut θ) i z‖ ≤ 66 := by
  have ho := (phase_node_bounds (disk_real ht) (by norm_num : |(0:ℝ)| ≤ 1) i).1
  rw [diskNode_real,Complex.norm_real,Real.norm_eq_abs,pointW,mul_zero,zero_add] at ho
  have hp := wide_width_pos ht i
  have hl : spanW (phaseCut θ) i < 9.04 := (length_full ht i).2
  rw [complexNode]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < spanW (phaseCut θ) i/2)]
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right hl.le (by norm_num : (0:ℝ)≤2))
    hz (norm_nonneg _) (by norm_num)
  linarith only [ho,h₁]

theorem wide_row_positive (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (t : ℝ) :
    0 < rowMass θ y i t := by
  have hp : 0 < spanW (phaseCut θ) i := wide_width_pos ht i
  have hc := norm_pos
  unfold rowMass gauss sourceW sourceShape
  positivity

theorem wide_density_positive (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    0 < density0 θ y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (mass_cont θ y i).continuousOn
    (fun x _ => (wide_row_positive ht y i x).le) ⟨0,by norm_num,wide_row_positive ht y i 0⟩

theorem wide_fitted_range (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : |fitted0 θ y| ≤ 45 := by
  rw [fitted0,abs_div,abs_of_pos (wide_density_positive ht y),div_le_iff₀ (wide_density_positive ht y),
    moment0,density0,Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => referenceW (fun t => rowMass θ y i t*cellSeries θ i t))) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := mass_cont θ y i
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num)
      ((hc.mul (series_cont θ i)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_)
  intro t ht'
  rw [abs_mul,abs_of_pos (wide_row_positive ht y i t),mul_comm]
  exact mul_le_mul_of_nonneg_right (wide_series_range ht i (abs_le.mpr ht')) (wide_row_positive ht y i t).le

theorem wide_disk_signal (ht : |θ-pinned| ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖signalDisk i θ z‖ ≤ 47 ∧ |(signalDisk i θ z).im| ≤ 1.8 := by
  have hh := (analytic_cell (disk_real ht) hz i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ z-(phaseCenter θ i:ℂ)‖ < 1.8 at hh
  have hb := wide_center ht i
  constructor
  · have hd := norm_add_le (signalDisk i θ z-(phaseCenter θ i:ℂ)) (phaseCenter θ i:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
    linarith
  · have hd := (Complex.abs_im_le_norm _).trans hh.le
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hd

theorem wide_complex_row_limit (ht : |θ-pinned| ≤ 0.004) (hh : ∀ y, |h y| ≤ 45)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) (force : Bool) :
    ‖responseC force h (complexNode (phaseCut θ) i z) (signalDisk i θ z)‖ < 10^5 :=
  response_range force hh (wide_complex_coordinate ht hz i) (wide_disk_signal ht hz i).1 (wide_disk_signal ht hz i).2

theorem wide_source_disk_test (ht : |θ-pinned| ≤ 0.004) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) (i : Fin 13) :
    DiskBound (sourceTest sq h θ i) (analyticTest sq h θ i) 600000000000 where
  diff := by
    have hr : Differentiable ℂ (complexSource (phaseCut θ) i) := by
      unfold complexSource complexNode;fun_prop
    have hg := function_row_diff true hm hh θ i
    have he := ell_analytic θ i
    unfold analyticTest
    cases sq <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  bound := by
    intro z hz
    have hg : ‖functionRow true h θ i z‖ < 10^5 := wide_complex_row_limit ht hh hz i true
    have hr := (physical_disk ht i).bound z hz
    have he := ell_limit ht hz i
    rw [analyticTest,norm_mul]
    refine le_trans (mul_le_mul hr ?_ (norm_nonneg _) (by norm_num)) (by norm_num :
      (60:ℝ)*(10^5)^2 ≤ 600000000000)
    split
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hg.le _
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hg.le (by norm_num : (0:ℝ) ≤ 2))
        he.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    unfold analyticTest sourceTest
    rw [real_source,real_G]
    cases sq <;> simp [Complex.mul_re,Complex.mul_im,pow_two]

theorem wide_quadrature_rows (ht : |θ-pinned| ≤ 0.004) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) :
    ∑ i, |discreteW (sourceTest sq h θ i)-referenceW (sourceTest sq h θ i)| < 3/10^39 := by
  have hr := all_cells (wide_source_disk_test ht hm hh sq) (by norm_num)
  exact (hr.1.trans_lt hr.2).trans (by norm_num)

def sampleForce (θ : ℝ) :=
  (∑ i, discreteW (sourceTest false (fitted0 θ) θ i)) + totalCostTerm false false θ

theorem sample_error (ht : |θ-pinned| ≤ 0.004) :
    |sampleForce θ-force0 θ| < 3/10^39 := by
  rw [sampleForce,force0,exactBody,add_sub_add_right_eq_sub,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (wide_quadrature_rows ht (measurable_fit θ) (wide_fitted_range ht) false)
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (sourceTest false (fitted0 θ) θ i)-referenceW (sourceTest false (fitted0 θ) θ i))

theorem wide_truncation (ht : |θ-pinned| ≤ 0.00026) :
    |force0 θ-truncForce θ| ≤ 1.00001e-34 := by
  have hs := tail_shift ht
  have hp := truncForce_error phase_origin
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hs,abs_le.mp hp]

theorem wide_sample_error (ht : |θ-pinned| ≤ 0.00026) :
    |sampleForce θ-truncForce θ| < 1.00004e-34 :=
  (abs_sub_le _ (force0 θ) _).trans_lt
    (lt_of_lt_of_le (add_lt_add_of_lt_of_le (sample_error (ht.trans (by norm_num)))
      (wide_truncation ht)) (by norm_num))

open Wide PanelEight

theorem panel_radius (j : Fin 29) : |pinned+0.00026*rW j-pinned| ≤ 0.00026 := by
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact mul_le_of_le_one_right (by norm_num) (rBound j)

theorem panel_enclosure (j : Fin 29) :
    |sampleForce (pinned+0.00026*rW j)-truncForce (pinned+0.00026*rW j)| < 1.00004e-34 :=
  wide_sample_error (panel_radius j)

end Wits.Gaussian.V13.FixedPath.WideSample

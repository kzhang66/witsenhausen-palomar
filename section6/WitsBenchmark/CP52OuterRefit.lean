/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52OuterGrid

@[expose] public section

/-! The full refit bound on the wide real disk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48} {z : ℂ}

theorem wide_disk_receiver (ht : |θ-pinned| ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (hb : |b| ≤ 45)
    (i : Fin 13) (y : ℝ) :
    ‖signalDisk i θ z-(b:ℂ)‖ ≤ 92 ∧
      ‖complexPhi (y-signalDisk i θ z)‖ < 2.1 := by
  have hh := wide_disk_signal ht hz i
  have hk : ‖(b:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hh.1 hk).trans (by norm_num)),(phi_bound ?_).2⟩
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hh.2

theorem wide_difference_disk (ht : |θ-pinned| ≤ 0.004) (hb : |b| ≤ 45) (y : ℝ) (i : Fin 13) :
    DiskBound (momentDiff θ y b i) (complexDiff θ y b i) 11600 where
  diff := by
    have hh : Differentiable ℂ (signalDisk i θ) :=
      fun z => (signal_calculus i θ z).2.2.1.differentiableAt
    unfold complexDiff complexSource complexNode complexPhi
    fun_prop
  bound := by
    intro z hz
    have ha : ‖complexSource (phaseCut θ) i z‖ ≤ 60 :=
      (physical_disk ht i).bound z hz
    obtain ⟨he,hp⟩ := wide_disk_receiver ht hz hb i y
    rw [complexDiff,norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul ha hp.le (norm_nonneg _) (by norm_num))
      he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    rw [complexDiff,real_source,profile_extension,←Complex.ofReal_sub,real_phi,
      ←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl

theorem wide_moment_vanish (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    ∑ i, referenceW (momentDiff θ y (fitted0 θ y) i) = 0 := by
  have hp := (wide_density_positive ht y).ne'
  have he : moment0 θ y-density0 θ y*fitted0 θ y = 0 := by
    rw [fitted0,mul_div_cancel₀ _ hp,sub_self]
  rw [←he,moment0,density0,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold referenceW momentDiff
  have hc := mass_cont θ y i
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub
    ((hc.fun_mul (series_cont θ i)).intervalIntegrable _ _)
    ((hc.fun_mul continuous_const).intervalIntegrable _ _)]
  simp only [mul_sub]

theorem wide_sum_convert (ht : |θ-pinned| ≤ 0.004) (y b : ℝ) :
    ∑ i, discreteW (momentDiff θ y b i) = gridDensity θ y*(gridFit θ y-b) := by
  rw [mul_sub,gridFit,mul_div_cancel₀ _ (wide_grid_pos ht y).ne',gridDensity,Finset.sum_mul,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [momentDiff,rowMass,singleDensity,nodeWeight,nodeSignal,nodePoint,wide_from_cell ht]
  unfold sourceW sourcePdf spanW phaseLength
  ring

theorem wide_refit_bound_tight (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-fitted0 θ y| < 5.5/10^47 := by
  have hh := all_cells (wide_difference_disk ht (wide_fitted_range ht y) y) (by norm_num)
  rw [←abs_of_pos (wide_grid_pos ht y),←abs_mul,←wide_sum_convert ht,
    ←sub_zero (∑ i, discreteW (momentDiff θ y (fitted0 θ y) i)),
    ←wide_moment_vanish ht y,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ ((hh.1.trans_lt hh.2).trans (by norm_num))
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (momentDiff θ y (fitted0 θ y) i)-referenceW (momentDiff θ y (fitted0 θ y) i))

theorem wide_refit_bound (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-fitted0 θ y| < 6/10^47 :=
  (wide_refit_bound_tight ht y).trans (by norm_num)

theorem wide_refit_cut (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x*gauss (y-realSignal θ i x)*|gridFit θ y-fitted0 θ y| < 200*(5.5/10^47) := by
  refine (mul_le_mul_of_nonneg_right (wide_boundary_ratio ht i he hy) (abs_nonneg _)).trans_lt ?_
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (wide_refit_bound_tight ht y) (by norm_num)

theorem wide_refit_force (ht : |θ-pinned| ≤ 0.004) (hy : |y| ≤ 60) :
    ∑ i, ∑ j, singleDensity θ y i j*
      |forceFactor (nodeSignal θ i j) y (gridFit θ y)-
        forceFactor (nodeSignal θ i j) y (fitted0 θ y)| < 10^4*(6/10^47) := by
  have hr : gridDensity θ y*(10^4*|gridFit θ y-fitted0 θ y|) < 10^4*(6/10^47) := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (wide_refit_bound ht y) (by norm_num)
  refine lt_of_le_of_lt ?_ hr
  rw [gridDensity,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (factor_lipschitz (wide_grid_amplitude ht i j).le
    hy (wide_grid_fit_range ht y) (wide_fitted_range ht y)).1 (wide_single_pos ht y i j).le

theorem wide_nominal_change (ht : |θ-pinned| ≤ 0.004) (g : ℝ → ℝ) (i : Fin 13) :
    (∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, sourcePdf x * g (realSignal θ i x)) =
    referenceW (fun t => sourceW (phaseCut θ) i t*g (cellSeries θ i t)) := by
  let a := phaseLength θ i/2
  let b := (phaseCut θ i.succ+phaseCut θ i.castSucc)/2
  let f := fun x => sourcePdf x*g (realSignal θ i x)
  have hp := wide_width_positive ht i
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = phaseCut θ i.castSucc := by unfold a b phaseLength;ring
  have h₂ : a*1+b = phaseCut θ i.succ := by unfold a b phaseLength;ring
  have he : (∫ t in (-1:ℝ)..1, a*f (a*t+b)) =
      ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, f x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf (pointW (phaseCut θ) i t)*g (realSignal θ i (pointW (phaseCut θ) i t))) =
    (a*sourcePdf (pointW (phaseCut θ) i t))*g (cellSeries θ i t)
  rw [wide_from_cell ht,mul_assoc]

theorem wide_fit_is_physical (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    nominalReceiver θ y = fitted0 θ y := by
  unfold nominalReceiver fitted0 density0 moment0
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [wide_nominal_change ht (fun u => u*gauss (y-u))]
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only [rowMass]
    ring
  · exact Finset.sum_congr rfl fun i _ => wide_nominal_change ht (fun u => gauss (y-u)) i

theorem wide_physical_refit (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-nominalReceiver θ y| < 6/10^47 := by
  rw [wide_fit_is_physical ht]
  exact wide_refit_bound ht y

theorem wide_small_weight (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j ∧ nodeWeight θ i j ≤ 1 := by
  have hw := (wide_grid_weight ht i j)
  have hh : ruleCoeff j ≤ 2.01 :=
    (le_abs_self _).trans ((Finset.single_le_sum (f:=fun k => |ruleCoeff k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans weights_norm)
  have hp := wide_width_positive ht i
  exact ⟨mul_pos (lt_trans (by norm_num) hw) (sourcePdf_pos _),
    (mul_le_mul (mul_le_mul hh (div_le_div_of_nonneg_right (length_full ht i).2.le (by norm_num))
      (by positivity) (by norm_num)) (source_upper _) (sourcePdf_pos _).le
      (by norm_num)).trans (by norm_num)⟩

theorem wide_part_gap (ht : |θ-pinned| ≤ 0.004) (hu : |u| ≤ 45)
    (hy : |y| ≤ 60) (force : Bool) :
    |factorGap force θ u y| ≤ gauss (y-u)*
      ((if force then 10^4 else 200)*|gridFit θ y-fitted0 θ y|) := by
  have he := factor_lipschitz hu hy (wide_grid_fit_range ht y) (wide_fitted_range ht y)
  rw [factorGap,abs_sub_comm,rowPart,rowPart,←sub_mul,abs_mul,abs_of_pos (bell_positive _),
    mul_comm]
  apply mul_le_mul_of_nonneg_left _ (bell_positive _).le
  cases force
  · exact he.2
  · exact he.1

theorem wide_node_gap (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48)
    (hy : |y| ≤ 60) :
    nodeWeight θ i j * |factorGap true θ (nodeSignal θ i j) y| ≤ 10^4*(6/10^47) := by
  have hh := mul_le_mul_of_nonneg_left (wide_part_gap ht (wide_grid_amplitude ht i j).le hy true)
    (wide_small_weight ht i j).1.le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  change singleDensity θ y i j*(10^4*|gridFit θ y-fitted0 θ y|) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (wide_retain_one ht y i j) (abs_nonneg _)).trans
      (wide_refit_bound ht y).le) (by norm_num)

theorem wide_cut_gap (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x*|factorGap false θ (realSignal θ i x) y| ≤ 200^2*(5.5/10^47) := by
  have hu : |realSignal θ i x| ≤ 45 :=
    wide_cell_signal ht (wide_near_node ht i he).1
  have hh := mul_le_mul_of_nonneg_left (wide_part_gap ht hu hy false) (sourcePdf_pos x).le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  simp only [Bool.false_eq_true,if_false]
  rw [mul_left_comm,pow_two,mul_assoc (200:ℝ) 200]
  exact mul_le_mul_of_nonneg_left (wide_refit_cut ht i he hy).le (by norm_num : (0:ℝ) ≤ 200)

theorem wide_combined_error {A m : ℝ}
    (ht : |θ-pinned| ≤ 0.004) (hu : |u| ≤ 45)
    (hm : 0 < m) (hm' : m ≤ 1) (force : Bool) (x : ℝ)
    (he : ∀ y : ℝ, |y| ≤ 60 → m*|factorGap force θ u y| ≤ A) :
    m*|row0 force (fitted0 θ) x u-shortRow force (gridFit θ) x u| ≤ 1/10^42+A*120 := by
  have ha := real_trunc (measurable_fit θ) (wide_fitted_range ht) hu force x
  have hi := (row_integrable (measurable_fit θ) (wide_fitted_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  have hj := (row_integrable (measurable_grid θ) (wide_grid_fit_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (shortRow force (fitted0 θ) x u) _)
    hm.le).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm').trans ha.le) ?_
  rw [shortRow,shortRow,add_sub_add_left_eq_sub,←intervalIntegral.integral_sub hi hj,
    ←abs_of_pos hm,←abs_mul,←intervalIntegral.integral_const_mul,←Real.norm_eq_abs,
    show (120:ℝ) = |(60:ℝ)- -60| by norm_num]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hm]
  exact he y (abs_le.mpr (by
    rw [uIoc_of_le (by norm_num : (-60:ℝ)≤60)] at hy
    exact ⟨hy.1.le,hy.2⟩))

theorem wide_grid_error (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j*|fullG θ i j-meshG θ i j| ≤ 73/10^42 := by
  exact (wide_combined_error ht (wide_grid_amplitude ht i j).le (wide_small_weight ht i j).1
    (wide_small_weight ht i j).2 true _ (fun _ => wide_node_gap ht i j)).trans (by norm_num)

theorem wide_cut_row_error (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    sourcePdf x*|row0 false (fitted0 θ) x (realSignal θ i x)-
      shortRow false (gridFit θ) x (realSignal θ i x)| ≤ 288/10^42 := by
  have hu : |realSignal θ i x| ≤ 45 :=
    wide_cell_signal ht (wide_near_node ht i he).1
  exact (wide_combined_error ht hu (sourcePdf_pos x) ((source_upper x).trans (by norm_num))
    false x (fun _ => wide_cut_gap ht i he)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath.WideSample

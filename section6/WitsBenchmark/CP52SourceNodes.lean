/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51Nodes
public import WitsBenchmark.CP52OuterRefit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ x : ℝ} {i : Cell}

def actualPost (p : Parameters) (θ : ℝ) :=
  V13.FixedPath.post (restricted p) (anchorSignal θ (refcut θ)) 0 0

theorem full_cut_delta (ht : |θ-phase| ≤ 0.004) (i : Cell) :
    0 < refcut θ i.succ - refcut θ i.castSucc := by
  rw [Inward.Reach.Joint.cuts_eq]
  exact wide_width_pos ht i

theorem full_identity (ht : |θ-phase| ≤ 0.004)
    (hx : x ∈ Ioo (refcut θ i.castSucc) (refcut θ i.succ)) :
    anchorSignal θ (refcut θ) x = realSignal θ i x := by
  have hm : Monotone (refcut θ) := Fin.monotone_iff_le_succ.mpr fun k =>
    (sub_pos.mp (full_cut_delta ht k)).le
  have hn : ∀ j, j ∈ (Finset.univ : Finset Cell) → j ≠ i →
      x ∉ Ioc (refcut θ j.castSucc) (refcut θ j.succ) := by
    intro j _ hji hh
    rcases lt_or_gt_of_ne hji with hlt|hlt
    · have he := hm (show j.succ ≤ i.castSucc from hlt)
      exact not_le_of_gt hx.1 (hh.2.trans he)
    · have he := hm (show i.succ ≤ j.castSucc from hlt)
      exact not_le_of_gt hh.1 (hx.2.le.trans he)
  have hv : shift (refcut θ) (refcut θ) i = 0 := static_height θ i
  unfold anchorSignal Rows.Thirteen.piecewise
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    indicator_of_mem (Ioo_subset_Ioc_self hx),hv,add_zero,Inward.Reach.Joint.local_eq]
  intro j hj hji
  exact indicator_of_notMem (hn j hj hji) _

theorem full_signal (ht : |θ-phase| ≤ 0.004)
    (hx : x ∈ Ioo (refcut θ i.castSucc) (refcut θ i.succ)) :
    |anchorSignal θ (refcut θ) x| ≤ 45 := by
  rw [full_identity ht hx]
  rw [Inward.Reach.Joint.cuts_eq] at hx
  exact wide_cell_signal ht (Ioo_subset_Icc_self hx)

theorem full_post (p : Parameters) (ht : |θ-phase| ≤ 0.004) :
    Measurable (actualPost p θ) ∧ ∀ y, |actualPost p θ y| ≤ 45 := by
  have he := actual_ends (argument θ)
  have hd : Data (restricted p) (anchorSignal θ (refcut θ)) 0 45 := by
    refine ⟨nonzero p,by norm_num,trial_measurable _ _ _ _,measurable_const,?_⟩
    have hsplit : restricted p = ∑ i, laws p (refcut θ) i :=
      split_closed p (n:=13) (refcut θ) (fun i => (sub_pos.mp (full_cut_delta ht i)).le) he.1 he.2
    rw [hsplit,←Measure.sum_fintype,Measure.ae_sum_iff]
    intro i
    filter_upwards [cell_ae p (refcut θ i.castSucc) (refcut θ i.succ)] with x hx
    exact ⟨full_signal ht hx,by norm_num⟩
  refine ⟨(observation_cont hd 0).2.1.measurable,mean_bound hd ?_⟩
  intro q hq
  rw [atTime,zero_mul,add_zero]
  exact abs_le.mpr hq.1

theorem physical_source_row (p : Parameters) (ht : |θ-phase| ≤ 0.004) (i : Cell) (z : ℝ) :
    originalG p θ i (pointW (phaseCut θ) i z) = rowG (actualPost p θ) θ i z := by
  rw [originalG,Inward.Reach.Joint.local_eq,wide_from_cell ht]
  rfl

theorem physical_reference (ht : |θ-phase| ≤ 0.004) (i : Cell) :
    referenceW (sourceTest true (actualPost classical θ) θ i) =
      ∫ x in refcut θ i.castSucc..refcut θ i.succ, originalG classical θ i x ^ 2 * dens classical x := by
  let t := phaseCut θ
  let f := fun x => originalG classical θ i x ^ 2 * dens classical x
  have hp : 0 < spanW t i := wide_width_pos ht i
  have hh : spanW t i/2 ≠ 0 := by positivity
  have h₁ : spanW t i/2*(-1)+(t i.succ+t i.castSucc)/2 = t i.castSucc := by unfold spanW;ring
  have h₂ : spanW t i/2*1+(t i.succ+t i.castSucc)/2 = t i.succ := by unfold spanW;ring
  have he : sourceTest true (actualPost classical θ) θ i =
      fun z => spanW t i/2*f (pointW t i z) := by
    funext z
    dsimp only [t,f]
    rw [physical_source_row classical ht,←Inward.Reach.density_same]
    simp only [sourceTest,sourceW,sourcePdf,if_true]
    ring
  rw [he,Inward.Reach.Joint.cuts_eq]
  change (∫ z in (-1:ℝ)..1, spanW t i/2*f (spanW t i/2*z+(t i.succ+t i.castSucc)/2)) =
    ∫ x in t i.castSucc..t i.succ, f x
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
    h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]

def sourceEnergy (θ : ℝ) :=
  ∑ i : Cell, discreteW (sourceTest true (actualPost classical θ) θ i)

theorem source_energy_error (ht : |θ-phase| ≤ 0.004) :
    |sourceEnergy θ-originalEnergy classical θ| < 3/10^39 := by
  obtain ⟨hm,hr⟩ := full_post classical ht
  have h := wide_quadrature_rows ht hm hr true
  simp_rw [physical_reference ht] at h
  rw [sourceEnergy,originalEnergy,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt h

theorem energy_node_transfer
    (h : ∀ j : ℕ, j ≤ 70 → sourceEnergy (phasePoint (node 70 j)) ≤ 3e-30-3/10^39) :
    ∀ j : ℕ, j ≤ 70 → originalEnergy classical (phasePoint (node 70 j)) ≤ 3e-30 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (source_energy_error ht)).1,h j hj]

theorem full_cell_error (p : Parameters) (ht : |θ-phase| ≤ 0.004) : CellError p θ := by
  obtain ⟨hm,hr⟩ := full_post p ht
  intro i z hz
  let F := functionRow true (actualPost p θ) θ i
  have hh (u : ℂ) (hu : ‖u‖ < 3.5) : DifferentiableAt ℂ F u ∧ ‖F u‖ ≤ 1e5 :=
    ⟨function_row_diff true hm hr θ i u,
      (wide_complex_row_limit ht hr hu.le i true).le.trans (by norm_num)⟩
  have he : onCell p i θ = fun u => (F (((1.15:ℝ):ℂ)*Real.cos u)).re := by
    funext u
    have hi : inCell i 1.15 θ u = pointW (phaseCut θ) i (1.15*Real.cos u) := by
      rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
      ring
    rw [onCell,hi,physical_source_row p ht,←Complex.ofReal_mul]
    unfold F
    rw [real_G,Complex.ofReal_re]
  rw [he]
  exact (error_from_modes (by decide) hz (by norm_num) (by norm_num)
    (cell_expansion (by norm_num [abs_div]) hh)).trans remainder5_24.le
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x : ℝ}

/-- A change of measure for the reference receiver on the entire interval
    visited by the 71 phase nodes. -/
theorem reference_change (ht : |θ-phase| ≤ 0.004) (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (anchorSignal θ (refcut θ) x) ∂restricted classical) =
      ∑ i : Cell, ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ,
        sourcePdf x * F (realSignal θ i x) := by
  have he := actual_ends (argument θ)
  have hl : ∀ i : Cell, refcut θ i.castSucc ≤ refcut θ i.succ :=
    fun i => (sub_pos.mp (full_cut_delta ht i)).le
  have hd : restricted classical = ∑ i, laws classical (refcut θ) i :=
    split_closed classical (n:=13) (refcut θ) hl he.1 he.2
  have hle (i : Cell) : laws classical (refcut θ) i ≤ restricted classical := by
    have m : Monotone (refcut θ) := Fin.monotone_iff_le_succ.mpr hl
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    have h0 := m (Fin.zero_le i.castSucc)
    have h1 := m (Fin.le_last i.succ)
    have h0' : refcut θ 0 = -49.4 := he.1
    have h1' : refcut θ (Fin.last 13) = 49.4 := he.2
    rw [h0'] at h0
    rw [h1'] at h1
    exact ⟨h0.trans hx.1.le,hx.2.trans h1⟩
  have hi := avg_signal classical θ (refcut θ) F hf
  rw [hd,integral_finsetSum_measure (fun i _ => hi.mono_measure (hle i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Inward.Reach.Joint.cuts_eq]
  simp_rw [Inward.Reach.density_same, mul_comm (dens classical _)]
  rw [←integrate_density classical (fun x => F (realSignal θ i x)) (hl i)]
  exact integral_congr_ae ((cell_ae classical _ _).mono fun x hx => congrArg F (full_identity ht hx))

theorem actual_fitted (ht : |θ-phase| ≤ 0.004) : actualPost classical θ = fitted0 θ := by
  funext y
  have h₁ := reference_change ht (fun u => u * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  have h₀ := reference_change ht (fun u => V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  rw [←wide_fit_is_physical ht]
  simp only [actualPost,V13.FixedPath.post,avg,V13.FixedPath.mass,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,
    sub_zero,nominalReceiver,h₁,h₀]

def meshEnergy (θ : ℝ) :=
  ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j * meshG θ i j ^ 2

theorem source_grid (ht : |θ-phase| ≤ 0.004) :
    sourceEnergy θ = ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j * fullG θ i j ^ 2 := by
  rw [sourceEnergy,actual_fitted ht]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sourceTest,if_true,nodeWeight,sourceW,sourcePdf,spanW,phaseLength,nodePoint,
    fullG,nodeSignal,wide_from_cell ht,row0,rowG]
  ring

theorem square_node_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    |nodeWeight θ i j*fullG θ i j^2-nodeWeight θ i j*meshG θ i j^2| ≤ 1.44e-36 := by
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu := (wide_grid_amplitude ht i j).le
  have hf : |fullG θ i j| ≤ 9700 := real_row_range (wide_fitted_range ht) hu hx true
  have hg : |meshG θ i j| < 10^4 :=
    short_range (measurable_grid θ) (wide_grid_fit_range ht) hu hx true
  rw [←mul_sub,sq_sub_sq,mul_comm (fullG θ i j + meshG θ i j),←mul_assoc,abs_mul,
    abs_mul,abs_of_pos (wide_small_weight ht i j).1]
  exact (mul_le_mul (wide_grid_error ht i j) ((abs_add_le _ _).trans (add_le_add hf hg.le))
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mesh_energy_error (ht : |θ-phase| ≤ 0.004) :
    |meshEnergy θ-originalEnergy classical θ| < 1e-33 := by
  have h : |sourceEnergy θ-meshEnergy θ| ≤ 624*1.44e-36 := by
    rw [source_grid ht,meshEnergy,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (1.44e-36:ℝ)) ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      square_node_error ht i j)
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (sourceEnergy θ) _).trans_lt
    ((add_lt_add_of_le_of_lt h (source_energy_error ht)).trans (by norm_num))

theorem mesh_energy_transfer
    (h : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33) :
    ∀ j : ℕ, j ≤ 70 → originalEnergy classical (phasePoint (node 70 j)) ≤ 3e-30 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (mesh_energy_error ht)).1,h j hj]
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

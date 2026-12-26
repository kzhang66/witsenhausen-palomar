/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP52Finite_T_M
public import WitsBenchmark.CP53Rotate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
set_option maxRecDepth 26000
set_option maxHeartbeats 11000000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem large_point_dominance (q : Bool) (hu : ‖U‖ ≤ 46) (hi : |U.im| ≤ 0.016)
    (hh : ‖Z‖ ≤ 90) (y : ℝ) : ‖cRowPoint q U Z y‖ ≤ polyMajor U.re y := by
  have he : ‖U-Z‖ ≤ 136 := (norm_sub_le _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht := (displacement_complex (z:=U) y).trans (add_le_add (le_refl _) hi)
  have h₁ : 2*|y-U.re| ≤ 1+(y-U.re)^2 := by
    nlinarith only [sq_nonneg (|y-U.re|-1),sq_abs (y-U.re)]
  have hb : ‖integrandFactor q (U-Z) (y-U)‖*1.005 ≤ 60000+(y-U.re)^2*20000 := by
    linarith only [factor_estimate q he ht,h₁,sq_nonneg (y-U.re)]
  have hp : 0 < gauss (y-U.re) := bell_positive _
  have hc : ‖complexPhi (y-U)‖ ≤ gauss (y-U.re)*1.005 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (gaussian_scale (hi.trans (by norm_num))) hp.le
  rw [cRowPoint,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  unfold polyMajor
  linarith only [mul_le_mul_of_nonneg_left hb hp.le]

theorem large_integral_bound (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (q : Bool) (i : Fin 13) :
    ‖∫ y in (-60:ℝ)..60, cPart false q i τ x y‖ ≤ 80000 := by
  let u := signalDisk i τ x
  have ⟨hu,hi,_⟩ := large_extended ht hx i
  obtain ⟨hm,he⟩ := major_integral u.re
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  refine (norm_integral_le_of_norm_le hm.integrableOn ?_).trans
    ((setIntegral_le_integral hm ?_).trans_eq he)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact large_point_dominance q hu hi
      (rotated_receiver ht (abs_le.mpr ⟨hy.1.le,hy.2⟩)).2 y
  exact .of_forall fun y => by
    unfold polyMajor
    have := bell_positive (y-u.re)
    positivity

theorem large_row_bound (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (q : Bool) (i : Fin 13) :
    ‖cRow false q i τ x‖ < 81000 := by
  obtain ⟨hs,_,hn⟩ := large_extended ht hx i
  let w := signalDisk i τ x-diskNode i τ x
  have hw : ‖w‖ ≤ 102 := (norm_sub_le _ _).trans ((add_le_add hs hn).trans (by norm_num))
  have hm : ‖if q then w else w^2‖ ≤ 102^2 := by
    split
    · exact hw.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold cRow
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (large_integral_bound ht hx q i)).trans_lt (by norm_num)

theorem large_pdf_bound (hi : |Z.im| ≤ 0.0141) : ‖cPdf Z‖ ≤ 0.081 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h
  have he : (-(Z^2/50)).re ≤ 0.004 := by
    rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    nlinarith only [h,sq_nonneg Z.re]
  have hm := (Real.exp_le_exp.mpr he).trans (Real.exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num))
  rw [cPdf,norm_mul,norm_div,Complex.norm_of_nonneg norm_pos.le,Complex.norm_ofNat,Complex.norm_exp]
  exact (mul_le_mul (div_le_div_of_nonneg_right density_limit (by norm_num))
    hm (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath.WideSample
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {τ : ℂ} {θ x M ε : ℝ}

def complexEnergy (τ : ℂ) :=
  ∑ i : Cell, ∑ j : Fin 48, (ruleCoeff j:ℂ) *
    phaseSource i τ (ruleNode j) * cRow false true i τ (ruleNode j)^2

def complexEdge (k : Fin 11) (τ : ℂ) :=
  cRow false false (leftCell k) τ 1 - cRow false false (rightCell k) τ (-1)

def complexJumps (τ : ℂ) :=
  ∑ k : Fin 11, cPdf (diskNode (leftCell k) τ 1) * complexEdge k τ ^ 2

theorem complex_energy_diff (ht : phaseLarge τ) :
    DifferentiableAt ℂ complexEnergy τ := by
  unfold complexEnergy
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact ((phase_source_diff _ _ _).const_mul _).mul
    ((cRow_diff (large_regular ht) true _ _).pow 2)

theorem complex_jumps_diff (ht : phaseLarge τ) :
    DifferentiableAt ℂ complexJumps τ := by
  unfold complexJumps
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have hn := (disk_derivatives (leftCell k) τ 1).2.2.1.differentiableAt
  have hd : DifferentiableAt ℂ (complexEdge k) τ :=
    (cRow_diff (large_regular ht) false _ 1).sub (cRow_diff (large_regular ht) false _ (-1))
  exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul (hd.pow 2)

theorem large_source (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Cell) :
    ‖phaseSource i τ x‖ ≤ 0.4 := by
  have hl := (norm_sub_norm_le _ _).trans (large_span ht i)
  have hp := (lengths phase_origin i)
  rw [Complex.norm_of_nonneg (by linarith only [hp.1] : 0 ≤ phaseLength pinned i)] at hl
  have hg : ‖diskLength i τ‖ ≤ 9.1 := by linarith only [hl,hp.2]
  change ‖diskLength i τ/2*cPdf (diskNode i τ x)‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  exact (mul_le_mul (div_le_div_of_nonneg_right hg (by norm_num))
    (large_pdf_bound (large_node ht hx i).2) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_energy_bound (ht : phaseLarge τ) :
    ‖complexEnergy τ‖ ≤ 1e15 := by
  unfold complexEnergy
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (1e10:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj := (nodes_checked j).2.le
  have hw : |ruleCoeff j| ≤ 2.01 :=
    (Finset.single_le_sum (f:=fun k => |ruleCoeff k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)).trans weights_norm
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul hw (large_source ht hj i) (norm_nonneg _) (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) (large_row_bound ht (hj.trans (by norm_num)) true i).le 2)
    (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_jumps_bound (ht : phaseLarge τ) : ‖complexJumps τ‖ ≤ 1e15 := by
  unfold complexJumps
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ : Fin 11, (1e10:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k _ => ?_
  have hu := (large_node ht (by norm_num : |(1:ℝ)| ≤ 1) (leftCell k)).2
  rw [Complex.ofReal_one] at hu
  have he : ‖complexEdge k τ‖ ≤ 162000 := by
    unfold complexEdge
    exact (norm_sub_le _ _).trans ((add_le_add
      (large_row_bound ht (by norm_num) false _).le
      (large_row_bound ht (by norm_num) false _).le).trans (by norm_num))
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (large_pdf_bound hu) (pow_le_pow_left₀ (norm_nonneg _) he _)
    (sq_nonneg _) (by norm_num)).trans (by norm_num)

def diskChart (z : ℂ) := (pinned:ℂ) + 0.004*z

theorem phase_ellipse (z : ℂ) (hz : ‖z‖ ∈ Icc 1 5) : phaseLarge (diskChart (jouk z)) := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 5.2 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.2]
  have hb : ‖jouk z‖ ≤ 2.6 := by
    rw [jouk,norm_div]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    norm_num
    linarith only [hs,h]
  rw [phaseLarge,diskChart,add_sub_cancel_left,norm_mul,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.004)).trans (by norm_num)

theorem physical_ellipse {a : ℝ → ℝ} {F : ℂ → ℂ}
    (hd : ∀ τ, phaseLarge τ → DifferentiableAt ℂ F τ)
    (hm : ∀ τ, phaseLarge τ → ‖F τ‖ ≤ M)
    (ha : ∀ θ : ℝ, |θ-phase| ≤ 0.004 → |a θ-(F θ).re| ≤ ε) :
    PhaseApprox a M ε := by
  refine ⟨fun z => F (diskChart z),⟨by norm_num,?_,?_⟩,?_⟩
  · intro z hz
    exact (hd _ (phase_ellipse z hz)).comp (jouk z)
      (show DifferentiableAt ℂ diskChart (jouk z) by unfold diskChart;fun_prop)
  · intro z hz
    exact hm _ (phase_ellipse z ⟨by rw [hz];norm_num,hz.le⟩)
  intro t _
  have he : diskChart (Real.cos t) = ((phasePoint t:ℝ):ℂ) := by
    unfold diskChart phasePoint
    push_cast
    norm_num
    rfl
  dsimp only
  rw [he]
  apply ha
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w t : ℝ}

def truncatedSlope (θ : ℝ) (i : Cell) (j : Fin 48) :=
  shortRow true (fitted0 θ) (nodePoint θ i j) (nodeSignal θ i j)

theorem value_energy (ht : |θ-phase| ≤ 0.004) :
    (complexEnergy θ).re =
      ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j*truncatedSlope θ i j^2 := by
  have eq : complexEnergy θ =
      ((∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j*truncatedSlope θ i j^2:ℝ):ℂ) := by
    unfold complexEnergy
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hw : ruleCoeff j*sourceW (phaseCut θ) i (ruleNode j) = nodeWeight θ i j := by
      rw [sourceW,nodeWeight,mul_assoc]
      rfl
    rw [real_phase_source,phase_real_row ht,←Complex.ofReal_mul,hw,
      truncatedSlope,nodeSignal,nodePoint,wide_from_cell ht,Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  rw [eq,Complex.ofReal_re]

theorem square_transfer (hp : 0 ≤ t) (ht : t ≤ 1) (hu : |u| ≤ 20000) (hw : |w| ≤ 20000)
    (hd : |u-w| ≤ 2/10^42) : |t*u^2-t*w^2| ≤ 8e-38 := by
  rw [←mul_sub,abs_mul,abs_of_nonneg hp]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hu hw)) hd (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem error_energy (ht : |θ-phase| ≤ 0.004) :
    |originalEnergy classical θ-(complexEnergy θ).re| ≤ 1e-33 := by
  have he := (source_energy_error ht).le
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ (sourceEnergy θ) _).trans
    ((add_le_add he ?_).trans (by norm_num : (3:ℝ)/10^39 + 624*8e-38 ≤ 1e-33))
  rw [source_grid ht,value_energy ht,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (8e-38:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu := (wide_grid_amplitude ht i j).le
  have hr := wide_fitted_range ht
  exact square_transfer hm.le hh ((real_row_range hr hu hx true).trans (by norm_num))
    ((short_range (measurable_fit θ) hr hu hx true).le.trans (by norm_num))
    ((real_trunc (measurable_fit θ) hr hu true _).le.trans (by norm_num))

theorem edge_real (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    complexEdge k θ = (edgeGap cutRow60 θ k:ℂ) := by
  rw [complexEdge,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ (leftCell k)).1,(phase_endpoints θ (rightCell k)).2,edgeGap,
    (at_cut k).1,(at_cut k).2,Complex.ofReal_sub]
  rfl

theorem value_jumps (ht : |θ-phase| ≤ 0.004) :
    (complexJumps θ).re =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k))*edgeGap cutRow60 θ k^2 := by
  have he (k : Fin 11) : diskNode (leftCell k) θ 1 = (phaseCut θ (free k):ℂ) := by
    simpa only [Complex.ofReal_one,(phase_endpoints θ (leftCell k)).1,(at_cut k).1] using
      diskNode_real (leftCell k) θ 1
  simp only [complexJumps,he,cPdf_real,edge_real ht,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.re_sum,Complex.ofReal_re]

theorem edge_truncation (ht : |θ-phase| ≤ 0.004) (i : Cell)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |boundaryActual θ i x| ≤ 10000 ∧ |cutRow60 θ i x| ≤ 10000 ∧
      |boundaryActual θ i x-cutRow60 θ i x| ≤ 1/10^42 := by
  have hu := wide_cell_signal ht (wide_near_node ht i he).1
  have hx := (wide_cell_radius ht (wide_near_node ht i he).1).le
  have hr := wide_fitted_range ht
  exact ⟨(real_row_range hr hu hx false).trans (by norm_num),
    (short_range (measurable_fit θ) hr hu hx false).le.trans (by norm_num),
    (real_trunc (measurable_fit θ) hr hu false _).le⟩

theorem error_jumps (ht : |θ-phase| ≤ 0.004) :
    |jumpEnergy classical θ-(complexJumps θ).re| ≤ 1e-33 := by
  have he : jumpEnergy classical θ =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryActual θ k ^ 2 := by
    unfold jumpEnergy Weighted.normSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gap_actual ht,nodal,Inward.Reach.Joint.cuts_eq,Inward.Reach.density_same]
  rw [he,value_jumps ht,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _ : Fin 11, (8e-38:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k _ => ?_
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨a,b,c⟩ := edge_truncation ht _ hl
  obtain ⟨d,e,f⟩ := edge_truncation ht _ hr
  unfold edgeGap
  refine square_transfer (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    ((abs_sub _ _).trans ((add_le_add a d).trans (by norm_num)))
    ((abs_sub _ _).trans ((add_le_add b e).trans (by norm_num))) ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add c f).trans (by norm_num))

theorem true_strips (i : Cell) (z : ℝ) :
    PhaseApprox (fun u => onCell classical i u z) 1e5 1e-30 := by
  let x := 1.15*Real.cos z
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  refine physical_ellipse (F:=fun t => cRow false true i t x)
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num)) ?_
  intro θ ht
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  try dsimp only
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht,phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

theorem actual_approximations : PhaseApproximations classical where
  energy := physical_ellipse (F:=complexEnergy) (fun _ ht => complex_energy_diff ht)
    (fun _ ht => complex_energy_bound ht) (fun _ ht => error_energy ht)
  jumps := physical_ellipse (F:=complexJumps) (fun _ ht => complex_jumps_diff ht)
    (fun _ ht => complex_jumps_bound ht) (fun _ ht => error_jumps ht)
  strips := fun i k _ => true_strips i (node 24 k)

theorem nominal_from_integers (h : IntegerSamples) (ht : |θ-phase| ≤ 0.002) :
    NominalTests classical θ := nominal_from_mesh actual_approximations h.mesh.rows ht

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end


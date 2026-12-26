/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP52Receiver

@[expose] public section

/-! ### CP52Finite_T -/
section
set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w : ℝ}

def energy430 (θ : ℝ) : ℤ :=
  ∑ i : Cell, ∑ j : Fin 48, (sf430 (nodeWeight θ i j)+1)*g430 θ i j^2

def boundary430 (θ : ℝ) (i : Cell) (x : ℝ) : ℤ :=
  row430 false θ x (realSignal θ i x)

def edge430 (θ : ℝ) (k : Fin 11) : ℤ :=
  boundary430 θ (leftCell k) (phaseCut θ (free k)) -
  boundary430 θ (rightCell k) (phaseCut θ (free k))

def jumps430 (θ : ℝ) : ℤ :=
  ∑ k : Fin 11, (sf430 (sourcePdf (phaseCut θ (free k)))+1)*edge430 θ k^2

def strip430 (θ : ℝ) (i : Cell) (z : ℝ) : ℤ :=
  row430 true θ 0 (cellSeries θ i z)-sf430 (0.04*pointW (phaseCut θ) i z)

/-- Exact integer targets, with the phase nodes and signal arguments still
    defined as real expressions inside the floor operations. -/
structure IntegerSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 →
    10^35*energy430 (phasePoint (node 70 j)) ≤ 299899*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 70 →
    10^36*jumps430 (phasePoint (node 70 j)) ≤ 149749*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    10^15*|strip430 (phasePoint (node 70 j)) i (1.15*Real.cos (node 24 k))| ≤ 1149*(d430:ℤ)

theorem rounded_weight (x : ℝ) : x ≤ val430 (sf430 x+1) := by
  rw [phase_add,show val430 1 = eps430 by norm_num [val430,eps430]]
  linarith only [(abs_le.mp (phase_width x)).1]

theorem small_square (h : |u-w| ≤ 1e-24) : w^2 ≤ 1.000001*u^2 + 1.01e-42 := by
  have hs : (u-w)^2 ≤ (1e-24:ℝ)^2 := by
    rw [←sq_abs (u-w)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  linarith only [sq_nonneg (u+1000000*(u-w)),hs]

theorem cert_weighted_square (n : ℤ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : |val430 n-w| ≤ 1e-24) :
    x*w^2 ≤ 1.000001*((↑(((sf430 x+1)*n^2):ℤ):ℝ)/(d430:ℝ)^3) + 1.01e-42 := by
  have he : (↑(((sf430 x+1)*n^2):ℤ):ℝ)/(d430:ℝ)^3 = val430 (sf430 x+1)*val430 n^2 := by
    simp only [val430,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (small_square h) hx).trans ?_
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rounded_weight x) (sq_nonneg _)) (by norm_num))
      (mul_le_of_le_one_left (by norm_num) hu)

theorem energy430_bound (ht : |θ-phase| ≤ 0.004) :
    meshEnergy θ ≤ 1.000001*((energy430 θ:ℝ)/(d430:ℝ)^3) + 624*1.01e-42 := by
  unfold meshEnergy energy430
  have he : 624*(1.01e-42:ℝ) = ∑ _ : Cell, ∑ _ : Fin 48, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  exact cert_weighted_square _ hm.le hh
    ((wide_g430_short ht (full_phase_grid_exact ht) i j).trans (by norm_num))

theorem edge430_error (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    |val430 (edge430 θ k)-edgeGap boundaryMesh θ k| ≤ 1e-24 := by
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨hx,hu⟩ := wide_at_seam430 ht _ hl
  have hw := (wide_at_seam430 ht _ hr).2
  rw [edge430,edgeGap,phase_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (full_row430 ht false hx hu)
    (full_row430 ht false hx hw)).trans (by norm_num))

theorem jumps430_bound (ht : |θ-phase| ≤ 0.004) :
    meshJump θ ≤ 1.000001*((jumps430 θ:ℝ)/(d430:ℝ)^3) + 11*1.01e-42 := by
  unfold meshJump jumps430
  have he : 11*(1.01e-42:ℝ) = ∑ _ : Fin 11, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  exact cert_weighted_square _ (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    (edge430_error ht k)

theorem strip430_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |x| ≤ 1.15) :
    |val430 (strip430 θ i x)-stripMesh θ i x| ≤ 1e-24 := by
  rw [strip430,phase_sub]
  have hu := (extended_node_near ht i hz).1
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl (full_slope430 ht
    (pointW (phaseCut θ) i x) hu)).trans ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (add_le_add (phase_width _) le_rfl).trans (by linarith only [eps430_tiny])

theorem samples_phase (j : ℕ) : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem IntegerSamples.mesh (h : IntegerSamples) : MeshSamples where
  energy := by
    intro j hj
    let θ := phasePoint (node 70 j)
    have hu : 10^35*(energy430 θ:ℝ) ≤ 299899*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (energy430 θ:ℝ)/(d430:ℝ)^3 ≤ 2.99899e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    exact (energy430_bound (samples_phase j)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans (by norm_num))
  jumps := by
    intro j hj
    let θ := phasePoint (node 70 j)
    have hu : 10^36*(jumps430 θ:ℝ) ≤ 149749*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (jumps430 θ:ℝ)/(d430:ℝ)^3 ≤ 1.49749e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    exact (jumps430_bound (samples_phase j)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans (by norm_num))
  strips := by
    intro i k hk j hj
    let θ := phasePoint (node 70 j)
    let z := 1.15*Real.cos (node 24 k)
    have hz : |z| ≤ 1.15 := by
      unfold z
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    have hu : 10^15*|(strip430 θ i z:ℝ)| ≤ 1149*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.149e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    have hh := strip430_error (samples_phase j) i hz
    rw [abs_sub_comm] at hh
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
      ((add_le_add le_rfl he).trans (by norm_num))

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
end

/-! ### CP53Local -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow
set_option maxRecDepth 44000
set_option maxHeartbeats 270000000
set_option autoImplicit false
set_option Elab.async false
variable {τ : ℂ} {x : ℝ}

/-- The ellipse with parameter 5 lies inside the smaller disk of radius .0104. -/
def phaseLarge (τ : ℂ) := ‖τ-(pinned:ℂ)‖ ≤ 0.0105

def dlarge (k : ℕ) := majD 3 k*250
def offUnit (k : ℕ) := if k = 0 then 0 else 1
def relativeSignal (i : Fin 13) (k : ℕ) : ℤ :=
  indexU i 0 k - (if k=1 then 3200000000000000000 else 0)

theorem large_cut_table : ∀ j, 100*scaleVal dlarge (indexCut j) < 134*arcScale := by decide +kernel

theorem large_cell_table : ∀ i, 100*scaleVal dlarge (intervalRow i) < 134*arcScale ∧
    100*(scaleVal dlarge (relativeSignal i)+scaleU dlarge offUnit i) < 39*arcScale ∧
    100*scaleU dlarge (majT 2) i < 150*arcScale ∧
    100*scaleU (majT 3) oneT i < 4500*arcScale ∧
    100*scaleU (majT 3) (majT 2) i < 4600*arcScale := by decide +kernel

theorem large_controls (ht : phaseLarge τ) :
    boundedZ (phaseT τ) (majT 3) ∧ boundedZ (phaseD τ) dlarge := by
  have hh : ‖sArg τ‖ ≤ (↑(3:ℕ):ℝ) := by
    rw [sArg,norm_div,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num]
    exact (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 0.004)).trans (by norm_num)
  refine ⟨T_major hh,fun k => ?_⟩
  rw [phaseD,dlarge,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
  push_cast
  exact mul_le_mul_of_nonneg_right (D_major hh k) (by norm_num)

theorem large_relative (i : Fin 13) (τ : ℂ) :
    phaseOp (relativeSignal i) (phaseD τ) = phaseOp (indexU i 0) (phaseD τ) - 1 := by
  simp only [phaseOp,relativeSignal,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,sub_div]
  congr 1
  simp [apply_ite,ite_mul,phaseD,Ddisk,arcScale]
  norm_num

theorem large_velocity (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖velocityDisk i τ x-1‖ ≤ 0.39 := by
  have hh : boundedZ (offT x) offUnit := by
    intro k
    by_cases h : k = 0
    · simp [offT,offUnit,h]
    simpa only [offT,offUnit,oneT,h,if_false] using real_control hx k
  have hd := (large_controls ht).2
  have he : velocityDisk i τ x-1 = phaseOp (relativeSignal i) (phaseD τ) +
      doubleOp i (phaseD τ) (offT x) := by
    rw [large_relative,←off_constant,velocityDisk]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hb := add_le_add (norm_phaseOp (relativeSignal i) hd) (norm_doubleOp i hd hh)
  rw [←add_div,←Nat.cast_add] at hb
  exact (numerical_limit hb (large_cell_table i).2.1).le.trans (by norm_num)

theorem large_spatial (hx : |x| ≤ 1.15) : boundedZ (rowT x) (majT 2) := by
  have he : ‖(x:ℂ)‖ ≤ (↑(2:ℕ):ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  exact T_major he

theorem large_profile (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖signalDisk i τ x‖ ≤ 45 :=
  (numerical_limit (norm_doubleOp i (large_controls ht).1 (real_control hx))
    (large_cell_table i).2.2.2.1).le.trans (by norm_num)

theorem large_displacement {F : ℂ → ℂ} {K : ℝ} (hd : Differentiable ℂ F)
    (hb : ∀ z, phaseLarge z → ‖deriv F z‖ ≤ K)
    (ht : phaseLarge τ) : ‖F τ-F pinned‖ ≤ K*‖τ-(pinned:ℂ)‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z)
    (fun z hz => hb z (by rw [Metric.mem_closedBall,dist_eq_norm] at hz;exact hz))
    (convex_closedBall (pinned:ℂ) 0.0105) (Metric.mem_closedBall_self (by norm_num))
    (by rw [Metric.mem_closedBall,dist_eq_norm];exact ht)

theorem large_span (ht : phaseLarge τ) (i : Fin 13) :
    ‖diskLength i τ-(phaseLength pinned i:ℂ)‖ ≤ 0.0141 := by
  have hh := large_displacement (F:=diskLength i) (K:=1.34)
    (fun z => (disk_derivatives i z 0).1.differentiableAt)
    (fun z hz => by
      rw [(disk_derivatives i z 0).1.deriv]
      exact (numerical_limit (norm_phaseOp _ (large_controls hz).2)
        (large_cell_table i).1).le.trans (by norm_num)) ht
  rw [show diskLength i pinned = (phaseLength pinned i:ℂ) from length_extension i pinned] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1.34)).trans (by norm_num))

theorem large_node (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖diskNode i τ x‖ ≤ 50 ∧ |(diskNode i τ x).im| ≤ 0.0141 := by
  have hh := large_displacement (F:=fun a => diskNode i a x) (K:=1.34)
    (fun z => (disk_derivatives i z x).2.2.1.differentiableAt)
    (fun z hz => by
      rw [(disk_derivatives i z x).2.2.1.deriv]
      exact (node_real_bound (g:=phaseD z) (fun j =>
        (numerical_limit (norm_phaseOp _ (large_controls hz).2)
          (large_cut_table j)).trans_le (by norm_num)) hx i).le) ht
  try dsimp only at hh
  rw [diskNode_real,funext switch_zero] at hh
  obtain ⟨ha,_,hb⟩ := small_motion hh (point_radius hx i)
  unfold phaseLarge at ht
  exact ⟨by linarith only [ha,ht],by linarith only [hb,ht]⟩

theorem large_imag (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    |(signalDisk i τ x).im-τ.im| ≤ 0.0041 ∧ |(signalDisk i τ x).im| ≤ 0.0146 := by
  have hd (z : ℂ) : HasDerivAt (fun a => signalDisk i a x-a) (velocityDisk i z x-1) z :=
    (signal_calculus i z x).1.sub (hasDerivAt_id' z)
  have hh := large_displacement (F:=fun a => signalDisk i a x-a) (K:=0.39)
    (fun z => (hd z).differentiableAt)
    (fun z hz => by rw [(hd z).deriv];exact large_velocity hz hx i) ht
  have hi := (Complex.abs_im_le_norm _).trans hh
  try dsimp only at hi
  rw [profile_extension,Complex.sub_im,Complex.sub_im,Complex.sub_im,Complex.ofReal_im,
    Complex.ofReal_im,sub_zero,sub_zero] at hi
  have hτ := (Complex.abs_im_le_norm _).trans ht
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hτ
  unfold phaseLarge at ht
  exact ⟨by linarith only [hi,ht],by linarith only [(abs_sub_abs_le_abs_sub _ _).trans hi,hτ,ht]⟩

theorem large_extended (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (i : Fin 13) :
    ‖signalDisk i τ x‖ ≤ 46 ∧ |(signalDisk i τ x).im| ≤ 0.016 ∧ ‖diskNode i τ x‖ ≤ 56 := by
  refine ⟨(numerical_limit (norm_doubleOp i (large_controls ht).1 (large_spatial hx))
    (large_cell_table i).2.2.2.2).le.trans (by norm_num),?_,?_⟩
  · have hh := large_displacement (F:=fun a => signalDisk i a x) (K:=1.5)
      (fun z => (signal_calculus i z x).1.differentiableAt)
      (fun z hz => by
        rw [(signal_calculus i z x).1.deriv]
        exact (numerical_limit (norm_doubleOp i (large_controls hz).2 (large_spatial hx))
          (large_cell_table i).2.2.1).le.trans (by norm_num)) ht
    have hi := (Complex.abs_im_le_norm _).trans hh
    try dsimp only at hi
    rw [profile_extension,Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1.5)).trans (by norm_num))
  have hl := (norm_sub_norm_le _ _).trans (large_span ht i)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wide_width_positive (by norm_num) i)] at hl
  have hm := (large_node ht (by norm_num : |(0:ℝ)| ≤ 1) i).1
  have he : diskNode i τ x = diskLength i τ/2*(x:ℂ)+diskNode i τ 0 := by
    rw [diskNode,diskNode,nodeOp,nodeOp,diskLength,mul_zero,zero_add]
  rw [Complex.ofReal_zero] at hm
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ?_ hm).trans (by norm_num : (6:ℝ)+50 ≤ 56))
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hu : ‖diskLength i τ‖/2 ≤ 4.6 := by linarith only [hl,(length_full (by norm_num : |pinned-pinned| ≤ 0.004) i).2]
  exact (mul_le_mul hu hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath.WideSample
end
end

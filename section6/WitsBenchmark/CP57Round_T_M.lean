/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP57Short

@[expose] public section

/-! ### CP57Round_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Metric
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {θ ϕ x y : ℝ} {F : ℂ → ℂ}

def roundedPhase (j : ℕ) := phase+0.00026*roundedCos 10 j
theorem rounded_phase (j : ℕ) : |roundedPhase j-phase| ≤ 0.004 := by
  rw [roundedPhase,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (rounded_bound _ _)).trans (by norm_num)

theorem phase_difference {j : ℕ} (hj : j ≤ 10) :
    |phasePoint (node 10 j)-roundedPhase j| ≤ 8e-58 := by
  rw [phasePoint,roundedPhase,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hj) (by norm_num)).trans (by norm_num)

theorem rounded_phase_lip {j : ℕ} (hj : j ≤ 10)
    (hd : ∀ z, phaseLarge z → DifferentiableAt ℂ F z)
    (hb : ∀ z, phaseLarge z → ‖F z‖ ≤ 1e15) :
    |(F (phasePoint (node 10 j))).re-(F (roundedPhase j)).re| ≤ 2e-40 := by
  have hs (z : ℂ) (hz : z ∈ closedBall (pinned:ℂ) (0.004+0.005)) : phaseLarge z := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hz.trans (by norm_num)
  have he := disk_lip (F:=F) (r:=0.004) (c:=(pinned:ℂ)) (M:=1e15)
    (x:=phasePoint (node 10 j)) (y:=roundedPhase j)
    (fun z hz => hd z (hs z hz)) (fun z hz => hb z (hs z hz))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (range10 (node 10 j)))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (rounded_phase j))
  exact he.trans ((mul_le_mul_of_nonneg_left (phase_difference hj)
    (by norm_num : (0:ℝ) ≤ 1e15*0.005⁻¹)).trans (by norm_num))

theorem rounded_energy_diff {j : ℕ} (hj : j ≤ 10) :
    |originalEnergy classical (phasePoint (node 10 j))-meshEnergy (roundedPhase j)| ≤ 3.1e-33 := by
  have hh := rounded_phase_lip (F:=complexEnergy) hj (fun _ => complex_energy_diff)
    (fun _ => complex_energy_bound)
  have hs := abs_sub_le (originalEnergy classical (phasePoint (node 10 j)))
    (complexEnergy (phasePoint (node 10 j))).re (complexEnergy (roundedPhase j)).re
  have ht := error_energy (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_energy_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_energy (range10 (node 10 j))) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_jump_diff {j : ℕ} (hj : j ≤ 10) :
    |jumpEnergy classical (phasePoint (node 10 j))-meshJump (roundedPhase j)| ≤ 2.3e-33 := by
  have hh := rounded_phase_lip (F:=complexJumps) hj (fun _ => complex_jumps_diff)
    (fun _ => complex_jumps_bound)
  have hs := abs_sub_le (jumpEnergy classical (phasePoint (node 10 j)))
    (complexJumps (phasePoint (node 10 j))).re (complexJumps (roundedPhase j)).re
  have ht := error_jumps (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_jump_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_jumps (range10 (node 10 j))) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_slope_phase {j : ℕ} (hj : j ≤ 10) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 (phasePoint (node 10 j))) (phasePoint (node 10 j)) i x -
      rowG (fitted0 (roundedPhase j)) (roundedPhase j) i x| ≤ 3e-40 := by
  have hh := rounded_phase_lip (F:=fun z => cRow false true i z x) hj
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num))
  have ht := slope_approx (rounded_phase j) i hx
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add (slope_approx (range10 (node 10 j)) i hx)
    ((abs_sub_le _ _ _).trans (add_le_add hh ht))).trans (by norm_num))

theorem rounded_strip_diff {j k : ℕ} (hj : j ≤ 10) (hk : k ≤ 24) (i : Cell) :
    |onCell classical i (phasePoint (node 10 j)) (node 24 k) -
      val430 (strip430 (roundedPhase j) i (roundedCell k))| ≤ 5.1e-14 := by
  let x := 1.15*Real.cos (node 24 k)
  let θ := phasePoint (node 10 j)
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hi : inCell i 1.15 θ (node 24 k) = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  have h₀ := rounded_slope_phase hj i hx
  have h₁ := rounded_slope_cell (rounded_phase j) hk i
  have h₂ := strip_error (rounded_phase j) i (rounded_cell k)
  have h₃ := strip430_error (rounded_phase j) i (rounded_cell k)
  rw [abs_sub_comm] at h₃
  change |onCell classical i θ _ - _| ≤ _
  rw [onCell,hi,physical_source_row classical (range10 (node 10 j)),actual_fitted (range10 (node 10 j))]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ ((abs_sub_le _ _ _).trans
    (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))))).trans (by norm_num))

structure RationalSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 10 → 10^32*weightedEnergy (roundedPhase j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 10 → 10^33*weightedJumps (roundedPhase j) ≤ 147*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 10 →
    10^14*|strip430 (roundedPhase j) i (roundedCell k)| ≤ 114*(d430:ℤ)

theorem RationalSamples.physical (h : RationalSamples) : Samples10 := by
  intro j hj
  refine ⟨?_,?_,?_⟩
  · unfold sample10
    let θ := roundedPhase j
    have hu : 10^32*(weightedEnergy θ:ℝ) ≤ 299*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (weightedEnergy θ:ℝ)/(d430:ℝ)^3 ≤ 2.99e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := energy_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_energy_diff hj)).2,he,hh]
  · unfold sample10
    let θ := roundedPhase j
    have hu : 10^33*(weightedJumps θ:ℝ) ≤ 147*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (weightedJumps θ:ℝ)/(d430:ℝ)^3 ≤ 1.47e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := jumps_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_jump_diff hj)).2,he,hh]
  · intro i k hk
    unfold sample10
    let θ := roundedPhase j
    let z := roundedCell k
    have hu : 10^14*|(strip430 θ i z:ℝ)| ≤ 114*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.14e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    linarith only [he,(abs_sub_abs_le_abs_sub _ _).trans (rounded_strip_diff hj hk i)]


theorem nominal_from_rational (h : RationalSamples) (ht : |θ-phase| ≤ 0.00026) :
    NominalTests classical θ := nominal10 h.physical ht

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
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

/-! ### CP70SharpPin_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.PinAccuracy
open Parameters V11 Flow
open Wits.Gaussian.V13.Discrete
open Complex (I)
open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ}
variable {F : ℂ → ℂ} {A B D M W : ℝ} {q : Bool}
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 3200
set_option autoImplicit false
set_option Elab.async false
section
variable {z : ℂ}

def nearPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 14 then rWeight m U x j else 0
def farPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 14 then 0 else rWeight m U x j
def farTotal (m U : ι → ℝ) (a x : ℝ) := ∑ j, farPart m U a x j

theorem clip_order (x : ℝ) (hu : |u| ≤ 45) (hf : ¬ |u-clipped44 x| ≤ 14)
    (hn : |w-clipped44 x| ≤ 14) :
    (x-clipped44 x)*(u-w) ≤ 0 := by
  have ho := lt_abs.mp (lt_of_not_ge hf)
  obtain ⟨hl,hr⟩ := abs_le.mp hn
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  rcases le_or_gt x (-44) with h|h
  · have he : clipped44 x = -44 := max_eq_left ((min_le_right _ _).trans h)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [he,h])
      (by rcases ho with h'|h' <;> linarith only [h1,hr,he,h'])
  rcases le_or_gt x 44 with h'|h'
  · rw [show clipped44 x=x by rw [clipped44,min_eq_right h',max_eq_right h.le],sub_self,zero_mul]
  have he : clipped44 x = 44 := by rw [clipped44,min_eq_left h'.le,max_eq_right (by norm_num)]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [he,h'])
    (by rcases ho with h''|h'' <;> linarith only [h2,hl,he,h''])


theorem density_split (m U : ι → ℝ) (a x : ℝ) :
    rDensity m U x = farTotal m U a x + ∑ j, nearPart m U a x j := by
  rw [rDensity,farTotal,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [farPart,nearPart]
  split <;> simp

theorem tilt_compare (h : StripData m U) (x : ℝ) (i j : ι) :
    farPart m U (clipped44 x) x i * nearPart m U (clipped44 x) (clipped44 x) j ≤
      farPart m U (clipped44 x) (clipped44 x) i * nearPart m U (clipped44 x) x j := by
  unfold farPart nearPart
  by_cases hi : |U i-clipped44 x| ≤ 14
  · simp [hi]
  by_cases hj : |U j-clipped44 x| ≤ 14
  · simp only [if_neg hi,if_pos hj,rWeight]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (m i) (gauss (clipped44 x-U i))]
    exact mul_le_mul_of_nonneg_left (gaussian_tilt (clip_order x (h.limits i) hi hj))
      (mul_pos (h.positive _) (h.positive _)).le
  simp [hj]

theorem fraction_shrinks (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x * rDensity m U (clipped44 x) ≤
    farTotal m U (clipped44 x) (clipped44 x)*rDensity m U x := by
  rw [density_split m U (clipped44 x) (clipped44 x),density_split m U (clipped44 x) x,
    mul_add,mul_add,mul_comm (farTotal m U (clipped44 x) (clipped44 x))
      (farTotal m U (clipped44 x) x),add_le_add_iff_left]
  rw [farTotal,farTotal,Finset.sum_mul_sum,Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tilt_compare h x i j


theorem posterior_fraction (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x / rDensity m U x ≤
    farTotal m U (clipped44 x) (clipped44 x)/rDensity m U (clipped44 x) :=
  (div_le_div_iff₀ (real_weight_pos h _) (real_weight_pos h _)).mpr (fraction_shrinks h x)


theorem turn_cos (ht : |t| ≤ 0.096) (hu : |u-a| ≤ 14) :
    0.224 < Real.cos ((u-a)*t) := by
  have he : |(u-a)*t| ≤ 14*0.096 := by
    rw [abs_mul]
    exact mul_le_mul hu ht (abs_nonneg _) (by norm_num)
  rw [←Real.cos_abs]
  have ha : 0.224 < Real.cos (14*0.096) := by rw [show (14:ℝ)*0.096=16*84e-3 by norm_num];exact cos_1344
  exact ha.trans_le
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_d4]) he)

theorem slim_tail : 2*Real.exp (-98) < 0.001*Real.exp (-80) := by
  rw [show (-98:ℝ) = -18+ -80 by norm_num,Real.exp_add,←mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
    (show (2.718:ℝ)^18 ≤ Real.exp 18 by simpa using exp_lower_nat 18))
    (by norm_num : (0:ℝ)≤2)).trans_lt ?_
  norm_num


theorem small_weight_tail (h : StripData m U) (a : ℝ) :
    farTotal m U a a < 2*Real.exp (-98) := by
  have hc : unitFactor < 0.4 := normal_hull.2.trans (by norm_num)
  have he : (∑ i, m i)*(unitFactor*Real.exp (-98)) < 2*Real.exp (-98) := by
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right h.total norm_pos.le).trans_lt
      (by linarith only [hc])) (Real.exp_pos _)
  rw [Finset.sum_mul] at he
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) he
  rw [farPart]
  split
  · exact (mul_pos (h.positive _) (mul_pos norm_pos (Real.exp_pos _))).le
  next hj =>
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) (lt_of_not_ge hj).le 2
    rw [abs_sub_comm,sq_abs] at hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hs])) norm_pos.le) (h.positive _).le


theorem relative_far (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x < 0.001*rDensity m U x := by
  have hl := (small_weight_tail h (clipped44 x)).trans
    (slim_tail.trans (mul_lt_mul_of_pos_left (real_floor h (clip_bounds x)) (by norm_num)))
  exact (div_lt_iff₀ (real_weight_pos h x)).mp ((posterior_fraction h x).trans_lt
    ((div_lt_iff₀ (real_weight_pos h _)).mpr hl))

theorem rotate_weight (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.096) (j : ι) :
    0.224*rWeight m U x j-1.224*farPart m U (clipped44 x) x j ≤
      rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have hp := weight_pos h x j
  rw [farPart]
  split
  next hj => linarith only [mul_le_mul_of_nonneg_left (turn_cos ht hj).le hp.le]
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((U j-clipped44 x)*t)) hp.le]


theorem strip_projection (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.096) :
    0.22*rDensity m U x <
      ∑ j, rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => rotate_weight h x ht j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←rDensity,←farTotal] at he
  linarith only [he,relative_far h x,real_weight_pos h x]

theorem strip_modulus (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    0.22*(∑ j, ‖cWeight m U z j‖) < ‖cDensity m U z‖ := by
  have hh := mul_lt_mul_of_pos_right (strip_projection h z.re hz) (Real.exp_pos (z.im^2/2))
  rw [←rotated_mass,mul_assoc] at hh
  have ht := hh.trans_le (Complex.re_le_norm _)
  rw [norm_mul,tiltRotation,Complex.norm_exp_ofReal_mul_I,one_mul] at ht
  simp only [cWeight_norm h,←Finset.sum_mul]
  exact ht

theorem strip_nonzero (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    cDensity m U z ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (strip_modulus h hz))

theorem receiver_modulus (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    ‖cReceiver m U z‖ < 206 := by
  have hp := norm_pos_iff.mpr (strip_nonzero h hz)
  rw [cReceiver,norm_div,div_lt_iff₀ hp,cMoment]
  have hb : ‖∑ j, cWeight m U z j * (U j:ℂ)‖ ≤ 45*(∑ j, ‖cWeight m U z j‖) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.limits j) (norm_nonneg _)
  linarith only [hp,hb,strip_modulus h hz]

theorem strip_analytic (h : StripData m U) (hz : |z.im| ≤ 0.096) :
    AnalyticAt ℂ (cReceiver m U) z := by
  have hd : Differentiable ℂ (cDensity m U) := by unfold cDensity cWeight complexPhi;fun_prop
  have hn : Differentiable ℂ (cMoment m U) := by unfold cMoment cWeight complexPhi;fun_prop
  exact (hn.analyticAt z).div (hd.analyticAt z) (strip_nonzero h hz)


theorem gaussian_scale (ht : |t| ≤ 0.096) :
    Real.exp (t^2/2) ≤ 1.005 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  refine (Real.exp_le_exp.mpr (by linarith only [hh] : t^2/2 ≤ 0.0047)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem weighted_factor (q : Bool) {e z : ℂ} {d : ℝ} (he : ‖e‖ ≤ 252) (hz : ‖z‖ ≤ |d|+0.096) :
    ‖integrandFactor q e z‖*1.005 ≤ 75000+d^2*25000 := by
  cases q
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg d]
  rw [integrandFactor,if_pos rfl,norm_mul]
  have hh := mul_le_mul he (norm_add_le (1:ℂ) (e*z/2)) (norm_nonneg _) (by norm_num)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat] at hh
  have hl : 2*|d| ≤ 1+d^2 := by nlinarith only [sq_nonneg (|d|-1),sq_abs d]
  linarith only [hh,hl,mul_le_mul he hz (norm_nonneg _) (by norm_num),sq_nonneg d]

theorem strip_dominance (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.096)
    (q : Bool) (x : ℝ) :
    ‖stripRow q m U u (yStrip x t)‖ ≤ 1.25*polyMajor u x := by
  have he : ‖(u:ℂ)-cReceiver m U (yStrip x t)‖ ≤ 252 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,receiver_modulus h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2])]
  have hz : ‖yStrip x t-u‖ ≤ |x-u|+0.096 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,(yStrip_values _ _).2,
      Complex.ofReal_im,Complex.ofReal_re,sub_zero]
    linarith only [ht]
  rw [stripRow,norm_mul,exact_envelope,Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,
    (yStrip_values _ _).2,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    mul_left_comm,←mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (gaussian_scale ht) (norm_nonneg _)).trans
      (weighted_factor q he hz)) (bell_positive _).le).trans ?_
  unfold polyMajor
  exact le_of_eq (by ring)


theorem stripRow_analytic (h : StripData m U) (hz : |z.im| ≤ 0.096) (u : ℝ) (q : Bool) :
    AnalyticAt ℂ (stripRow q m U u) z := by
  have hc := strip_analytic h hz
  have hu : AnalyticAt ℂ (fun z : ℂ => z-u) z := analyticAt_id.sub analyticAt_const
  have he : AnalyticAt ℂ (fun z : ℂ => (u:ℂ)-cReceiver m U z) z :=
    analyticAt_const.sub hc
  have hp : AnalyticAt ℂ (fun z : ℂ => complexPhi (z-u)) z := by
    apply Differentiable.analyticAt
    unfold complexPhi
    fun_prop
  unfold stripRow
  apply AnalyticAt.mul _ hp
  cases q
  · exact he.pow 2
  exact he.mul (analyticAt_const.add ((he.mul hu).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)))

theorem stripRow_integral (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.096) (q : Bool) :
    Integrable (fun x : ℝ => stripRow q m U u (yStrip x t)) ∧
    (∫ x : ℝ, ‖stripRow q m U u (yStrip x t)‖) ≤ 10^5 := by
  have hc : Continuous (fun x : ℝ => stripRow q m U u (yStrip x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h' : |(yStrip x t).im| ≤ 0.096 := by rwa [(yStrip_values _ _).2]
    have hx : ContinuousAt (fun s : ℝ => yStrip s t) x := by unfold yStrip;fun_prop
    change ContinuousAt (stripRow q m U u ∘ (fun s : ℝ => yStrip s t)) x
    exact ContinuousAt.comp (f:=fun s : ℝ => yStrip s t) (g:=stripRow q m U u)
      (stripRow_analytic h h' u q).continuousAt hx
  have hi := (major_integral u).1.const_mul (1.25:ℝ)
  have he := ae_of_all volume (strip_dominance h hu ht q)
  have hh := hi.mono' hc.aestronglyMeasurable he
  refine ⟨hh,(integral_mono_ae hh.norm hi he).trans ?_⟩
  rw [integral_const_mul,(major_integral u).2]
  norm_num


theorem mesh_135 : 2*10^5/(Real.exp (2*Real.pi*135*0.096)-1) < 2/10^30 := by
  have he := (exp_lower_nat 81).trans (Real.exp_le_exp.mpr
    (show (81:ℕ) ≤ 2*Real.pi*135*0.096 by norm_num;linarith [Real.pi_gt_d2]))
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ)<Real.exp (2*Real.pi*135*0.096)-1)]
  linarith only [he]


def Observed135 (θ : ℝ) : Prop :=
  ∀ (q : Bool) (x u : ℝ), |x| ≤ 50 → |u| ≤ 45 →
    |mesh135 q θ x u-shortRow q (gridFit θ) x u| ≤ 1/10^29


def StripRows (θ : ℝ) : Prop := ∀ q : Bool, ∀ u : ℝ, |u| ≤ 45 →
    ∃ (F : ℂ → ℂ) (D : ℝ), Band F (1/0.096) (10^5) D ∧
      ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)


theorem grid135_integral (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (h : Band F (1/0.096) (10^5) D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 2.1/10^30 := by
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.096)
    (by norm_num)).trans_lt mesh_135
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := grid135_tail ht hu h hf
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem observed135_of_strip (ht : |θ-pinned| ≤ 0.000000035) (hs : StripRows θ) :
    Observed135 θ := by
  intro q x u _ hu
  obtain ⟨F,D,h,hf⟩ := hs q u hu
  refine (abs_sub_le _ (row0 q (gridFit θ) x u) _).trans ?_
  have hr := real_trunc (measurable_grid θ) (grid_fit_range ht) hu q x
  refine (add_le_add le_rfl hr.le).trans ?_
  rw [mesh135,real_row,add_sub_add_left_eq_sub]
  exact (add_le_add (grid135_integral ht hu h hf).le le_rfl).trans (by norm_num)


theorem strip_band (h : StripData m U) (hu : |u| ≤ 45) (q : Bool) :
    Band (stripRow q m U u) (1/0.096) (10^5) (600000*Real.exp (u^2)) where
  large := by norm_num
  pos := by norm_num
  decay := by positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact stripRow_analytic h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2]) u q
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact (strip_dominance h hu ht q x).trans (poly_decay u x)
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    exact stripRow_integral h hu ht q

theorem nominal_strip (ht : |θ-pinned| ≤ 0.000000035) : StripRows θ := by
  intro q u hu
  refine ⟨_,_,strip_band (actual_nominal ht) hu q,?_⟩
  intro y
  rw [stripRow,receiver_real_line,part_cast,integrandC]

theorem phase_grid_exact (ht : |θ-pinned| ≤ 0.000000035) : Observed135 θ :=
  observed135_of_strip ht (nominal_strip ht)



end
section
variable {z : ℝ}
theorem mesh_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 58) :
    ∃ i j, |y-nodeSignal θ i j| ≤ 13.5 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hh⟩ := central_grid ht hc
    exact ⟨i,j,hh.le.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h := terminal_band ht 0
  rcases lt_abs.mp hc with ha|ha
  · obtain ⟨_,hv⟩ := abs_lt.mp (grid_amplitude ht 12 0)
    refine ⟨12,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hu,h.2,hv,ha]
  obtain ⟨hv,_⟩ := abs_lt.mp (grid_amplitude ht 0 0)
  refine ⟨0,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,h.1,hv,ha]


theorem phase_density (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 58) :
    Real.exp (-151) < gridDensity θ y := by
  obtain ⟨i,j,h⟩ := mesh_witness ht hy
  refine lt_of_lt_of_le ?_ (retain_one ht y i j)
  rw [show (-151:ℝ) = -(59+92) by norm_num]
  exact signal_contribution ht y 92 (by nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2])


theorem exp151 : 2/10^66 < Real.exp (-151) := by
  rw [Real.exp_neg,←one_div,lt_div_iff₀ (Real.exp_pos _)]
  have h : Real.exp 151 ≤ (2.72:ℝ)^151 := by
    rw [show (151:ℝ)=(151:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2/10^66)).trans_lt ?_
  norm_num



theorem central_lower (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    1/10^66 < approxMass θ k := by
  have hl : |grid135 k| ≤ 60 := hk.trans (by norm_num)
  linarith only [exp151,phase_density ht hk,(abs_le.mp (mass430_error ht hl)).1]
theorem mean430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    |approxMean θ k/approxMass θ k-gridFit θ (grid135 k)| ≤ 2/10^40 := by
  have hm := central_lower ht hk
  have hp : 0 < approxMass θ k := lt_trans (by norm_num) hm
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := norm624 (centered_mean ht (hk.trans (by norm_num)))
  simp only [Finset.sum_sub_distrib] at hh
  rw [phase_orthogonal ht _,sub_zero] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  exact hh.trans (by linarith only [hm])


theorem tightened_fit (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 58) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| ≤ 2/10^40+eps430 := by
  have hp := central_lower ht hk
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  exact (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans
    ((add_le_add (phase_width _) (mean430_error ht hk)).trans (le_of_eq (add_comm _ _)))


theorem rowAtom_gap (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105)
    (he : |b-a| ≤ 2/10^40+2*eps430) (hz : |z-t| ≤ eps430) :
    |rowAtom q b z-rowAtom q a t| ≤ 3/10^36 := by
  have hh : |b| ≤ 91 := by
    linarith only [abs_sub_abs_le_abs_sub b a,ha,he,eps430_tiny]
  have hw : |b+a| ≤ 181 := (abs_add_le _ _).trans (by linarith only [hh,ha])
  have hd : |b^2-a^2| ≤ (2/10^40+2*eps430)*181 := by
    rw [show b^2-a^2 = (b-a)*(b+a) by ring,abs_mul]
    exact mul_le_mul he hw (abs_nonneg _) (by linarith only [eps430_pos])
  cases q
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    linarith only [hd,eps430_tiny]
  rw [rowAtom,rowAtom,if_pos rfl,if_pos rfl,
    show b*(1+b*z/2)-a*(1+a*t/2) =
      (b-a)+((b^2-a^2)*t+b^2*(z-t))/2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := mul_le_mul hd ht (abs_nonneg _) (by linarith only [eps430_pos])
  have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh 2) hz (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le ((b^2-a^2)*t) (b^2*(z-t))
  rw [abs_mul,abs_mul,abs_pow] at h3
  linarith only [h3,h1,h2,eps430_tiny,he]


/- For large observations the posterior is allowed the original bound,
   retaining the Gaussian factor in the error estimate. -/
theorem tail_kernel (ht : |u| ≤ 45) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (hh : ¬ |grid135 k| ≤ 58) : val430 (mesh430 (sf430 u) k) ≤ 1/10^6 := by
  have ha : 13 < |grid135 k - u| := by
    have hx := abs_add_le (grid135 k - u) u
    rw [sub_add_cancel] at hx
    linarith only [ht,hh,hx]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) ha.le 2
  rw [sq_abs] at hs
  have he : Real.exp (-((grid135 k-u)^2/2)) ≤ 1/10^7 := by
    refine (Real.exp_le_exp.mpr (show -((grid135 k-u)^2/2) ≤ -20 by linarith only [hs])).trans ?_
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num)
      (show (2.718:ℝ)^20 ≤ Real.exp 20 by simpa using exp_lower_nat 20)).trans (by norm_num)
  have hg : gauss (grid135 k-u) ≤ 1/10^7 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (normal_hull.2.le.trans (by norm_num))).trans he
  linarith only [hg,(abs_le.mp (likelihood_budget hk ht)).2]

theorem mesh_atom_error (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hu : |u| ≤ 45) {k : ℤ} (hk : k ∈ retained135) :
    |meshAtom q θ u k-rowPart q (gridFit θ) u (grid135 k)| ≤ 3.1/10^32 := by
  have hy := mesh135_range hk
  have he : |u-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add hu (grid_fit_range ht _)).trans (by norm_num))
  have hz : |grid135 k-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hd : |grid135 k-val430 (sf430 u)-(grid135 k-u)| ≤ eps430 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact phase_width _
  rw [meshAtom,row_part_real]
  refine (abs_sub_le _
    (rowAtom q (u-gridFit θ (grid135 k)) (grid135 k-u)*val430 (mesh430 (sf430 u) k)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (kernel430_unit _ _).1]
  refine (add_le_add (b:=3/10^32) ?_
    (mul_le_mul (rowAtom_bound q he hz) (likelihood_budget hy hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)
  by_cases h : |grid135 k| ≤ 58
  · have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
        2/10^40+2*eps430 := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add (phase_width _) (tightened_fit ht h)).trans
        (by linarith))
    exact (mul_le_of_le_one_right (abs_nonneg _) (kernel430_unit _ _).2).trans
      ((rowAtom_gap q he hz hg hd).trans (by norm_num))
  have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
      2/10^31+2*eps430 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (Wits.Gaussian.V13.FixedPath.tightened_fit ht hy)).trans
      (by linarith))
  exact (mul_le_mul (Wits.Gaussian.V13.FixedPath.rowAtom_gap q he hz hg hd)
    (tail_kernel hu hy h) (kernel430_unit _ _).1 (by norm_num)).trans (by norm_num)
end
theorem noise_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool) (hu : |u| ≤ 45) :
    |val430 (noise430 q θ u)-
      (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135| ≤
      eps430+16201*(3.1/10^32)/135 := by
  rw [noise_exact]
  refine (abs_sub_le _ ((∑ k ∈ retained135, meshAtom q θ u k)/135) _).trans
    (add_le_add (phase_width _) ?_)
  rw [←sub_div,←Finset.sum_sub_distrib]
  exact mesh135_sum fun _ hk => mesh_atom_error ht q hu hk


theorem row_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (row430 q θ x u)-mesh135 q θ x u| < 3.73/10^30 := by
  rw [row430,phase_add,mesh135,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (effort_budget q hx hu)
    (noise_budget ht q hu)).trans_lt (by linarith only [eps430_tiny]))


theorem g430_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)| < 3.73/10^30 :=
  row_budget ht _ (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
    (grid_amplitude ht i j).le


theorem jump430_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    |val430 (jump430 θ k)-meshJump θ k| < 7.46/10^30 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [jump430,phase_sub,meshJump,sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (row_budget ht false hl.1 hl.2)
    (row_budget ht false hr.1 hr.2)).trans_le (by norm_num))

theorem g430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-meshG θ i j| ≤ 2/10^29 := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  exact (abs_sub_le _ (mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)) _).trans
    ((add_le_add (g430_error ht i j).le (ho true _ _ hx (grid_amplitude ht i j).le)).trans
      (by norm_num))

theorem jump430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |val430 (jump430 θ k)-costJump true θ k| < 1/10^28 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  refine (abs_sub_le _ (meshJump θ k) _).trans_lt ((add_le_add (jump430_error ht k).le le_rfl).trans_lt ?_)
  rw [costJump,meshJump,costEnd,costEnd,if_pos rfl,if_pos rfl,sub_sub_sub_comm]
  have h := (abs_sub _ _).trans (add_le_add (ho false _ _ hl.1 hl.2) (ho false _ _ hr.1 hr.2))
  linarith only [h]


theorem weighted_product {g w l : ℝ} {m : ℤ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : |l| ≤ 4)
    (hg : |g| ≤ 20000) (ha : |a-g| ≤ 1/10^28)
    (hm : |val430 m-w| ≤ 10261*eps430) :
    |a*val430 m*val430 (sf430 l)-g*w*l| ≤ 10^10*eps430+w*(4/10^28) := by
  have ha' : |a| ≤ 20001 := by linarith only [abs_sub_abs_le_abs_sub a g,ha,hg]
  have hm' : |val430 m| ≤ 2 := by
    have hh := abs_sub_abs_le_abs_sub (val430 m) w
    rw [abs_of_nonneg hw] at hh
    linarith only [hh,hm,hw',eps430_tiny]
  have h1 : |a*val430 m*val430 (sf430 l)-a*val430 m*l| ≤ 20001*2*eps430 := by
    rw [←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm' (abs_nonneg _) (by norm_num)) (phase_width _)
      (abs_nonneg _) (by norm_num)
  have h2 : |a*val430 m*l-a*w*l| ≤ 20001*(10261*eps430)*4 := by
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm (abs_nonneg _) (by norm_num)) hl
      (abs_nonneg _) (by have := eps430_pos;positivity)
  have h3 : |a*w*l-g*w*l| ≤ w*(4/10^28) := by
    rw [←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right ha hw) hl
      (abs_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
  refine (abs_sub_le _ (a*val430 m*l) _).trans ((add_le_add h1 ((abs_sub_le _ (a*w*l) _).trans
    (add_le_add h2 h3))).trans ?_)
  linarith only [eps430_pos]


theorem body430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |reducedBody θ i j-bodyTerm false true θ i j| ≤
      2*10^10*eps430+nodeWeight θ i j*(8/10^28) := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  have hb : |meshG θ i j| ≤ 20000 :=
    (short_range (measurable_grid θ) (grid_fit_range ht) (grid_amplitude ht i j).le hx true).le.trans
    (by norm_num)
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| ≤ 4 := (Complex.abs_re_le_norm _).trans
    (ell_limit (ht.trans (by norm_num)) hz i).le
  have hh := weighted_product (node_positive ht i j).le (node_bounded ht i j) hl hb
    ((g430_short ht ho i j).trans (by norm_num)) (node_weight_error ht i j)
  rw [reducedBody,show bodyTerm false true θ i j =
      2*(meshG θ i j*nodeWeight θ i j*nodeEll θ i j) by simp [bodyTerm,evalG];ring,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh]

theorem seam430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |reducedSeam θ k-costTerm false true θ k| ≤ 5/10^28 := by
  have hx := (at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)).1
  have hl := (seam_speed ht k).2.le.trans (by norm_num : (1.34:ℝ) ≤ 4)
  have hw := (phase_source hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1026:ℝ) ≤ 10261) eps430_pos.le)
  have hu := (source_upper (seam θ k)).trans (by norm_num : (0.08:ℝ) ≤ 1)
  have hh := weighted_product (sourcePdf_pos _).le hu hl (delta_bound ht k true)
    (jump430_short ht ho k).le hw
  rw [reducedSeam,show costTerm false true θ k =
      costJump true θ k*sourcePdf (seam θ k)*cutSpeed θ k by simp [costTerm];ring]
  linarith only [hh,hu,eps430_tiny]

theorem body430_total (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |(∑ i, ∑ j, reducedBody θ i j)-totalBody false true θ| ≤ 8/10^27 := by
  rw [totalBody,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 13) :
      |(∑ j, reducedBody θ i j)-∑ j, bodyTerm false true θ i j| ≤
      ∑ j, (2*10^10*eps430+nodeWeight θ i j*(8/10^28)) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => body430_bound ht ho i j)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [phase_total ht,eps430_tiny]


theorem force430_refined (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |val430 (force430 θ)-force0 θ| < 141/10^28 := by
  have h1 : |(∑ k, reducedSeam θ k)-totalCostTerm false true θ| ≤ 12*(5/10^28) := by
    simp only [totalCostTerm,seamSet,Bool.false_eq_true,if_false,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      seam430_bound ht ho k).trans (by norm_num))
  have h2 : |reducedForce θ-sampledForce θ| ≤ 8/10^27+12*(5/10^28) := by
    rw [reducedForce,sampledForce,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (body430_total ht ho) h1)
  rw [force_exact]
  refine (abs_sub_le _ (reducedForce θ) _).trans_lt ((add_le_add (phase_width _) ((abs_sub_le _
    (sampledForce θ) _).trans (add_le_add h2 le_rfl))).trans_lt ?_)
  rw [abs_sub_comm (sampledForce θ)]
  linarith only [(full_refit_statement ht).2.2.2,eps430_tiny]




open Wits.Gaussian.V14 Wits.Gaussian.V14.Phase


end Wits.Gaussian.V13.FixedPath.PinAccuracy
end
end

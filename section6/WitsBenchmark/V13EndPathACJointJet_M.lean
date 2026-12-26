/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACVelocity

@[expose] public section

/-! ### V13EndPathACJointJet -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

variable {A : Type} [TopologicalSpace A] {T S : A → ℂ}

theorem joint_rate (hT : Continuous T) (l : ℕ → ℤ) :
    Continuous (fun p => phaseOp l (phaseD (T p))) :=
  (show Continuous (fun z => phaseOp l (phaseD z)) from
    continuous_iff_continuousAt.mpr fun z =>
      (phaseOp_diff (g:=phaseD) l (ph_second z)).continuousAt).comp hT

theorem joint_nodeRate (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => nodeRate i (T p) (S p)) :=
  (((joint_rate hT _).div_const _).mul hs).add
    (((joint_rate hT _).add (joint_rate hT _)).div_const _)

theorem joint_velocity (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => velocityDisk i (T p) (S p)) := by
  unfold velocityDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowT z k.val) := continuous_iff_continuousAt.mpr
    fun z => (first_T k.val z).continuousAt
  exact (joint_rate hT _).mul (hr.comp hs)

theorem joint_slope (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => slopeDisk i (T p) (S p)) := by
  unfold slopeDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowD z k.val) := continuous_iff_continuousAt.mpr
    fun z => (second_T k.val z).continuousAt
  exact (joint_op hT _).mul (hr.comp hs)

theorem joint_ell (hT : Continuous T) (hs : Continuous S)
    (hl : ∀ p, diskLength i (T p) ≠ 0) :
    Continuous (fun p => ell i (T p) (S p)) :=
  (joint_velocity hT hs i).sub ((((joint_nodeRate hT hs i).mul
    (joint_slope hT hs i)).mul continuous_const).div (joint_op hT (intervalRow i)) hl)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACSource -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cPdf (z : ℂ) := (unitFactor:ℂ)/5 * Complex.exp (-(z^2/50))

theorem cPdf_bound (hi : |Z.im| ≤ 0.00536) : ‖cPdf Z‖ ≤ 0.081 := by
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

theorem cPdf_real (x : ℝ) : cPdf x = (sourcePdf x:ℂ) := by
  simp only [sourcePdf,sourceShape,cPdf,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem phase_source_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖phaseSource i τ x‖ ≤ 0.37 := by
  change ‖diskLength i τ/2*cPdf (diskNode i τ x)‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  exact (mul_le_mul (div_le_div_of_nonneg_right (length_disk_bound ht i).2 (by norm_num))
    (cPdf_bound (phase_node_bounds ht hx i).2.1) (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

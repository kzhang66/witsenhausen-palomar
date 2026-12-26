/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathZAnchors_M

@[expose] public section

/-! ### V13EndPathZComplexT -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def Tdisk : ℕ → ℂ → ℂ
  | 0,_ => 1
  | 1,z => z
  | n+2,z => 2*z*Tdisk (n+1) z-Tdisk n z
def Ddisk : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,z => 2*Tdisk (n+1) z+2*z*Ddisk (n+1) z-Ddisk n z
def Sdisk : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 0
  | n+2,z => 4*Ddisk (n+1) z+2*z*Sdisk (n+1) z-Sdisk n z

theorem first_T (n : ℕ) (z : ℂ) : HasDerivAt (Tdisk n) (Ddisk n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 1
  | one => exact hasDerivAt_id' z
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' z).const_mul 2).mul hb).sub ha)) (Eq.symm ?_)
    rw [Ddisk,mul_one]

theorem second_T (n : ℕ) (z : ℂ) : HasDerivAt (Ddisk n) (Sdisk n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 0
  | one => exact hasDerivAt_const z 1
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((first_T (n+1) z).const_mul 2).add
      (((hasDerivAt_id' z).const_mul 2).mul hb)).sub ha)) (Eq.symm ?_)
    rw [Sdisk];ring

theorem Treal (n : ℕ) (x : ℝ) : Tdisk n x = (cheb n x:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,Tdisk]
  | one => simp [cheb,Tdisk]
  | more n ha hb => rw [Tdisk,recur,ha,hb];push_cast;rfl

theorem Tweight {R : ℝ} (hr : 1 ≤ R) (hz : 2*‖z‖*R+1 ≤ R^2) (n : ℕ) :
    ‖Tdisk n z‖ ≤ R^n := by
  have hp : 0 < R := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [Tdisk]
  | one =>
    rw [Tdisk,pow_one]
    nlinarith [norm_nonneg z]
  | more n ha hb =>
    rw [Tdisk]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) ha).trans ?_
    convert mul_le_mul_of_nonneg_right hz (show 0 ≤ R^n by positivity) using 1 <;>
      ring

theorem phase_weight (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖Tdisk n z‖ ≤ (5:ℝ)^n :=
  Tweight (by norm_num) (by linarith) n

theorem cell_weight (hz : ‖z‖ ≤ 3.5) (n : ℕ) : ‖Tdisk n z‖ ≤ (7.2:ℝ)^n :=
  Tweight (by norm_num) (by linarith) n

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZDisk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 1000
set_option maxHeartbeats 400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


variable {f : ℝ → ℝ} {B : ℝ} {F : ℂ → ℂ}

structure DiskBound (f : ℝ → ℝ) (F : ℂ → ℂ) (B : ℝ) : Prop where
  diff : DifferentiableOn ℂ F (Metric.closedBall 0 3.5)
  bound : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B
  agrees : ∀ x : ℝ, |x| ≤ 1.001 → (F x).re = f x

def tcoeff (F : ℂ → ℂ) (n : ℕ) := ((cauchyPowerSeries F 0 3.5).coeff n).re

theorem DiskBound.coefficient (h : DiskBound f F B) (n : ℕ) :
    |tcoeff F n| ≤ B*(3.5:ℝ)⁻¹^n := by
  have hI : (∫ θ : ℝ in (0)..2*Real.pi, ‖F (circleMap 0 3.5 θ)‖) ≤ B*(2*Real.pi) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
      (C := B) (f := fun θ => ‖F (circleMap 0 3.5 θ)‖) (by
        intro θ _
        rw [norm_norm]
        apply h.bound
        simp only [norm_circleMap_zero,abs_of_pos (by norm_num : (0:ℝ)<3.5), le_refl])
    rw [sub_zero,abs_of_pos Real.two_pi_pos,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hm := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm,inv_mul_cancel₀ Real.two_pi_pos.ne',mul_one] at hm
  let p := cauchyPowerSeries F 0 3.5
  refine le_trans (Complex.abs_re_le_norm (p.coeff n)) ?_
  have hh : ‖p.coeff n‖ ≤ ‖p n‖ := by
    have h₀ := (p n).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one,Finset.prod_const_one,mul_one] at h₀
    exact h₀
  refine hh.trans ((norm_cauchyPowerSeries_le F 0 3.5 n).trans ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<3.5)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)


end Wits.Gaussian.V13.FixedPath
end
end

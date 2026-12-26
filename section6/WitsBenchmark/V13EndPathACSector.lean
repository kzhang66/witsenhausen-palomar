/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACAngle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def coherent (Z : ℂ) : Prop := 0.8205*‖Z‖ ≤ Z.re

theorem coherent_mul (ha : 0 ≤ a) (h : coherent Z) : coherent (a*Z) := by
  rw [coherent,norm_mul,Complex.norm_of_nonneg ha,Complex.re_ofReal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ha

theorem exp_direction (hz : |Z.im| ≤ 0.595) :
    0.8229*‖Complex.exp Z‖ ≤ (Complex.exp Z).re := by
  rw [Complex.exp_re,Complex.norm_exp,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h
  linarith only [h,Real.one_sub_sq_div_two_le_cos (x:=Z.im)]

theorem sector_gain (ha : 6.58 ≤ a) (hl : ‖L-(a:ℂ)‖ ≤ 0.00536) (hz : |Z.im| ≤ 0.595) :
    coherent (L*Complex.exp Z) := by
  let w := Complex.exp Z
  have hh : 0.8229*‖w‖ ≤ w.re := exp_direction hz
  have hp : 0 ≤ a := by linarith only [ha]
  have hn : ‖L‖ ≤ 1.001*a := by
    have ht := (norm_sub_norm_le L (a:ℂ)).trans hl
    rw [Complex.norm_of_nonneg hp] at ht
    linarith only [ht,ha]
  have hd : |(L*w).re-a*w.re| ≤ 0.001*a*‖w‖ := by
    rw [←Complex.re_ofReal_mul,←Complex.sub_re,←sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,ha]) (norm_nonneg _)
  change 0.8205*‖L*w‖ ≤ (L*w).re
  rw [norm_mul]
  linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_right hn (norm_nonneg w),mul_nonneg hp (norm_nonneg w)]

def phaseSource (i : Fin 13) (τ : ℂ) (x : ℝ) :=
  diskLength i τ/2*((unitFactor:ℂ)/5*Complex.exp (-(diskNode i τ x^2/50)))
def phaseKernel (i : Fin 13) (τ : ℂ) (y x : ℝ) :=
  phaseSource i τ x*complexPhi ((y:ℂ)-signalDisk i τ x)

theorem phaseKernel_split (i : Fin 13) (τ : ℂ) (y x : ℝ) :
    phaseKernel i τ y x =
    ((unitFactor^2/10:ℝ):ℂ)*(diskLength i τ *
      Complex.exp (cExponent (diskNode i τ x) (signalDisk i τ x) y)) := by
  rw [phaseKernel,phaseSource,complexPhi,cExponent,Complex.exp_add]
  push_cast
  ring

theorem phaseKernel_cone (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    coherent (phaseKernel i τ y x) := by
  rw [phaseKernel_split]
  exact coherent_mul (by positivity) (sector_gain (lengths phase_origin i).1.le
    (phase_node_bounds ht hx i).2.2.2.2 (phase_im ht hx hy i))

theorem phaseKernel_arg (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(phaseKernel i τ y x).arg| < 0.61 := arg_sufficient (phaseKernel_cone ht hx hy i)

end Wits.Gaussian.V13.FixedPath

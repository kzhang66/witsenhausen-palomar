/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixKernel
public import Wits.RemoteLog
public import Wits.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal

def spread (v h y : ℝ) :=
  φ (v+h) y - (1+h*(y-v)-h^2/2)*φ v y

theorem spread_pos (v h y : ℝ) : 0 ≤ spread v h y := by
  have hs : φ (v+h) y = Real.exp (h*(y-v)-h^2/2)*φ v y := by
    simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [spread,sub_nonneg,hs]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (h*(y-v)-h^2/2)])
    (phi_pos ..).le

theorem one_gain (v : ℝ) : Integrable (φ v) ∧ (∫ y, φ v y) = 1 := by
  have he := Transfer.shift v (measurable_const (a:=(1:ℝ)))
  have hi := (Transfer.shift_iff v (measurable_const (a:=(1:ℝ)))).mp (integrable_const _)
  simpa [φ] using And.intro hi he.symm

def envelope (v y : ℝ) := (1+(y-v)^2)/2*φ v y

theorem average (v : ℝ) :
    Integrable (envelope v) ∧ (∫ y, envelope v y) = 1 := by
  have hg : Measurable (fun y : ℝ => (1+(y-v)^2)/2) := by fun_prop
  have hi := (Transfer.shift_iff v hg).mp (by
    simp only [add_sub_cancel_left]
    exact ((integrable_const _).add unit_second.1).div_const _)
  refine ⟨hi,?_⟩
  unfold envelope φ
  rw [←Transfer.shift v hg]
  simp only [add_sub_cancel_left]
  have hb : Integrable (fun z : ℝ => z^2) noise ∧ (∫ z : ℝ, z^2 ∂noise) = 1 := unit_second
  rw [integral_div,integral_add (integrable_const _) hb.1,hb.2]
  norm_num

theorem moving_mean (v h : ℝ) :
    Integrable (spread v h) ∧ (∫ y, spread v h y) = h^2/2 := by
  have hg : Measurable (fun y : ℝ => 1+h*(y-v)-h^2/2) := by fun_prop
  have hi := (Transfer.shift_iff v hg).mp (by
    simp only [add_sub_cancel_left]
    exact ((integrable_const _).add (Remote.centered_noise.1.const_mul h)).sub (integrable_const _))
  refine ⟨(one_gain _).1.sub hi,?_⟩
  change Integrable (fun y => (1+h*(y-v)-h^2/2)*φ v y) at hi
  unfold spread
  rw [integral_sub (one_gain _).1 hi,(one_gain _).2]
  unfold φ
  rw [←Transfer.shift v hg]
  simp only [add_sub_cancel_left]
  have h₀ : Integrable (fun z : ℝ => 1+h*z) noise := (integrable_const _).add (Remote.centered_noise.1.const_mul h)
  rw [integral_sub h₀ (integrable_const _),
    integral_add (integrable_const _) (Remote.centered_noise.1.const_mul h),
    integral_const_mul,Remote.centered_noise.2]
  simp
end Signal
end Wits.Gaussian.V14.RayProof

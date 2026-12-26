/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathDifferential
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem observation_cont (h : Data μ U V M) (a : ℝ) :
    Continuous (mass μ U V a) ∧ Continuous (post μ U V a) ∧
    Continuous (postD μ U V a) ∧ Continuous (fit μ U V a) ∧
    Continuous (firstVar μ U V a) ∧ Continuous (secondVar μ U V a) := by
  have h₀ : Continuous (mass μ U V a) :=
    parameter_cont h (F:=fun y => bell y a)
      (by unfold Function.uncurry bell gauss atTime;fun_prop)
  have h₁ : Continuous (post μ U V a) :=
    (parameter_cont h (F:=fun y => factor y 0 a)
      (by unfold Function.uncurry factor bell gauss atTime;fun_prop)).div₀
      h₀ (fun y => (mass_pos h a y).ne')
  have h₂ : Continuous (fun y => avg μ U V (l1 y (post μ U V a y) a)) :=
    parameter_cont h (F:=fun y => l1 y (post μ U V a y) a)
      (by unfold Function.uncurry l1 Flow.D gauss atTime;fun_prop)
  have h₃ : Continuous (postD μ U V a) := h₂.div₀ h₀ (fun y => (mass_pos h a y).ne')
  refine ⟨h₀,h₁,h₃,?_,?_,?_⟩
  · apply parameter_cont h (F:=fun y => cost y (post μ U V a y) a)
    unfold Function.uncurry cost bell gauss atTime;fun_prop
  · apply parameter_cont h (F:=fun y => change y (post μ U V a y) a)
    unfold Function.uncurry change bell gauss atTime;fun_prop
  · exact (parameter_cont h (F:=fun y => diag y (post μ U V a y) a)
      (by unfold Function.uncurry diag bell gauss atTime;fun_prop)).sub
        ((continuous_const.mul h₃).mul h₂)

theorem mass_bound (h : Data μ U V M) (a y : ℝ)
    {F : ℝ × ℝ → ℝ} (hc : Continuous F) {B : ℝ}
    (hb : ∀ p ∈ squareBox M, |F p| ≤ B*bell y a p) :
    |avg μ U V F| ≤ B*mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  rw [mass,avg,avg,←integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono_ae (average_integrable h hc).abs (hi.const_mul B)
      ((data_ae h).mono fun x hx => hb _ hx))

theorem mean_bound (h : Data μ U V M) {R : ℝ} (hu : ∀ p ∈ squareBox M, |atTime a p| ≤ R)
    (y : ℝ) : |post μ U V a y| ≤ R := by
  have hi := mass_pos h a y
  rw [post,abs_div,abs_of_pos hi,div_le_iff₀ hi]
  apply mass_bound h a y (by unfold factor bell gauss atTime;fun_prop)
  intro p hp
  rw [factor,sub_zero,abs_mul,abs_of_pos (bell_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (hu p hp) (bell_pos _ _ _).le

end Wits.Gaussian.V13.FixedPath

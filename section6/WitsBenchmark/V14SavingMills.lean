/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCaps
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central Geo

def integralMoment (p : Parameters) : ℕ → ℝ → ℝ
  | 0 => Geo.tail p
  | 1 => fun x => 25*dens p x-x*Geo.tail p x
  | n+2 => fun x => 25*((n:ℝ)+1)*integralMoment p n x-x*integralMoment p (n+1) x

theorem moment_step (p : Parameters) (n : ℕ) :
    integralMoment p (n+2) =
    fun x => 25*((n:ℝ)+1)*integralMoment p n x-x*integralMoment p (n+1) x := by
  rw [integralMoment]

theorem derivative_moment (hp : p.σ=5) (n : ℕ) (x : ℝ) :
    HasDerivAt (integralMoment p (n+1)) (-((n:ℝ)+1)*integralMoment p n x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change HasDerivAt (integralMoment p 1) _ _
    rw [integralMoment,integralMoment]
    convert ((dens_diff hp x).const_mul 25).fun_sub ((hasDerivAt_id' x).fun_mul (tail_diff hp x)) using 1
    norm_num
    ring
  | one =>
    have hd := ((dens_diff hp x).const_mul 25).fun_sub ((hasDerivAt_id' x).fun_mul (tail_diff hp x))
    rw [moment_step p 0]
    convert ((tail_diff hp x).const_mul (25*((0:ℕ):ℝ)+25)).fun_sub ((hasDerivAt_id' x).fun_mul hd) using 1
    all_goals simp only [integralMoment,Nat.cast_zero,Nat.cast_one]
    all_goals ring
  | more n ih ik =>
    rw [show n+2+1=n+1+2 by omega,moment_step p (n+1)]
    convert (ih.const_mul (25*(((n+1:ℕ):ℝ)+1))).fun_sub ((hasDerivAt_id' x).fun_mul ik) using 1
    rw [moment_step p n]
    push_cast
    ring

theorem density_decay (hp : p.σ=5) (i : ℕ) :
    Tendsto (fun x => x^i*dens p x) atTop (𝓝 0) := by
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).const_mul (unitFactor/5)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx i) (gaussianPDFReal_nonneg ..)
  filter_upwards [eventually_ge_atTop (50:ℝ)] with x hx
  have h₀ : 0 ≤ x := by linarith
  rw [dens_exp hp,←mul_assoc,mul_comm (x^i),mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h₀ i))
    (div_nonneg norm_pos.le (by norm_num))
  rw [Real.exp_le_exp]
  nlinarith

theorem moment_decay (hp : p.σ=5) (n : ℕ) : ∀ i : ℕ,
    Tendsto (fun x => x^i*integralMoment p n x) atTop (𝓝 0) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    have hh := (density_decay hp i).const_mul 25
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [integralMoment]
      exact mul_nonneg (pow_nonneg hx i) (tpos p x).le
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [integralMoment,mul_left_comm (25:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
    exact (le_mul_of_one_le_left (tpos p x).le hx).trans (strict_revenue hp x).le
  | one =>
    intro i
    have hh := (density_decay hp i).const_mul 25
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [integralMoment]
      exact mul_nonneg (pow_nonneg hx i) (sub_nonneg.mpr (strict_revenue hp x).le)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [integralMoment,mul_left_comm (25:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hx (tpos p x).le)) (pow_nonneg hx _)
  | more n ih ik =>
    intro i
    have hh := ((ih i).const_mul (25*((n:ℝ)+1))).sub (ik (i+1))
    rw [mul_zero,sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    rw [moment_step p n,pow_succ]
    ring

theorem positive_moment (hp : p.σ=5) (n : ℕ) : ∀ x : ℝ, 0 ≤ integralMoment p n x := by
  induction n with
  | zero => intro x;rw [integralMoment];exact (tpos p x).le
  | succ n ih =>
    have hm : Antitone (integralMoment p (n+1)) := by
      apply antitone_of_deriv_nonpos (fun x => (derivative_moment hp n x).differentiableAt)
      intro x
      rw [(derivative_moment hp n x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (ih x)
    intro x
    have hl := moment_decay hp (n+1) 0
    simp only [pow_zero,one_mul] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop x] with y hy using hm hy

end Hard.Price
end Wits.Gaussian.V14.Saving

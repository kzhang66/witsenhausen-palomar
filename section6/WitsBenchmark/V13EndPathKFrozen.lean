/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKSecond

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def fixedFirst (b : ℝ → ℝ) (u y : ℝ) := (u-b y)*(2+(u-b y)*(y-u))*gauss (y-u)
def fixedSecond (b : ℝ → ℝ) (u y : ℝ) :=
  (2+4*(u-b y)*(y-u)+(u-b y)^2*((y-u)^2-1))*gauss (y-u)

theorem frozen_step (b : ℝ → ℝ) (u y : ℝ) :
    HasDerivAt (fun t => fixedFirst b t y) (fixedSecond b u y) u := by
  have hg := (gauss_deriv (y-u)).comp u ((hasDerivAt_id' u).const_sub y)
  have hf := (hasDerivAt_id' u).sub_const (b y)
  refine HasDerivAt.congr_deriv ((hf.fun_mul ((hf.fun_mul ((hasDerivAt_id' u).const_sub y)).const_add 2)).fun_mul hg) ?_
  simp only [fixedSecond,Function.comp_apply];ring

theorem frozen_first (h : Data μ U V M) (a u : ℝ) :
    Integrable (fixedFirst (post μ U V a) u) ∧
    deriv (fixedRisk (post μ U V a)) u = ∫ y, fixedFirst (post μ U V a) u y := by
  let b := post μ U V a
  have he : deriv b = variance μ U V a := funext fun y => (observation_derivative h a y).deriv
  have hd := risk_deriv h a u
  rw [he] at hd
  change _ = ∫ y, riskFirst (post μ U V a) (variance μ U V a) u y at hd
  rw [risk_parts (post_growth h a) (var_growth h a) (observation_derivative h a) u] at hd
  have hi := (first_integrable (post_growth h a) (var_growth h a) u).2.1
  have hf : fixedFirst b u = fun y => 2*riskBase b u y := by
    funext y;unfold fixedFirst riskBase;ring
  change Integrable (fixedFirst b u) ∧ _ = ∫ y, fixedFirst b u y
  rw [hf,integral_const_mul]
  exact ⟨hi.const_mul 2,by change deriv (fixedRisk b) u/2 = ∫ y, riskBase b u y at hd;linarith⟩

theorem frozen_second (h : Data μ U V M) (a u : ℝ) :
    Integrable (fixedSecond (post μ U V a) u) ∧
    deriv (deriv (fixedRisk (post μ U V a))) u = ∫ y, fixedSecond (post μ U V a) u y := by
  obtain ⟨R,hr,_,hu⟩ := radius h a
  let L := max R (|u|+1)
  have hl : 1 ≤ L := hr.trans (le_max_left _ _)
  obtain ⟨B,hb,hh⟩ := poly_bound hl
  have hd := mean_bound h (hu a (Metric.mem_ball_self zero_lt_one))
  have hf := (post_growth h a).1
  have he (y t : ℝ) (ht : t ∈ Metric.ball u 1) :
      ‖fixedSecond (post μ U V a) t y‖ ≤ B*weighted L y := by
    have ht' : |t| ≤ L := by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      exact le_trans (by linarith [abs_sub_abs_le_abs_sub t u]) (le_max_right R (|u|+1))
    have hw := (hh 1 t _ y (by rwa [abs_one]) ht' ((hd y).trans (le_max_left _ _))).2.2.2
    rw [one_pow,one_mul] at hw
    rw [fixedSecond,Real.norm_eq_abs,abs_mul,abs_of_pos (bell_positive _),weighted,←mul_assoc]
    exact mul_le_mul hw (tail_le ht' y) (bell_positive _).le (by positivity)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fixedFirst (post μ U V a)) (F':=fixedSecond (post μ U V a)) (x₀:=u)
    (Metric.ball_mem_nhds _ zero_lt_one) (.of_forall fun t => (frozen_first h a t).1.aestronglyMeasurable)
    (frozen_first h a u).1
    ((show Continuous (fixedSecond (post μ U V a) u) by
      unfold fixedSecond gauss;fun_prop).aestronglyMeasurable)
    (.of_forall he) ((weighted_int L).const_mul B) (.of_forall fun y t _ => frozen_step _ t y)
  exact ⟨hi.1,by rw [funext (fun t => (frozen_first h a t).2)];exact hi.2.deriv⟩

end Wits.Gaussian.V13.FixedPath

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKRisk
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

theorem tail_times_growth {g : ℝ → ℝ} (R : ℝ) (hg : Growth g) :
    Integrable (fun y => tail R y*g y) := by
  refine decay_integrable (B:=unitFactor*Real.exp (R^2/2)) (by unfold tail;fun_prop) ?_ hg
  intro y
  unfold tail
  rw [abs_of_pos (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (Real.exp_pos _))]

theorem risk_next {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db) (u : ℝ) :
    Integrable (halfRow b db u) ∧
    HasDerivAt (fun x => ∫ y, riskFirst b db x y) (∫ y, halfRow b db u y) u := by
  let R := |u|+1
  have hi := tail_times_growth R ((major_growth hb R).mul ((Growth.con 1).sub hd).abs)
  have he : ∀ y t, t ∈ Metric.ball u (1:ℝ) →
      ‖halfRow b db t y‖ ≤ tail R y*(majorD R b y*|1-db y|) := by
    intro y t ht
    have hu : |t| ≤ R := by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      unfold R
      exact (abs_sub_abs_le_abs_sub t u).trans_lt ht |>.le |> fun h => by linarith
    have hm := major_bound hu b y
    have hp : 0 ≤ majorD R b y :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hm) (bell_positive _)
    rw [Real.norm_eq_abs,halfRow,abs_mul,←mul_assoc,mul_comm (tail R y)]
    exact mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_left
      (tail_le hu y) hp)) (abs_nonneg _)
  have hc := hb.1
  have hj := hd.1
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=riskFirst b db)
    (F':=halfRow b db) (x₀:=u) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (first_integrable hb hd t).1.aestronglyMeasurable)
    (first_integrable hb hd u).1
    ((show Continuous (halfRow b db u) by unfold halfRow Flow.D gauss;fun_prop).aestronglyMeasurable)
    (.of_forall he) hi (.of_forall fun y t _ => row_step b db t y)

theorem risk_second (h : Data μ U V M) (a u : ℝ) :
    deriv (deriv (fixedRisk (post μ U V a))) u / 2 =
      ∫ y, halfRow (post μ U V a) (variance μ U V a) u y := by
  have hb : deriv (post μ U V a) = variance μ U V a :=
    funext fun y => (observation_derivative h a y).deriv
  have he : (fun t => deriv (fixedRisk (post μ U V a)) t /2) =
      fun t => ∫ y, riskFirst (post μ U V a) (variance μ U V a) t y := by
    funext t
    rw [risk_deriv h,hb]
    rfl
  have hi := (risk_next (post_growth h a) (var_growth h a) u).2
  rw [←he] at hi
  have hj := hi.mul_const (2:ℝ)
  simp only [div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hj
  rw [hj.deriv,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]

end Wits.Gaussian.V13.FixedPath

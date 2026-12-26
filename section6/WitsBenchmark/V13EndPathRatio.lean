/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def w (μ : Measure Ω) (U V : Ω → ℝ) (a u v y : ℝ) :=
  gauss (y-u)*gauss (y-v)/mass μ U V a y
def r (μ : Measure Ω) (U V : Ω → ℝ) (a u v y : ℝ) :=
  y-post μ U V a y-(y-u)-(y-v)
def prod (u v y : ℝ) := (y-u)*(y-v)
def sumZ (u v y : ℝ) := (y-u)+(y-v)

theorem w_pos (h : Data μ U V M) (a u v y : ℝ) : 0 < w μ U V a u v y :=
  div_pos (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (mul_pos norm_pos (Real.exp_pos _)))
    (mass_pos h a y)

theorem first_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (w μ U V a u v) (w μ U V a u v y*r μ U V a u v y) y := by
  have hd (x : ℝ) : HasDerivAt (fun t => gauss (t-x)) (-(y-x)*gauss (y-x)) y := by
    (have h_ := (gauss_deriv (y-x)).comp y ((hasDerivAt_id' y).sub_const x); simp only [mul_one] at h_ ⊢; exact h_)
  have hp := (mass_pos h a y).ne'
  refine HasDerivAt.congr_deriv (((hd u).fun_mul (hd v)).fun_div (mass_diff h a y) hp) (Eq.symm ?_)
  rw [w,r,noise_eq h]
  field_simp
  ring

theorem log_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (fun t => Real.log (w μ U V a u v t)) (r μ U V a u v y) y := by
  convert (first_weight h a u v y).log (w_pos h a u v y).ne' using 1
  rw [mul_div_cancel_left₀ _ (w_pos h a u v y).ne']

theorem r_diff (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (r μ U V a u v) (-1-variance μ U V a y) y := by
  have hd := hasDerivAt_id' y
  refine HasDerivAt.congr_deriv ((((hd.sub (observation_derivative h a y)).sub (hd.sub_const u)).sub
    (hd.sub_const v))) (Eq.symm ?_)
  ring

theorem second_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (deriv (w μ U V a u v))
      (w μ U V a u v y*(r μ U V a u v y^2-1-variance μ U V a y)) y := by
  rw [show deriv (w μ U V a u v) = fun z => w μ U V a u v z*r μ U V a u v z from
    funext fun z => (first_weight h a u v z).deriv]
  convert (first_weight h a u v y).mul (r_diff h a u v y) using 1
  ring

theorem pair_decouple (h : Data μ U V M) (a u v y : ℝ) :
    expect μ U V a y (fun p => (y-p.1-u)*(y-p.1-v)) =
      variance μ U V a y + ((y-u)-(y-post μ U V a y))*((y-v)-(y-post μ U V a y)) := by
  refine (evaluate (law h a y) _ ((y-u)*(y-v)) (-(y-u)-(y-v)) 1 0 0 0 0 0 0 0 0
    (by intro p;simp only [mon];ring)).trans ?_
  rw [variance,←noise_eq h]
  unfold μm
  ring

theorem product_diff (u v y : ℝ) : HasDerivAt (prod u v) (sumZ u v y) y ∧
    HasDerivAt (sumZ u v) 2 y := by
  have hd := hasDerivAt_id' y
  constructor
  · refine HasDerivAt.congr_deriv (by simpa only [] using! (hd.sub_const u).fun_mul (hd.sub_const v)) (Eq.symm ?_)
    unfold sumZ;ring
  · refine HasDerivAt.congr_deriv ((hd.sub_const u).add (hd.sub_const v)) (Eq.symm ?_)
    norm_num

theorem product_sum (u v y : ℝ) :
    HasDerivAt (fun t => (2+prod u v t)*sumZ u v t) (4+2*prod u v y+sumZ u v y^2) y := by
  convert ((product_diff u v y).1.const_add 2).mul (product_diff u v y).2 using 1
  ring

end Wits.Gaussian.V13.FixedPath

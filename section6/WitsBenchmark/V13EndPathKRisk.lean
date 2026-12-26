/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKFirst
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

def fixedRisk (b : ℝ → ℝ) (u : ℝ) := ∫ y, (u-b y)^2*gauss (y-u)

theorem risk_deriv (h : Data μ U V M) (a u : ℝ) :
    deriv (fixedRisk (post μ U V a)) u/2 =
      ∫ y, (u-post μ U V a y)*(1-deriv (post μ U V a) y)*gauss (y-u) := by
  obtain ⟨R,hr,_,hu⟩ := radius h a
  have hh := mean_bound h (hu a (Metric.mem_ball_self zero_lt_one))
  have hd := row_deriv (post_growth h a).1 (zero_le_one.trans hr)
    (fun y => (hh y).trans (le_add_of_nonneg_left (by positivity))) 0 0 u
  have he : rowPrice 0 (post μ U V a) 0 = fixedRisk (post μ U V a) := by
    funext v;simp [rowPrice,fixedRisk]
  have hb : deriv (post μ U V a) = variance μ U V a :=
    funext fun y => (observation_derivative h a y).deriv
  have hp := risk_parts (post_growth h a) (var_growth h a) (observation_derivative h a) u
  rw [he] at hd
  rw [hd.deriv,hb]
  unfold rowSlope
  rw [zero_mul,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hp.symm

theorem Growth.abs {g : ℝ → ℝ} (hg : Growth g) : Growth (fun x => |g x|) := by
  obtain ⟨hc,C,n,hp,hh⟩ := hg
  exact ⟨hc.abs,C,n,hp,fun x => by rw [abs_abs];exact hh x⟩

def majorD (R : ℝ) (b : ℝ → ℝ) (y : ℝ) :=
  1+(R+|b y|)*(|y|+R)

theorem major_growth {b : ℝ → ℝ} (hb : Growth b) (R : ℝ) : Growth (majorD R b) :=
  (Growth.con 1).add (((Growth.con R).add hb.abs).mul (Growth.id.abs.add (Growth.con R)))

theorem major_bound {u R : ℝ} (hu : |u| ≤ R) (b : ℝ → ℝ) (y : ℝ) :
    |D (b y) y u| ≤ majorD R b y*gauss (y-u) := by
  rw [Flow.D,abs_mul,abs_of_pos (bell_positive _)]
  apply mul_le_mul_of_nonneg_right _ (bell_positive _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  refine add_le_add le_rfl (mul_le_mul ((abs_sub _ _).trans (add_le_add_left hu _))
    ((abs_sub _ _).trans (add_le_add_right hu _)) (abs_nonneg _) ?_)
  linarith [abs_nonneg u,abs_nonneg (b y)]

def halfRow (b db : ℝ → ℝ) (u y : ℝ) := D (b y) y u*(1-db y)

theorem row_step (b db : ℝ → ℝ) (u y : ℝ) :
    HasDerivAt (fun t => riskFirst b db t y) (halfRow b db u y) u := by
  have hg := (gauss_deriv (y-u)).comp u ((hasDerivAt_id' u).const_sub y)
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' u).sub_const (b y)).mul_const (1-db y)).mul hg) ?_
  simp only [halfRow,Flow.D,Function.comp_apply];ring

end Wits.Gaussian.V13.FixedPath

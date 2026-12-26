/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCauchy
public import WitsBenchmark.PracRulePeriod
public import Wits.JointSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def sample (F : ℂ → ℂ) (n : ℕ) (j : ℤ) (t : ℝ) :=
  (iteratedDeriv n F ((j:ℂ)+(t:ℂ))).re
def wrapped (F : ℂ → ℂ) (n : ℕ) (t : ℝ) := ∑' j : ℤ, sample F n j t

structure StripCap (F : ℂ → ℂ) (A : ℤ → ℝ) : Prop where
  diff : ∀ t : ℝ, DifferentiableOn ℂ F (Metric.closedBall (t:ℂ) 24)
  bound : ∀ (j : ℤ) (t : ℝ), |t| ≤ 2 →
    ∀ w ∈ Metric.closedBall ((j:ℂ)+(t:ℂ)) 24, ‖F w‖ ≤ A j
  summable : Summable A

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem shift_index (F : ℂ → ℂ) (n : ℕ) (j k : ℤ) (t : ℝ) :
    sample F n j (t+k) = sample F n (j+k) t := by
  simp only [sample,Complex.ofReal_add,Complex.ofReal_intCast,Int.cast_add]
  rw [show (j:ℂ)+(t+k:ℂ)=j+k+(t:ℂ) by ring]

theorem all_shifts (F : ℂ → ℂ) (n : ℕ) (k : ℤ) (t : ℝ) :
    wrapped F n (t+k) = wrapped F n t := by
  unfold wrapped
  simp_rw [shift_index]
  exact (Equiv.addRight k).tsum_eq (fun j => sample F n j t)

theorem sample_deriv (h : StripCap F A) (n : ℕ) (j : ℤ) (t : ℝ) :
    HasDerivAt (sample F n j) (sample F (n+1) j t) t := by
  have he := (analytic_nth ((h.diff (j+t)).analyticAt
    (Metric.closedBall_mem_nhds _ (by norm_num))) n).differentiableAt.hasDerivAt.real_of_complex
  have hd := he.comp t ((hasDerivAt_id' t).const_add (j:ℝ))
  simpa only [sample,Function.comp_def,Complex.ofReal_add,Complex.ofReal_intCast,iteratedDeriv_succ,
    mul_one] using! hd

def multiplier (n : ℕ) := (n.factorial:ℝ)*(1/24)^n

theorem sample_bound (h : StripCap F A) (n : ℕ) (j : ℤ) (ht : |t| ≤ 2) :
    ‖sample F n j t‖ ≤ multiplier n*A j := by
  rw [sample,Real.norm_eq_abs]
  have hd := h.diff (j+t)
  rw [Complex.ofReal_add,Complex.ofReal_intCast] at hd
  refine (Complex.abs_re_le_norm _).trans ((cauchy_24 hd (h.bound j t ht) n).trans_eq ?_)
  unfold multiplier;ring

theorem sample_sum (h : StripCap F A) (n : ℕ) (ht : |t| ≤ 2) :
    Summable (fun j => sample F n j t) :=
  Summable.of_norm_bounded (h.summable.mul_left (multiplier n)) fun j => sample_bound h n j ht

end Wits.Gaussian.Reference.Rule

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftRecent
public import WitsBenchmark.V14OuterGapPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r y u : ℝ} {T h : ℝ → ℝ}

def early (y : ℝ) := Real.exp (0.241*max y 0)
def later (y : ℝ) := gain (root (max y 0)) (max y 0)
def std (y : ℝ) := Real.exp (-(0.241*max (-y) 0 + 0.241^2/2))

theorem late_nn (y : ℝ) : 0 ≤ later y :=
  mul_nonneg (root_positive (le_max_right _ _)).le (Real.exp_pos _).le

theorem H_pos (y : ℝ) : 0 ≤ H y := by
  have h := late_nn y
  unfold later at h
  unfold H;dsimp only;positivity

theorem H_identity (y : ℝ) :
    0.994*H y*std y = 0.047*early y+0.006*later y := by
  unfold H std early later
  dsimp only
  rw [Real.exp_neg]
  field_simp

def region (r y x : ℝ) :=
  (Ioc r (r+3.25)).indicator (fun x => H y*std y-(x-r)*(0.074*early y)) x +
  (Ioi (r+3.25)).indicator (fun _ => -later y) x

theorem integrate_region (hp : p.σ = 5) (hr : 39.76 ≤ r) (y : ℝ) :
    Integrable (region r y) p.source ∧ 0 ≤ ∫ x, region r y x ∂p.source := by
  have hm := (excess_integrable p r (r+3.25)).mul_const (0.074*early y)
  have h₁ : IntegrableOn (fun x => H y*std y-(x-r)*(0.074*early y))
      (Ioc r (r+3.25)) p.source := (integrable_const _).sub hm
  have h₂ : IntegrableOn (fun _ => -later y) (Ioi (r+3.25)) p.source := integrable_const _
  refine ⟨(h₁.integrable_indicator measurableSet_Ioc).add
    (h₂.integrable_indicator measurableSet_Ioi),?_⟩
  unfold region
  rw [integral_add (h₁.integrable_indicator measurableSet_Ioc) (h₂.integrable_indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    integral_sub (integrable_const _) hm,integral_mul_const,integral_mul_const,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  have h₃ := mul_le_mul_of_nonneg_right (inside hp hr).1
    (mul_nonneg (H_pos y) (show 0 ≤ std y from (Real.exp_pos _).le))
  have h₄ := mul_le_mul_of_nonneg_right (short_mean hp hr)
    (show 0 ≤ early y from (Real.exp_pos _).le)
  have h₅ := mul_le_mul_of_nonneg_right (outside hp hr).le (late_nn y)
  change 0 ≤ _ + Q p (r+3.25)*(-later y)
  linarith only [h₃,h₄,h₅,congrArg (Q p r * ·) (H_identity y)]

end Lift
end Gap

end Wits.Gaussian.V14.Outer

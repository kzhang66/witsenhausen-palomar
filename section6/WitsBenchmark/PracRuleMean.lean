/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleInside65_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {d e : ℝ → ℝ}
def average (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

theorem shift_average (hf : Continuous f) (hp : Function.Periodic f 1) (x : ℝ) :
    (∫ y in x..(x+1), f y) = average f := by
  have hi (x y : ℝ) := hf.intervalIntegrable (μ:=volume) x y
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x+1))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (x+1))
  have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=x) f 1
  simp only [show (fun t => f (t+1)) = f from funext hp,zero_add] at he
  unfold average
  linarith only [ha,hb,he]

theorem mean_bound (hd : ∀ z, HasDerivAt f (d z) z)
    (he : ∀ z, HasDerivAt d (e z) z) (hp : Function.Periodic f 1)
    (hb : ∀ z, |e z| ≤ B) (x : ℝ) : |f x-average f| ≤ B/24 := by
  have h1 := mid_upper hd he (fun z => (abs_le.mp (hb z)).2) x
  have h2 := mid_upper (fun z => (hd z).fun_neg) (fun z => (he z).fun_neg)
    (B:=B) (fun z => neg_le.mpr (abs_le.mp (hb z)).1) x
  rw [intervalIntegral.integral_neg] at h2
  have h3 := shift_average (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt) hp (x-1/2)
  rw [show x-1/2+1=x+1/2 by ring] at h3
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3]

theorem zero_average (hd : ∀ z, HasDerivAt f (d z) z) (hc : Continuous d)
    (hp : Function.Periodic f 1) : average d = 0 := by
  rw [average,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hc.intervalIntegrable _ _),sub_eq_zero]
  simpa only [zero_add] using hp 0

end Wits.Gaussian.Reference.Rule

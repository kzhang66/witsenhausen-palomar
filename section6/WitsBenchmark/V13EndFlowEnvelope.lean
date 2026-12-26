/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowSquares

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def best (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) :=
  square C f y (receiver C f y 0 t) t
def bestChange (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) :=
  slopeSquare C f y (receiver C f y 0 t) t

theorem square_min (C : ι → Cell) (hf : Continuous f) (y b t : ℝ)
    (hp : total C f y 0 t ≠ 0) :
    best C f t y = square C f y b t - total C f y 0 t * (receiver C f y 0 t-b)^2 := by
  rw [best,square_expand C hf,square_expand C hf y b,receiver]
  field_simp
  ring

theorem best_deriv (C : ι → Cell) (hf : Continuous f) (y a : ℝ)
    (hp : total C f y 0 a ≠ 0) :
    HasDerivAt (fun t => best C f t y) (bestChange C f a y) a := by
  have ht := total_diff C hf y 0 a
  have hr := receiver_relative C hf y 0 a hp
  simp only [mul_zero,sub_zero] at hr
  let b := receiver C f y 0 a
  have he : HasDerivAt (fun t => total C f y 0 t * (receiver C f y 0 t-b)^2) 0 a := by
    simpa [b] using ht.hasDerivAt.fun_mul ((hr.sub_const b).pow 2)
  have hs := (square_deriv C hf y b a).sub he
  rw [sub_zero] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually_ne hp] with t ht'
  exact square_min C hf y b t ht'

end Wits.Gaussian.V13.Flow

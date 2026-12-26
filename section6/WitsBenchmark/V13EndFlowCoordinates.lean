/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowSwap
public import WitsBenchmark.V13EndFlowDensity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def rowPrice (K : ℝ) (b : ℝ → ℝ) (x v : ℝ) :=
  K*(v-x)^2 + ∫ y, (v-b y)^2 * gauss (y-v)
def rowSlope (K : ℝ) (b : ℝ → ℝ) (x v : ℝ) :=
  K*(v-x) + ∫ y, (v-b y)*(1+(v-b y)*(y-v)/2)*gauss (y-v)
def postAt (C : ι → Cell) (f : ℝ → ℝ) (t y : ℝ) := receiver C f y 0 t

theorem rowCost_eq (C : ι → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : ι) (x : ℝ) :
    effort (C i) f K a x + (∫ y, obsLoss C f a i y x) =
    f x * rowPrice K (postAt C f a) x (val (C i) a x) := by
  rw [effort,rowPrice,mul_add,←integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (.of_forall fun y => by
    simp only [obsLoss,loss,density,zed,mul_zero,add_zero,postAt]
    ring)

theorem rowPush_eq (C : ι → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : ι) (x : ℝ) :
    push (C i) f K a x + (∫ y, obsForce C f a i y x) =
    2*(C i).q*f x*rowSlope K (postAt C f a) x (val (C i) a x) := by
  rw [push,rowSlope,mul_add,←integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (.of_forall fun y => by
    simp only [obsForce,force,density,zed,mul_zero,add_zero,postAt]
    ring)

end Wits.Gaussian.V13.Flow

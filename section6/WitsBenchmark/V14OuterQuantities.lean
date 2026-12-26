/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowMoment_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def likelihood (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i j : ι) :=
  p j / p i * Real.exp (((z + W i)^2-(d i j-z)^2)/2)

def odds (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, likelihood p d W z i j

def height (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i : ι) :=
  W i + ∑ j ∈ Finset.univ.erase i, (d i j + W i) * likelihood p d W z i j

omit [Fintype ι] [DecidableEq ι] in
theorem likelihood_ratio (p : ι → ℝ) (d : ι → ι → ℝ) (W : ι → ℝ) (z : ℝ) (i j : ι)
    (hi : 0 < p i) :
    p j * gauss (d i j-z) = likelihood p d W z i j * (p i*gauss (z+W i)) := by
  have e1 : Real.exp (((z+W i)^2-(d i j-z)^2)/2)*Real.exp (-((z+W i)^2/2)) =
      Real.exp (-((d i j-z)^2/2)) := by
    rw [←Real.exp_add];congr 1;ring
  unfold likelihood gauss
  rw [←e1]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem likelihood_nonneg {p : ι → ℝ} {d : ι → ι → ℝ} {W : ι → ℝ} {z : ℝ} {i j : ι}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : 0 ≤ likelihood p d W z i j :=
  mul_nonneg (div_nonneg hj hi) (Real.exp_pos _).le

end Wits.Gaussian.V14.Outer

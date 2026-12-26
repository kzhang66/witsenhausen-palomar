/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def loss (c : Cell) (f : ℝ → ℝ) (y b t x : ℝ) :=
  (val c t x-b)^2 * density c f y 0 t x
def force (c : Cell) (f : ℝ → ℝ) (y b t x : ℝ) :=
  c.q * (val c t x-b) * (2+(val c t x-b)*(y-val c t x)) * density c f y 0 t x

theorem loss_cell (c : Cell) (hf : Continuous f) (y b t : ℝ) :
    HasDerivAt (slab c (loss c f y b))
      (slab c (force c f y b) t + traceTerm c (loss c f y b) t) t := by
  have := c.hu
  apply slab_deriv
  · unfold Function.uncurry loss density zed gauss val
    fun_prop
  · unfold Function.uncurry force density zed gauss val
    fun_prop
  · intro s x
    refine HasDerivAt.congr_deriv ((((signal_deriv c s x).sub_const b).fun_pow 2).fun_mul (density_deriv c f y 0 s x)) ?_
    unfold force density zed
    ring

def square (C : ι → Cell) (f : ℝ → ℝ) (y b t : ℝ) :=
  ∑ i, slab (C i) (loss (C i) f y b) t
def slopeSquare (C : ι → Cell) (f : ℝ → ℝ) (y b t : ℝ) :=
  ∑ i, (slab (C i) (force (C i) f y b) t + traceTerm (C i) (loss (C i) f y b) t)

theorem square_deriv (C : ι → Cell) (hf : Continuous f) (y b a : ℝ) :
    HasDerivAt (square C f y b) (slopeSquare C f y b a) a :=
  HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i => slab (C i) (loss (C i) f y b))
    (fun i _ => loss_cell (C i) hf y b a)

theorem square_cell (c : Cell) (hf : Continuous f) (y b a : ℝ) :
    slab c (loss c f y b) a =
    slab c (loss c f y 0) a - 2*b*slab c (inside c f y 0 0) a +
      b^2*slab c (density c f y 0) a := by
  have := c.hu
  have h₁ : Continuous (loss c f y 0 a) := by
    unfold loss density gauss zed val;fun_prop
  have h₂ : Continuous (fun x => 2*b*inside c f y 0 0 a x) := by
    unfold inside density gauss zed val;fun_prop
  have h₃ : Continuous (fun x => b^2*density c f y 0 a x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y 0) a)
  rw [slab,slab,slab,slab,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ←intervalIntegral.integral_add ((h₁.fun_sub h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by unfold loss inside;ring

theorem square_expand (C : ι → Cell) (hf : Continuous f) (y b a : ℝ) :
    square C f y b a = square C f y 0 a - 2*b*linear C f y 0 0 a + b^2*total C f y 0 a := by
  rw [square,square,linear,total,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => square_cell _ hf _ _ _

end Wits.Gaussian.V13.Flow

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowLeibniz

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

structure Cell where
  l : ℝ
  r : ℝ
  vl : ℝ
  vr : ℝ
  u : ℝ → ℝ
  hu : Continuous u
  q : ℝ

def left (c : Cell) := cut c.l c.vl
def right (c : Cell) := cut c.r c.vr
def val (c : Cell) (t x : ℝ) := c.u x + t*c.q
def zed (c : Cell) (y q t x : ℝ) := (y+t*q)-val c t x
def gauss (z : ℝ) := unitFactor * Real.exp (-(z^2/2))
def density (c : Cell) (f : ℝ → ℝ) (y q t x : ℝ) :=
  gauss (zed c y q t x) * f x

theorem gauss_eq (y u : ℝ) : gauss (y-u) = gaussianPDFReal u 1 y := by
  simp [gauss,normalize,W,neg_div,sub_sq_comm y u]

theorem gauss_deriv (z : ℝ) : HasDerivAt gauss (-z * gauss z) z := by
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' z).fun_pow 2).div_const 2).fun_neg).exp).const_mul unitFactor) ?_
  unfold gauss
  ring

theorem signal_deriv (c : Cell) (t x : ℝ) : HasDerivAt (fun a => val c a x) c.q t := by
  simpa [val] using (((hasDerivAt_id' t).mul_const c.q).const_add (c.u x))

theorem zed_deriv (c : Cell) (y q t x : ℝ) :
    HasDerivAt (fun a => zed c y q a x) (q-c.q) t := by
  simpa [zed] using ((((hasDerivAt_id' t).mul_const q).const_add y).fun_sub (signal_deriv c t x))

theorem density_deriv (c : Cell) (f : ℝ → ℝ) (y q t x : ℝ) :
    HasDerivAt (fun a => density c f y q a x)
      ((c.q-q) * zed c y q t x * density c f y q t x) t := by
  refine HasDerivAt.congr_deriv (((gauss_deriv _).comp t (zed_deriv c y q t x)).mul_const (f x)) ?_
  unfold density
  ring

theorem density_cont (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q : ℝ) :
    Continuous (Function.uncurry (density c f y q)) := by
  have := c.hu
  unfold Function.uncurry density gauss zed val
  fun_prop

end Wits.Gaussian.V13.Flow

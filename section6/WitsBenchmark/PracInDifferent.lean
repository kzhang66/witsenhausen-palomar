/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInPoly
public import WitsBenchmark.PracInParts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem density_D (z : ℝ) : HasDerivAt bell (-z*bell z) z := by
  have hx : bell = fun t => unitFactor * Gaussian.W t 0 := funext (normalize 0)
  rw [hx]
  convert (WD z 0).const_mul unitFactor using 1
  ring

theorem density_t (t z : ℝ) :
    HasDerivAt (fun x => bell (z-x)) ((z-t)*bell (z-t)) t := by
  refine HasDerivAt.congr_deriv ((density_D (z-t)).comp t ((hasDerivAt_id' t).const_sub z)) (Eq.symm ?_)
  ring

theorem density_z (z t : ℝ) :
    HasDerivAt (fun x => bell (x-t)) (-(z-t)*bell (z-t)) z := by
  refine HasDerivAt.congr_deriv ((density_D (z-t)).comp z ((hasDerivAt_id' z).sub_const t)) (Eq.symm ?_)
  ring

theorem weight_D (k u z : ℝ) : HasDerivAt (weight k u) (wd k u z) z := by
  have he := hasDerivAt_id' z
  refine HasDerivAt.congr_deriv ((he.fun_neg.fun_mul ((he.div_const 5).const_add 1)).fun_mul ((he.const_mul u).const_sub k)) (Eq.symm ?_)
  unfold wd
  ring

theorem wd_D (k u z : ℝ) : HasDerivAt (wd k u) (wdd k u z) z := by
  have he := hasDerivAt_id' z
  refine HasDerivAt.congr_deriv (((he.const_mul (2*u-0.4*k)).const_add (-k)).add ((he.pow 2).const_mul (0.6*u))) (Eq.symm ?_)
  unfold wdd
  ring

theorem wdd_D (k u z : ℝ) : HasDerivAt (wdd k u) (w3 u) z := by
  simpa only [w3,wdd,mul_one] using!
    (((hasDerivAt_id' z).const_mul (1.2*u)).const_add (2*u-0.4*k))

theorem h2_D (s : ℝ) : HasDerivAt h2 (2*s) s := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' s).pow 2).sub_const 1) (Eq.symm ?_)
  ring

theorem h3_D (s : ℝ) : HasDerivAt h3 (3*h2 s) s := by
  have he := hasDerivAt_id' s
  refine HasDerivAt.congr_deriv ((he.pow 3).sub (he.const_mul 3)) (Eq.symm ?_)
  unfold h2
  ring

def basic (t z v : ℝ) :=
  bell (z-t)*(h2 (z-t)/2*v^2-(2*(z-t)+t*h2 (z-t))*v)
def basicT (t z v : ℝ) :=
  bell (z-t)*(h3 (z-t)/2*v^2-(3*h2 (z-t)+t*h3 (z-t))*v)
def basicTT (t z v : ℝ) :=
  bell (z-t)*(h4 (z-t)/2*v^2-(4*h3 (z-t)+t*h4 (z-t))*v)

theorem basic_t (z v t : ℝ) :
    HasDerivAt (fun y => basic y z v) (basicT t z v) t := by
  have he := hasDerivAt_id' t
  have hs := he.const_sub z
  have hq : HasDerivAt (fun x => h2 (z-x)) _ t := (h2_D (z-t)).comp t hs
  refine HasDerivAt.congr_deriv ((density_t t z).mul (((hq.div_const 2).mul_const (v^2)).sub
    (((hs.const_mul 2).add (he.mul hq)).mul_const v))) (Eq.symm ?_)
  unfold basicT h2 h3
  ring

theorem basic_tt (z v t : ℝ) :
    HasDerivAt (fun y => basicT y z v) (basicTT t z v) t := by
  have he := hasDerivAt_id' t
  have hs := he.const_sub z
  have hq : HasDerivAt (fun x => h2 (z-x)) _ t := (h2_D (z-t)).comp t hs
  have hp : HasDerivAt (fun x => h3 (z-x)) _ t := (h3_D (z-t)).comp t hs
  refine HasDerivAt.congr_deriv ((density_t t z).mul (((hp.div_const 2).mul_const (v^2)).sub
    (((hq.const_mul 3).add (he.mul hp)).mul_const v))) (Eq.symm ?_)
  unfold basicTT h2 h3 h4
  ring

end Wits.Gaussian.Local.Low.Incoming

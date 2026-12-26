/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripKernel
public import WitsBenchmark.V13EndPathWDifferentiable
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {R y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

def testPrime (q : Bool) (e z : ℂ) :=
  if q then z-e+(1+e*z)*z else 1+e*z

def rowValue (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :=
  testFactor q (h y) y u * (complexPhi (y-u)*(H y:ℂ))

def rowDeriv (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :=
  testPrime q (u-h y) (y-u) * (complexPhi (y-u)*(H y:ℂ))

theorem row_prime (q : Bool) (h H : ℝ → ℝ) (u : ℂ) (y : ℝ) :
    HasDerivAt (fun a => rowValue q h H a y) (rowDeriv q h H u y) u := by
  have he := (hasDerivAt_id' u).sub_const (h y:ℂ)
  have ht := (hasDerivAt_id' u).const_sub (y:ℂ)
  have hp : HasDerivAt (fun a => complexPhi (y-a)) ((y-u)*complexPhi (y-u)) u := by
    unfold complexPhi
    convert (((((ht.pow 2).div_const (2:ℂ)).neg).cexp).const_mul (unitFactor:ℂ)) using 1
    norm_num
    ring
  cases q
  · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_mul (hp.mul_const (H y:ℂ))) (Eq.symm ?_)
    simp only [rowDeriv,testPrime,Bool.false_eq_true,if_false]
    ring
  refine HasDerivAt.congr_deriv ((((he.fun_mul ht).const_add 1).fun_mul (hp.mul_const (H y:ℂ)))) (Eq.symm ?_)
  simp only [rowDeriv,testPrime,if_true]
  ring

def rowAlgebra (r t : ℝ) := r+1+r*t + (t+r+(1+r*t)*t)
def rowWeight (R y : ℝ) :=
  Real.exp (2*R^2+1) * (2*10^12*(1+widthY y))
def responseCap (R y : ℝ) := tail 0 y * (rowWeight R y * rowAlgebra (R+45) (|y|+R))

theorem response_integrable (R : ℝ) : Integrable (responseCap R) := by
  let r := Growth.con (R+45)
  let t := Growth.id.abs.add (Growth.con R)
  have h := ((r.add (Growth.con 1)).add (r.mul t)).add
    ((t.add r).add (((Growth.con 1).add (r.mul t)).mul t))
  have h₁ := (Growth.con (Real.exp (2*R^2+1))).mul
    ((Growth.con (2*10^12)).mul ((Growth.con 1).add (Growth.id.abs.add (Growth.con 50))))
  exact tail_times_growth 0 (h₁.mul h)

theorem row_weight_bound (hu : ‖u‖ ≤ R) (hH : |H y| ≤ columnMax y) :
    ‖complexPhi (y-u)*(H y:ℂ)‖ ≤ tail 0 y*rowWeight R y := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm u).trans hu) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm u).trans hu) 2
  rw [sq_abs] at h₁ h₂
  have he : -((y-u.re)^2/2)+u.im^2/2+0.002*(|y|+50) ≤ -(y^2)/4+(2*R^2+1) := by
    nlinarith only [h₁,h₂,sq_nonneg (y-4*u.re),sq_nonneg (|y|-0.008),sq_abs y]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hH (norm_nonneg _)).trans ?_
  rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_sq,columnMax,gauss,damp,tail,rowWeight,zero_pow (by decide : 2 ≠ 0),
    zero_div,Real.exp_zero,mul_one]
  have hw : 0 ≤ 1+widthY y := by linarith only [width_min y]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ unitFactor*(2*10^12*(1+widthY y)) by
      exact mul_nonneg norm_pos.le (by positivity))
  rw [Real.exp_add,Real.exp_add,Real.exp_add] at hh
  linarith only [hh]

theorem fac_prime_bounds {e t : ℂ} {r s : ℝ} (q : Bool)
    (he : ‖e‖ ≤ r) (ht : ‖t‖ ≤ s) :
    ‖if q then 1+e*t else e‖ ≤ rowAlgebra r s ∧ ‖testPrime q e t‖ ≤ rowAlgebra r s := by
  have hr := (norm_nonneg e).trans he
  have hs := (norm_nonneg t).trans ht
  have ha : ‖1+e*t‖ ≤ 1+r*s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul he ht (norm_nonneg _) hr)
  have hb := mul_le_mul ha ht (norm_nonneg _) (by positivity)
  have hc := mul_nonneg hr hs
  have hd := mul_nonneg (by linarith only [hc] : 0 ≤ 1+r*s) hs
  unfold rowAlgebra testPrime
  cases q
  · simp only [Bool.false_eq_true,if_false]
    constructor <;> linarith only [hr,hs,he,ha,hc,hd]
  simp only [if_true]
  refine ⟨by linarith only [hr,hs,ha,hd],(norm_add_le _ _).trans ?_⟩
  rw [norm_mul]
  linarith only [hr,hs,hc,hb,(norm_sub_le t e).trans (add_le_add ht he)]

end Ellipse

end Wits.Gaussian.V14.Phase

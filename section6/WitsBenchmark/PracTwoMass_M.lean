/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracHarm

@[expose] public section

/-! ### PracTwoMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def core (g t x y : ℝ) := g^3*harm (x*bell (g*t)) (y*bell (g*(t-1)))
def den (g t x y : ℝ) := exp (g^2*t^2/2)/x+exp (g^2*(1-t)^2/2)/y

theorem bell_plus (u : ℝ) : 0 < bell u := phi_pos 0 u

theorem bell_expr (u : ℝ) : bell u = unitFactor/exp (u^2/2) := by
  rw [bell,normalize,Gaussian.W,zero_sub,neg_sq,neg_div,Real.exp_neg,div_eq_mul_inv unitFactor]

theorem core_formula (hx : 0 < x) (hy : 0 < y) (g t : ℝ) :
    core g t x y = unitFactor*g^3/den g t x y := by
  rw [core,den,harm,bell_expr,bell_expr,mul_pow,mul_pow,sub_sq_comm t 1]
  generalize hp : exp (g^2*t^2/2)=p
  generalize hq : exp (g^2*(1-t)^2/2)=q
  have h1 : 0 < p := hp ▸ Real.exp_pos _
  have h2 : 0 < q := hq ▸ Real.exp_pos _
  have hf := norm_pos
  field_simp
  ring

theorem core_nonneg (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    0 ≤ core g t x y := by
  have h1 := bell_plus (g*t)
  have h2 := bell_plus (g*(t-1))
  unfold core harm;positivity

theorem core_weaken (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : y ≤ v) (t : ℝ) : core g t x y ≤ core g t u v :=
  mul_le_mul_of_nonneg_left (harmonic_mono
    (mul_nonneg hx (bell_plus _).le) (mul_nonneg hy (bell_plus _).le)
    (mul_le_mul_of_nonneg_right hu (bell_plus _).le)
    (mul_le_mul_of_nonneg_right hv (bell_plus _).le)) (by positivity)

theorem core_masses (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    r*core g t x y+s*core g t u v ≤ core g t (r*x+s*u) (r*y+s*v) := by
  have h1 := (bell_plus (g*t)).le
  have h2 := (bell_plus (g*(t-1))).le
  have h3 := harmonic_add (mul_nonneg hx h1) (mul_nonneg hy h2)
    (mul_nonneg hu h1) (mul_nonneg hv h2) hr hs
  unfold core
  rw [add_mul,add_mul,mul_assoc r,mul_assoc s,mul_assoc r y,mul_assoc s v]
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ g^3 by positivity)]

theorem core_symm (g t x y : ℝ) : core g (1-t) y x = core g t x y := by
  rw [core,core,show g*(1-t) = -(g*(t-1)) by ring,show g*(1-t-1) = -(g*t) by ring,bell_neg,bell_neg]
  unfold harm
  rw [mul_comm (y*_ : ℝ),add_comm (y*_ : ℝ)]

theorem core_scale (g t x y r : ℝ) : core g t (r*x) (r*y) = r*core g t x y := by
  rw [core,core,mul_assoc r x,mul_assoc r y,harmonic_scale];ring

theorem core_zero (g t x : ℝ) : core g t x 0 = 0 ∧ core g t 0 x = 0 := by
  simp [core,harm]

end Wits.Gaussian.Local.Charge
end
end

/-! ### PracTwoPoint -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)
def moment (w x : ℝ) := 1-w+w*exp x
def posterior (w x : ℝ) := w*exp x/moment w x
def loss (w x : ℝ) := w*x+x^2/8-log (moment w x)
def rate (w x : ℝ) := w+x/4-posterior w x

theorem moment_pos (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < moment w x := by
  unfold moment
  rcases hw.1.eq_or_lt with h|h
  · rw [← h];norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw.2) (mul_pos h (Real.exp_pos _))

theorem moment_deriv (w x : ℝ) : HasDerivAt (moment w) (w*exp x) x :=
  (Real.hasDerivAt_exp x).const_mul w |>.const_add _

theorem post_deriv (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (posterior w) (posterior w x*(1-posterior w x)) x := by
  have hd := (moment_pos hw x).ne'
  refine HasDerivAt.congr_deriv (by simpa only [] using! ((Real.hasDerivAt_exp x).const_mul w).fun_div (moment_deriv w x) hd) (Eq.symm ?_)
  rw [posterior]
  field_simp

theorem loss_deriv (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) : HasDerivAt (loss w) (rate w x) x := by
  have hh := (moment_deriv w x).log (moment_pos hw x).ne'
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).const_mul w).add
    (((hasDerivAt_id' x).pow 2).div_const 8)).sub hh) (Eq.symm ?_)
  unfold rate posterior
  norm_num;ring

theorem rate_increases (hw : w ∈ Icc (0:ℝ) 1) : Monotone (rate w) := by
  apply monotone_of_hasDerivAt_nonneg (f':=fun x => (posterior w x-1/2)^2)
  · intro x
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).div_const 4).const_add w).sub (post_deriv hw x)) (Eq.symm ?_)
    ring
  exact fun x => sq_nonneg _

theorem two_point_pos (hw : w ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    log (moment w x) ≤ w*x+x^2/8 := by
  have hr : rate w 0=0 := by simp [rate,posterior,moment]
  have hm : MonotoneOn (loss w) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=rate w) (convex_Ici 0)
    · exact fun y _ => (loss_deriv hw y).continuousAt.continuousWithinAt
    · exact fun y _ => (loss_deriv hw y).hasDerivWithinAt
    intro y hy
    exact le_trans hr.ge (rate_increases hw (mem_Ici.mp (interior_subset hy)))
  have hh := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [show loss w 0 = 0 by simp [loss,moment]] at hh
  exact sub_nonneg.mp hh

end Wits.Gaussian.Local.Charge
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def atTime (t : ℝ) (p : ℝ × ℝ) := p.1+t*p.2
def bell (y t : ℝ) (p : ℝ × ℝ) := gauss (y-atTime t p)
def l0 (y t : ℝ) (p : ℝ × ℝ) := p.2*(y-atTime t p)*bell y t p
def factor (y b t : ℝ) (p : ℝ × ℝ) := (atTime t p-b)*bell y t p
def l1 (y b t : ℝ) (p : ℝ × ℝ) := p.2*D b y (atTime t p)
def cost (y b t : ℝ) (p : ℝ × ℝ) := (atTime t p-b)^2*bell y t p
def change (y b t : ℝ) (p : ℝ × ℝ) :=
  p.2*(atTime t p-b)*(2+(atTime t p-b)*(y-atTime t p))*bell y t p
def diag (y b t : ℝ) (p : ℝ × ℝ) :=
  p.2^2 * (2+4*(atTime t p-b)*(y-atTime t p)+
    (atTime t p-b)^2*((y-atTime t p)^2-1))*bell y t p

def avg (μ : Measure Ω) (U V : Ω → ℝ) (F : ℝ × ℝ → ℝ) :=
  ∫ x, F (position U V x) ∂μ
def mass (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) := avg μ U V (bell y t)
def post (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (factor y 0 t) / mass μ U V t y
def postD (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (l1 y (post μ U V t y) t) / mass μ U V t y

theorem bell_pos (y t : ℝ) (p : ℝ × ℝ) : 0 < bell y t p :=
  mul_pos norm_pos (Real.exp_pos _)

theorem mass_pos (h : Data μ U V M) (a y : ℝ) : 0 < mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have he : Function.support (fun x => bell y a (position U V x)) = univ :=
    eq_univ_of_forall fun x => (bell_pos _ _ _).ne'
  exact (integral_pos_iff_support_of_nonneg (fun x => (bell_pos _ _ _).le) hi).mpr
    (by rw [he];exact Measure.measure_univ_pos.mpr h.nonzero)

theorem time_deriv (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun a => atTime a p) p.2 t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const p.2).const_add p.1)

theorem bell_deriv (p : ℝ × ℝ) (y t : ℝ) :
    HasDerivAt (fun a => bell y a p) (l0 y t p) t := by
  refine HasDerivAt.congr_deriv ((gauss_deriv (y-atTime t p)).comp t ((time_deriv p t).const_sub y)) ?_
  unfold l0 bell
  ring

theorem moment_diff (h : Data μ U V M) (a b y : ℝ) :
    HasDerivAt (fun t => mass μ U V t y) (avg μ U V (l0 y a)) a ∧
    HasDerivAt (fun t => avg μ U V (factor y b t)) (avg μ U V (l1 y b a)) a ∧
    HasDerivAt (fun t => avg μ U V (cost y b t)) (avg μ U V (change y b a)) a ∧
    HasDerivAt (fun t => avg μ U V (change y b t)) (avg μ U V (diag y b a)) a := by
  refine ⟨average_diff h (F:=bell y) (G:=l0 y) ?_ ?_ (fun t p => bell_deriv p y t) a,
    average_diff h (F:=factor y b) (G:=l1 y b) ?_ ?_ ?_ a,
    average_diff h (F:=cost y b) (G:=change y b) ?_ ?_ ?_ a,
    average_diff h (F:=change y b) (G:=diag y b) ?_ ?_ ?_ a⟩
  · unfold Function.uncurry bell gauss atTime; fun_prop
  · unfold Function.uncurry l0 bell gauss atTime; fun_prop
  · unfold Function.uncurry factor bell gauss atTime; fun_prop
  · unfold Function.uncurry l1 Flow.D gauss atTime; fun_prop
  · intro t p
    refine HasDerivAt.congr_deriv (by simpa only [] using! ((time_deriv p t).sub_const b).fun_mul (bell_deriv p y t)) ?_
    unfold l1 Flow.D l0 bell
    ring
  · unfold Function.uncurry cost bell gauss atTime; fun_prop
  · unfold Function.uncurry change bell gauss atTime; fun_prop
  · intro t p
    refine HasDerivAt.congr_deriv (by simpa only [] using! (((time_deriv p t).sub_const b).fun_pow 2).fun_mul (bell_deriv p y t)) ?_
    unfold change l0 bell
    ring
  · unfold Function.uncurry change bell gauss atTime; fun_prop
  · unfold Function.uncurry diag bell gauss atTime; fun_prop
  · intro t p
    have he := (time_deriv p t).sub_const b
    have hz := (time_deriv p t).const_sub y
    refine HasDerivAt.congr_deriv ((((he.const_mul p.2).fun_mul ((he.fun_mul hz).const_add 2)).fun_mul
      (bell_deriv p y t))) ?_
    unfold diag l0 bell
    ring

end Wits.Gaussian.V13.FixedPath

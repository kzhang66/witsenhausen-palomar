/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSwap
public import Wits.Variation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def cumulant (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  Real.log (mass μ U V a (c+x)) + x^2/2 - Real.log (mass μ U V a c)

def generating (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  expect μ U V a c (fun p => Real.exp (x*(-p.1)))

theorem gen_eq_exp (h : Data μ U V M) (a c x : ℝ) :
    generating μ U V a c x = Real.exp (cumulant μ U V a c x) := by
  have he : raw μ U V a c (fun p => Real.exp (x*(-p.1))) =
      mass μ U V a (c+x)*Real.exp (x^2/2) := by
    unfold raw mass avg
    rw [←integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [bell,gauss]
    rw [mul_left_comm,←mul_assoc, mul_assoc unitFactor,←Real.exp_add,
      mul_assoc unitFactor,←Real.exp_add]
    congr 2
    ring
  unfold generating expect cumulant
  rw [he,Real.exp_sub,Real.exp_add,Real.exp_log (mass_pos h _ _),Real.exp_log (mass_pos h _ _)]

theorem cumulant_derivative (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (cumulant μ U V a c) (V13.FixedPath.post μ U V a (c+x)-c) x := by
  have hm := mass_pos h a (c+x)
  have he := ((mass_diff h a (c+x)).log hm.ne').comp x ((hasDerivAt_id' x).const_add c)
  refine HasDerivAt.congr_deriv ((he.add (((hasDerivAt_id' x).pow 2).div_const 2)).sub_const
    (Real.log (mass μ U V a c))) (Eq.symm ?_)
  rw [noise_eq h]
  field_simp
  ring

theorem variance_log (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (generating μ U V a c t)))
      (V13.FixedPath.variance μ U V a (c+x)) x := by
  have he : (fun t => Real.log (generating μ U V a c t)) = cumulant μ U V a c := by
    funext t;rw [gen_eq_exp h,Real.log_exp]
  rw [he,show deriv (cumulant μ U V a c) = fun t => V13.FixedPath.post μ U V a (c+t)-c
    from funext fun t => (cumulant_derivative h a c t).deriv]
  simpa [Function.comp_def] using
    ((observation_derivative h a (c+x)).comp x ((hasDerivAt_id' x).const_add c)).sub_const c

theorem zero_tangent {f g k : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h' : ∀ t, HasDerivAt g (k t) t) (hz : g 0 = 0) (hle : ∀ t, 0 ≤ k t) (x : ℝ) :
    f 0 ≤ f x := by
  have ee : deriv f = g := funext fun t => (h t).deriv
  have he := Wits.Variation.phase (j:=f) (d:=0) (s:=x) (e:=0) (c:=0)
    (by
      intro t _
      rw [ee]
      exact ⟨(h _).differentiableAt,(h' _).differentiableAt,by rw [(h' _).deriv];exact hle _⟩)
    (by rw [ee,hz,abs_zero])
  simpa using he

variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def multiplier (ν : Measure Ω) (U V : Ω → ℝ) (a c d : ℝ) :=
  gauss d^2/mass ν U V a c

def excess (μ ν : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  (mass μ U V a (c+x)-mass ν U V a (c+x))/mass ν U V a (c+x)

theorem excess_ratio (h : Data ν U V N) (μ : Measure Ω) (a c x : ℝ) :
    1+excess μ ν U V a c x = mass μ U V a (c+x)/mass ν U V a (c+x) := by
  rw [excess,sub_div,div_self (mass_pos h _ _).ne']
  ring

theorem shifted_product (c d x : ℝ) :
    gauss (c+x-(c-d))*gauss (c+x-(c+d))*Real.exp (x^2/2) =
    gauss d^2*Real.exp (-x^2/2) := by
  unfold gauss
  rw [mul_mul_mul_comm, mul_assoc,←Real.exp_add,←Real.exp_add,
    mul_pow, sq unitFactor,sq (Real.exp _),mul_assoc (unitFactor*unitFactor) _ _,←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem proportional (h : Data μ U V M) (h' : Data ν U V N) (a c d x : ℝ) :
    w μ U V a (c-d) (c+d) (c+x) =
      multiplier ν U V a c d*Real.exp (-x^2/2) / generating ν U V a c x /
        (1+excess μ ν U V a c x) := by
  rw [gen_eq_exp h',cumulant,Real.exp_sub,Real.exp_add,
    Real.exp_log (mass_pos h' _ _),Real.exp_log (mass_pos h' _ _),excess_ratio h']
  have hm := mass_pos h a (c+x)
  have hn := mass_pos h' a (c+x)
  have hz := mass_pos h' a c
  unfold w multiplier
  field_simp
  have he := shifted_product c d x
  simp only [add_sub_sub_cancel,add_sub_add_left_eq_sub] at he
  rw [show c+x-(c-d) = x+d by ring,show c+x-(c+d) = x-d by ring,show -(x^2/2) = -x^2/2 by ring]
  linear_combination he

theorem scalar_ratio {K t x B q g r : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hx : 0 < x) (hg : 1 ≤ t*g) (hr : t*g ≤ B)
    (hq : 1 ≤ q) (hu : q ≤ r) :
    K*t*x*(B⁻¹/r) ≤ K*x/g/q ∧ K*x/g/q ≤ K*t*x := by
  have hg' : 0 < g := pos_of_mul_pos_right (by linarith : 0 < t*g) ht.le
  have hq' : 0 < q := by linarith
  have hb : 0 < B := by linarith
  have hr' : 0 < r := by linarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end Wits.Gaussian.V14.Outer

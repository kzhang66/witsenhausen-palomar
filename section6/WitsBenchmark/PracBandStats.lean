/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCubic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem band_arithmetic (hw : 0 < w) (hw' : w ≤ 0.52) (hm : 0 ≤ m)
    (ht : m ≤ t) (ht' : t ≤ 2*w) (hv : 0 ≤ v) (hv' : v ≤ t*(2*w-t))
    (hj : 0 ≤ t*(t*j+t^2*v-v^2)) :
    1-2*w^2 ≤ (1-v)^2+m*j := by
  have hh : v ≤ w^2 := by linarith only [hv',sq_nonneg (w-t)]
  by_cases hn : 0 ≤ m*j
  · linarith only [hh,sq_nonneg v,hn]
  have h0 : 0 < m := hm.lt_of_ne (by intro h;subst m;norm_num at hn)
  have hj' : j < 0 := lt_of_not_ge (fun h => hn (mul_nonneg hm h))
  have h1 := nonneg_of_mul_nonneg_right hj (h0.trans_le ht)
  linarith only [single_packet hw hw' (hm.trans ht) ht' hv hv',h1,
    mul_le_mul_of_nonpos_right ht hj'.le]

theorem Band.var_bounds (hs : Band μ w b) (y : ℝ) :
    0 ≤ deriv (post μ) y ∧
    deriv (post μ) y ≤ (post μ y+b)*(2*w-b-post μ y) ∧ deriv (post μ) y ≤ w^2 := by
  have h0 : 0 ≤ deriv (post μ) y := by
    rw [(posterior_variance μ y).deriv]
    exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le
  have he := hs.cubic y 0 (-1) (2*w-2*b-2*post μ y) ((post μ y+b)*(2*w-b-post μ y)) (by
    filter_upwards [hs.span] with u hu
    have h1 := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    unfold moments
    linarith only [h1])
  refine ⟨h0,by linarith only [he],?_⟩
  linarith only [he,sq_nonneg (post μ y+b-w)]

theorem Band.third_bounds (hs : Band μ w b) (y : ℝ) :
    |deriv (deriv (post μ)) y| ≤ 2*w*deriv (post μ) y := by
  have h2 (u : ℝ) (hu : -b ≤ u ∧ u ≤ 2*w-b) : |u-post μ y| ≤ 2*w := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,(hs.mean y).1,(hs.mean y).2]
  rw [abs_le]
  constructor
  · have he := hs.cubic y 1 (2*w) 0 0 (by
      filter_upwards [hs.span] with u hu
      unfold moments
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).1 (sq_nonneg (u-post μ y))])
    linarith only [he]
  have he := hs.cubic y (-1) (2*w) 0 0 (by
    filter_upwards [hs.span] with u hu
    unfold moments
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).2 (sq_nonneg (u-post μ y))])
  linarith only [he]

theorem Band.inner (hs : Band μ w b) (y : ℝ) :
    1-2*w^2 ≤ (1-deriv (post μ) y)^2+post μ y*deriv (deriv (post μ)) y := by
  obtain ⟨hv,hv',_⟩ := hs.var_bounds y
  let o := post μ y
  let v := deriv (post μ) y
  have h0 := hs.mean y
  rcases le_total 0 o with hm|hm
  · let t := o+b
    have he := hs.cubic y (t^2) (t^3-2*t*v) (v^2-2*t^2*v) (t*v^2) (by
      filter_upwards [hs.span] with u hu
      have hp : 0 ≤ u-o+t := by unfold t;linarith [hu.1]
      change 0 ≤ moments _ _ _ _ (u-o)
      unfold moments
      linarith only [mul_nonneg hp (sq_nonneg (t*(u-o)-v))])
    refine band_arithmetic hs.pos hs.cap hm (t := t) (by unfold t;linarith [hs.back])
      (by unfold t o;linarith [h0.2]) hv ?_ ?_
    · unfold t o;linarith only [hv']
    unfold v at he
    linarith only [he]
  let t := 2*w-b-o
  have he := hs.cubic y (-t^2) (t^3-2*t*v) (-v^2+2*t^2*v) (t*v^2) (by
    filter_upwards [hs.span] with u hu
    have hp : 0 ≤ t-(u-o) := by unfold t;linarith [hu.2]
    change 0 ≤ moments _ _ _ _ (u-o)
    unfold moments
    linarith only [mul_nonneg hp (sq_nonneg (-t*(u-o)-v))])
  rw [← neg_mul_neg (post μ y)]
  refine band_arithmetic hs.pos hs.cap (neg_nonneg.mpr hm) (t := t)
    (by unfold t;linarith [hs.front]) (by unfold t o;linarith [h0.1]) hv ?_ ?_
  · unfold t o;linarith only [hv']
  unfold v at he
  linarith only [he]

end Wits.Gaussian.Local.Scatter

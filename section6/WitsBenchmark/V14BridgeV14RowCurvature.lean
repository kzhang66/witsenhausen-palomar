/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14ActionTails
public import Wits.Variation
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

theorem fit_cont (ht : T ∈ classical.canonical) : Continuous (classical.fit T) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact post_cont _

theorem kernel_abs {D z : ℝ} (h : |D| ≤ 2*|z|+54) :
    |2+4*z*D+(z^2-1)*D^2| ≤ 3134+3252*z^2+112*z^4 := by
  have h1 : |4*z*D| ≤ 108+116*z^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*|z|)).trans
    linarith only [sq_nonneg (|z|-1),sq_abs z]
  have h2 : |(z^2-1)*D^2| ≤ (z^2+1)*major 54 z := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg D)]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [sq_nonneg z],by linarith⟩)
      (major_bound (by norm_num) h) (sq_nonneg _) (by positivity)
  unfold major at h2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1],
    by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

/-- Both signs are controlled. The upper estimate alone would suffice. -/
theorem risk_curvature (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) :
    |deriv (deriv (R (classical.fit T))) u| ≤ 6722 := by
  obtain ⟨hi,he⟩ := Central.second_formula (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
    (fun y => (posterior ht y).2.2.2) u
  have i2 := (noise_int 2).const_mul (3252:ℝ)
  have i4 := (noise_int 4).const_mul (112:ℝ)
  have ia : Integrable (fun z => 3134+3252*z^2) noise := (integrable_const _).add i2
  rw [he.deriv]
  apply (abs_integral_le_integral_abs ..).trans
  apply (integral_mono hi.abs (ia.add i4) (fun z => ?_)).trans
  · change (∫ z, 3134+3252*z^2+112*z^4 ∂noise) ≤ 6722
    have h2 : (∫ z, z^2 ∂noise) = 1 := unit_second.2
    rw [integral_add ia i4,integral_add (integrable_const _) i2,
        integral_const,probReal_univ,one_smul,integral_const_mul,
        integral_const_mul,h2,noise_four]
    norm_num
  simp only [Pi.add_apply,Central.second,add_sub_cancel_left]
  exact kernel_abs (by linarith only [residual ht u z,hu])

theorem half_bound (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) :
    |classical.k^2 + deriv (deriv (R (classical.fit T))) u / 2| < 4000 := by
  have h := abs_le.mp (risk_curvature ht hu)
  rw [show classical.k^2 = 0.04 by norm_num [classical]]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem upper_row (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hy : |T y| ≤ 46) :
    row 0.04 (R (classical.fit T)) y u - row 0.04 (R (classical.fit T)) y (T y)
      ≤ 4000*|u-T y|^2 := by
  let Q := R (classical.fit T)
  let j := fun v => -row 0.04 Q y v
  let g := fun v => -(0.04*(2*(v-y)) + deriv Q v)
  have ha (v) : AnalyticAt ℝ Q v := risk_analytic (fit_cont ht)
    (by norm_num : (0:ℝ) ≤ 8) (fun t => (posterior ht t).2.2.2) v
  have dj (v) : HasDerivAt j (g v) v := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' v).sub_const y).pow 2).const_mul (0.04:ℝ) |>.add
      (ha v).differentiableAt.hasDerivAt).neg) (Eq.symm ?_)
    unfold g;ring
  have eq : deriv j = g := funext (fun v => (dj v).deriv)
  have dg (v) : HasDerivAt (deriv j) (-(0.08+deriv (deriv Q) v)) v := by
    rw [eq]
    convert (((((hasDerivAt_id' v).sub_const y).const_mul 2).const_mul (0.04:ℝ)).add
      (ha v).deriv.differentiableAt.hasDerivAt).neg using 1
    ring
  have hh : Opt 0.04 Q y (T y) := by
    rw [← show classical.k^2 = 0.04 by norm_num [classical]];exact best ht y
  have hd : |deriv j (T y)| ≤ 0 := by
    rw [eq];unfold g
    rw [stationary hh (ha (T y)).differentiableAt.hasDerivAt,neg_zero,abs_zero]
  have h (t) (ht' : t ∈ Icc (0:ℝ) 1) :
      -8000 ≤ deriv (deriv j) (T y+t*(u-T y)) := by
    have h1 := mul_le_mul_of_nonneg_left hu ht'.1
    have h2 := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht'.2)
    have hb : |T y+t*(u-T y)| ≤ 46 := by
      rw [show T y+t*(u-T y) = t*u+(1-t)*T y by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ht'.1,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
      linarith only [h1,h2]
    rw [(dg _).deriv]
    unfold Q
    linarith only [(abs_le.mp (risk_curvature ht hb)).2]
  have hp := Variation.phase (s := u) (c := -8000)
    (fun t ht' => ⟨(dj _).differentiableAt,(dg _).differentiableAt,h t ht'⟩) hd
  unfold j Q at hp
  linarith only [hp]

theorem shifted (ht : T ∈ classical.canonical) (hu : |I94 x| ≤ 46) (hy : |T y| ≤ 46)
    (hs : x ≠ y → |I94 x-T x| ≤ 10) :
    row (classical.k^2) (R (classical.fit T)) x (I94 x) -
      row (classical.k^2) (R (classical.fit T)) x (T x) ≤
      4000*(I94 x-T y)^2 + 0.8*|x-y| := by
  have hm := best ht y
  rw [show classical.k^2 = 0.04 by norm_num [classical]] at hm ⊢
  simpa only [sq_abs] using shifted_row hm (upper_row ht hu hy) hs
end Wits.Gaussian.V14.ClassicalBounds

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14GaussianTail
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

/-- This upper bound is obtained from the earlier feasible finite table.
The precision claim of Theorem 6.1 is not an input. -/
theorem moment (ht : T ∈ classical.canonical) :
    (∫ x, T x ^ 2 ∂classical.source) < 50 := by
  have ha := ht.1
  have h := ht.2.1.trans_lt (uniform_upper (p := classical)
    (by norm_num [classical]) (by norm_num [classical]) (by norm_num [classical]))
  have hb : 0.04 * (∫ x, (T x-x)^2 ∂classical.source) < 0.167754 := by
    have hk : classical.k^2 = 0.04 := by norm_num [classical]
    rw [← hk]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (integral_nonneg (μ := classical.source.prod noise)
      (f := squareErr T (classical.fit T)) fun _ => sq_nonneg _)) h
  have he : (∫ x, T x^2 ∂classical.source) ≤
      ∫ x, 3.5*(T x-x)^2+1.4*x^2 ∂classical.source := by
    apply integral_mono (signal_moment classical.source_moment.1 ha).1
      ((ha.effort.const_mul _).add (classical.source_moment.1.const_mul _))
    intro x
    change T x ^ 2 ≤ 3.5*(T x-x)^2+1.4*x^2
    linarith [sq_nonneg (5*T x-7*x)]
  rw [integral_add (ha.effort.const_mul _) (classical.source_moment.1.const_mul _),
    integral_const_mul,integral_const_mul,classical.source_moment.2,
    show classical.σ = 5 from rfl] at he
  linarith only [he,hb]

theorem posterior (ht : T ∈ classical.canonical) (y : ℝ) :
    0 ≤ deriv (classical.fit T) y ∧ deriv (classical.fit T) y ≤ y^2+50 ∧
    |classical.fit T y-y| ≤ |y|+8 ∧ |classical.fit T y| ≤ 2*|y|+8 := by
  let μ := classical.source.map T
  have hm := ht.1.sig
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable (fun u => u^2) μ := (signal_moment classical.source_moment.1 ht.1).2.1
  have hf : Integrable (fun u => u) μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr hi).integrable (by norm_num)
  have he : (∫ u, u ∂μ) = 0 := by
    unfold μ
    rw [integral_map hm.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    exact classical.centered ht.1 ht.2.1
  have hb : (∫ u, u^2 ∂μ) < 50 := by
    unfold μ
    rw [integral_map hm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    exact moment ht
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi y
  obtain ⟨h4,h5⟩ := second_moment_shift hf hi y
  have h6 := jensen_prior h4
  rw [h5,he] at h6
  have h7 : |post μ y-y| ≤ |y|+8 := by
    have hh := Real.sqrt_le_iff.mpr
      (show (0:ℝ) ≤ 8 ∧ (∫ u, u^2 ∂μ) ≤ 8^2 from ⟨by norm_num,by linarith⟩)
    exact (le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)).trans (add_le_add le_rfl hh)
  refine ⟨(derivative_bound hi y).1,?_,h7,?_⟩
  · change deriv (post μ) y ≤ _
    rw [(posterior_variance μ y).deriv]
    apply le_trans (div_le_div_of_nonneg_right _ (Zpos μ y).le)
      (h2.trans (by linarith only [h6,hb]))
    rw [projection μ y y]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Zpos μ y).le)
  have hh := abs_add_le (post μ y-y) y
  rw [sub_add_cancel] at hh
  change |post μ y| ≤ _
  linarith only [hh,h7]

theorem best (ht : T ∈ classical.canonical) (x : ℝ) :
    Opt (classical.k^2) (R (classical.fit T)) x (T x) := by
  obtain ⟨s,hs,rfl⟩ := classical.canonical_stream ht
  rw [(classical.in_canonical hs).2]
  exact (classical.signal_last s x).1

theorem signal_and_risk (ht : T ∈ classical.canonical) (x : ℝ) :
    T x ^ 2 ≤ 4*x^2+200 ∧ R (classical.fit T) (T x) ≤ 0.04*(x^2+100) := by
  have hh := classical.row_envelope ht.1 ht.2.1 (best ht x)
  rw [show classical.k^2 = 0.04 by norm_num [classical],
      show classical.σ = 5 by rfl,row] at hh
  exact ⟨by linarith only [hh,R_nn (classical.fit T) (T x),sq_nonneg (T x-2*x)],
    by linarith only [hh,sq_nonneg (T x-x)]⟩

theorem residual (ht : T ∈ classical.canonical) (u z : ℝ) :
    |u - classical.fit T (u+z)| ≤ |u|+8+2*|z| := by
  have h := abs_add_le (classical.fit T (u+z)-(u+z)) z
  rw [show classical.fit T (u+z)-(u+z)+z = classical.fit T (u+z)-u by ring,abs_sub_comm] at h
  linarith only [h,(posterior ht (u+z)).2.2.1,abs_add_le u z]

theorem feasible_cross (ht : T ∈ classical.canonical) :
    Admissible classical.source I94 (classical.fit T) :=
  classical.growth_admissible reference_meas ht.1.recv (by norm_num : (0:ℝ) ≤ 76)
    (fun x => (reference_bound x).trans (by linarith [abs_nonneg x]))
    (fun y => (posterior ht y).2.2.2.trans (by linarith))

theorem fitted_bound (y : ℝ) : |recv classical y| ≤ 76 := by
  let μ := classical.source.map I94
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have he : ∀ᵐ u ∂μ, |u| ≤ 76 := by
    exact (ae_map_iff reference_meas.aemeasurable
      (measurableSet_le measurable_id.abs measurable_const)).mpr (.of_forall reference_bound)
  change |M μ y / Z μ y| ≤ 76
  rw [abs_div,abs_of_pos (Zpos μ y),div_le_iff₀ (Zpos μ y)]
  unfold Z M
  rw [← integral_const_mul]
  apply (abs_integral_le_integral_abs ..).trans
  apply integral_mono_ae (Mint μ y).abs ((Zint μ y).const_mul 76)
  filter_upwards [he] with u hu
  rw [abs_mul,abs_of_pos (Wpos _ _)]
  exact mul_le_mul_of_nonneg_right hu (Wpos _ _).le
end Wits.Gaussian.V14.ClassicalBounds

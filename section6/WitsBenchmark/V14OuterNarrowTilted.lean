/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterNarrowDiameter_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tilt_bounds (h : Data μ U V M) (hc : smallCell μ U V a) (c x : ℝ) :
    1 ≤ Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ∧
    Real.exp (-(V13.FixedPath.post μ U V a c-c)*x) * generating μ U V a c x ≤
      Real.exp (0.42^2*x^2/8) := by
  let b := V13.FixedPath.post μ U V a c-c
  let f := fun t => -b*t+cumulant μ U V a c t
  let g := fun t => -b+(V13.FixedPath.post μ U V a (c+t)-c)
  have hf (t) : HasDerivAt f (g t) t := by
    simpa [f,g] using ((hasDerivAt_id' t).const_mul (-b)).fun_add (cumulant_derivative h a c t)
  have hg (t) : HasDerivAt g (V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa [g,Function.comp_def] using
      (((observation_derivative h a (c+t)).comp t ((hasDerivAt_id' t).const_add c)).sub_const c).const_add (-b)
  have hz : g 0 = 0 := by simp [g,b]
  have hm : f 0 = 0 := by simp [f,cumulant]
  have hh := zero_tangent hf hg hz (fun t => (midpoint_variance h hc _).1) x
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 0.42^2*s^2/8-f s)
      (0.42^2/4*t-g t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (0.42^2)).div_const 8).fun_sub (hf t) using 1
    ring
  have hb' (t : ℝ) : HasDerivAt (fun s : ℝ => 0.42^2/4*s-g s)
      (0.42^2/4-V13.FixedPath.variance μ U V a (c+t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (0.42^2/4)).fun_sub (hg t)
  have hu := zero_tangent hb hb' (by simp [hz]) (fun t =>
    sub_nonneg.mpr (midpoint_variance h hc _).2) x
  rw [hm] at hh hu
  rw [gen_eq_exp h,←Real.exp_add,Real.one_le_exp_iff,Real.exp_le_exp]
  exact ⟨hh,show f x ≤ _ by linarith only [hu]⟩


end Wits.Gaussian.V14.Outer.Narrow

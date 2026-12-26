/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathCumulant

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem tilt_bounds (h : Data μ U V M) (hc : smallCell μ U V a) (c x : ℝ) :
    1 ≤ Real.exp (-(post μ U V a c-c)*x) * generating μ U V a c x ∧
    Real.exp (-(post μ U V a c-c)*x) * generating μ U V a c x ≤
      Real.exp (0.66^2*x^2/8) := by
  let b := post μ U V a c-c
  let f := fun t => -b*t+cumulant μ U V a c t
  let g := fun t => -b+(post μ U V a (c+t)-c)
  have hf (t) : HasDerivAt f (g t) t := by
    simpa [f,g] using ((hasDerivAt_id' t).const_mul (-b)).fun_add (cumulant_derivative h a c t)
  have hg (t) : HasDerivAt g (variance μ U V a (c+t)) t := by
    simpa [g,Function.comp_def] using
      (((observation_derivative h a (c+t)).comp t ((hasDerivAt_id' t).const_add c)).sub_const c).const_add (-b)
  have hz : g 0 = 0 := by simp [g,b]
  have hm : f 0 = 0 := by simp [f,cumulant]
  have hh := zero_tangent hf hg hz (fun t => (midpoint_variance h hc _).1) x
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 0.66^2*s^2/8-f s)
      (0.66^2/4*t-g t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (0.66^2)).div_const 8).fun_sub (hf t) using 1
    ring
  have hb' (t : ℝ) : HasDerivAt (fun s : ℝ => 0.66^2/4*s-g s)
      (0.66^2/4-variance μ U V a (c+t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (0.66^2/4)).fun_sub (hg t)
  have hu := zero_tangent hb hb' (by simp [hz]) (fun t =>
    sub_nonneg.mpr (midpoint_variance h hc _).2) x
  rw [hm] at hh hu
  rw [likelihood_ratio h,←Real.exp_add,Real.one_le_exp_iff,Real.exp_le_exp]
  exact ⟨hh,show f x ≤ _ by linarith only [hu]⟩

theorem mean_mgf (h : Data μ U V M) (a c : ℝ) :
    expect μ U V a c (fun p => -p.1) = post μ U V a c-c := by
  have he : (fun p : ℝ × ℝ => -p.1) = (fun p => (-1:ℝ)*mon 1 0 p) := by
    funext p;simp [mon]
  rw [he]
  have hm : expect μ U V a c (fun p => (-1:ℝ)*mon 1 0 p) = -μm μ U V a 1 0 c := by
    simp only [μm,mom,expect,raw,avg,one_mul,neg_one_mul,neg_mul,integral_neg,neg_div]
  rw [hm,noise_eq h]
  ring

end Wits.Gaussian.V13.FixedPath

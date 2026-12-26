/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem poly_decay (u x : ℝ) :
    1.25*polyMajor u x ≤ (600000*Real.exp (u^2))*Real.exp (-(x^2/4)) := by
  have h1 : 75000+(x-u)^2*25000 ≤ 600000*Real.exp ((x-u)^2/8) := by
    linarith only [Real.add_one_le_exp ((x-u)^2/8),sq_nonneg (x-u)]
  have h2 : gauss (x-u) ≤ Real.exp (-((x-u)^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [normal_hull.2])
  rw [show 1.25*polyMajor u x = (75000+(x-u)^2*25000)*gauss (x-u) by unfold polyMajor;ring]
  refine (mul_le_mul h1 h2 (bell_positive _).le (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [sq_nonneg (x-3*u),sq_nonneg u])) (by norm_num)

theorem stripRow_analytic (h : StripData m U) (hz : |z.im| ≤ 0.084) (u : ℝ) (q : Bool) :
    AnalyticAt ℂ (stripRow q m U u) z := by
  have hc := strip_analytic h hz
  have hu : AnalyticAt ℂ (fun z : ℂ => z-u) z := analyticAt_id.sub analyticAt_const
  have he : AnalyticAt ℂ (fun z : ℂ => (u:ℂ)-cReceiver m U z) z :=
    analyticAt_const.sub hc
  have hp : AnalyticAt ℂ (fun z : ℂ => complexPhi (z-u)) z := by
    apply Differentiable.analyticAt
    unfold complexPhi
    fun_prop
  unfold stripRow
  apply AnalyticAt.mul _ hp
  cases q
  · exact he.pow 2
  exact he.mul (analyticAt_const.add ((he.mul hu).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)))

theorem stripRow_integral (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.084) (q : Bool) :
    Integrable (fun x : ℝ => stripRow q m U u (yStrip x t)) ∧
    (∫ x : ℝ, ‖stripRow q m U u (yStrip x t)‖) ≤ 10^5 := by
  have hc : Continuous (fun x : ℝ => stripRow q m U u (yStrip x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h' : |(yStrip x t).im| ≤ 0.084 := by rwa [(yStrip_values _ _).2]
    have hx : ContinuousAt (fun s : ℝ => yStrip s t) x := by unfold yStrip;fun_prop
    change ContinuousAt (stripRow q m U u ∘ (fun s : ℝ => yStrip s t)) x
    exact ContinuousAt.comp (f:=fun s : ℝ => yStrip s t) (g:=stripRow q m U u)
      (stripRow_analytic h h' u q).continuousAt hx
  have hi := (major_integral u).1.const_mul (1.25:ℝ)
  have he := ae_of_all volume (strip_dominance h hu ht q)
  have hh := hi.mono' hc.aestronglyMeasurable he
  refine ⟨hh,(integral_mono_ae hh.norm hi he).trans ?_⟩
  rw [integral_const_mul,(major_integral u).2]
  norm_num

end Wits.Gaussian.V13.FixedPath

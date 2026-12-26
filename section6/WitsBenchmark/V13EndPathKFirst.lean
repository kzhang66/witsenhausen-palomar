/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem post_growth (h : Data μ U V M) (a : ℝ) : Growth (post μ U V a) := by
  have he : post μ U V a = fun y => y-μm μ U V a 1 0 y := by
    funext y;rw [noise_eq h,sub_sub_cancel]
  rw [he];exact Growth.id.sub (noise_growth h a 1 0)

theorem shift_integrable {g : ℝ → ℝ} (u : ℝ) (hg : Growth g) :
    Integrable (fun y => gauss (y-u)*g y) := by
  refine decay_integrable (B:=unitFactor*Real.exp (|u|^2/2))
    (by unfold gauss;fun_prop) ?_ hg
  intro y
  rw [abs_of_pos (bell_positive _)]
  exact tail_le (le_refl |u|) _

def riskFirst (b db : ℝ → ℝ) (u y : ℝ) := (u-b y)*(1-db y)*gauss (y-u)
def riskBase (b : ℝ → ℝ) (u y : ℝ) := (u-b y)*(1+(u-b y)*(y-u)/2)*gauss (y-u)
def primitiveR (b : ℝ → ℝ) (u y : ℝ) := (u-b y)^2/2*gauss (y-u)

theorem risk_primitive {b db : ℝ → ℝ} (u y : ℝ) (h : HasDerivAt b (db y) y) :
    HasDerivAt (primitiveR b u) (riskFirst b db u y-riskBase b u y) y := by
  have hb := (gauss_deriv (y-u)).comp y ((hasDerivAt_id' y).sub_const u)
  refine HasDerivAt.congr_deriv (by simpa only [] using! (((h.const_sub u).fun_pow 2).div_const 2).fun_mul hb) ?_
  unfold riskFirst riskBase
  simp only [Function.comp_apply]
  ring

theorem first_integrable {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db) (u : ℝ) :
    Integrable (riskFirst b db u) ∧ Integrable (riskBase b u) ∧ Integrable (primitiveR b u) := by
  have he := (Growth.con u).sub hb
  have hf := Growth.id.sub (Growth.con u)
  refine ⟨?_,?_,?_⟩
  · exact (shift_integrable u (he.mul ((Growth.con 1).sub hd))).congr
      (.of_forall fun y => by unfold riskFirst;ring)
  · exact (shift_integrable u (he.mul ((Growth.con 1).add ((he.mul hf).mul
      (Growth.con (1/2)))))).congr (.of_forall fun y => by unfold riskBase;ring)
  · exact (shift_integrable u (he.sq.mul (Growth.con (1/2)))).congr
      (.of_forall fun y => by unfold primitiveR;ring)

theorem risk_parts {b db : ℝ → ℝ} (hb : Growth b) (hd : Growth db)
    (h : ∀ y, HasDerivAt b (db y) y) (u : ℝ) :
    (∫ y, riskFirst b db u y) = ∫ y, riskBase b u y := by
  obtain ⟨hi,hj,hk⟩ := first_integrable hb hd u
  have he := integral_eq_zero_of_hasDerivAt_of_integrable
    (f:=primitiveR b u) (f':=fun y => riskFirst b db u y-riskBase b u y)
    (fun y => risk_primitive u y (h y)) (hi.sub' hj) hk
  rwa [integral_sub hi hj,sub_eq_zero] at he

end Wits.Gaussian.V13.FixedPath

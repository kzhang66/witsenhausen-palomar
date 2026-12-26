/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAntiderivative
public import WitsBenchmark.V13EndPathDomination

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem flux_integrable (h : Data μ U V M) (a : ℝ) : Integrable (flux μ U V a) := by
  have g := noise_growth h a
  have hc := (((g 3 2).neg.add (((Growth.con 2).mul (g 1 0)).mul (g 2 2))).add
    ((Growth.con 3).mul (g 1 2))).sub ((g 1 0).mul (g 0 2))
  have hb := (hc.sub (((Growth.con 2).mul (g 0 1)).mul (g 1 1))).sub
    ((g 1 0).mul (g 1 1).sq)
  exact dominated h a hb

theorem pair_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (fun y => mass μ U V a y * triple (expect μ U V a y) pairTest) := by
  have g := noise_growth h a
  have hu := (((g 2 2).mul (g 2 0)).add ((g 1 2).mul (g 1 0))).sub (g 2 2)
  have hv := ((g 2 1).sq.add (g 1 1).sq).sub (((Growth.con 2).mul (g 2 1)).mul (g 0 1))
  simp_rw [pairTest_moment (law h a _)]
  exact dominated h a ((Growth.con 2).mul ((hu.sub ((g 0 2).mul (g 2 0))).sub hv))

theorem det_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (fun y => mass μ U V a y * triple (expect μ U V a y) detTest) := by
  have g := noise_growth h a
  have hu := ((g 2 0).sub (g 1 0).sq).mul ((g 2 2).sub (g 1 1).sq)
  have hv := ((g 2 1).sub ((g 1 0).mul (g 1 1))).sq
  simp_rw [detTest_moment (law h a _)]
  exact dominated h a ((Growth.con 6).mul (hu.sub hv))

theorem split_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (splitPart μ U V a) := by
  refine (((pair_integrable h a).div_const 2).add
    ((det_integrable h a).div_const 6)).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,splitPart]
  ring

theorem pair_identity (h : Data μ U V M) (a : ℝ) :
    deriv (deriv (mmse μ U V)) a/2 =
      ∫ y, (triple (expect μ U V a y) pairTest/4+
        triple (expect μ U V a y) detTest/12)*mass μ U V a y := by
  have hi := (under_integral h a).2.2.1
  have hj := split_integrable h a
  have he := integral_eq_zero_of_hasDerivAt_of_integrable
    (f:=flux μ U V a) (f':=fun y => secondVar μ U V a y - splitPart μ U V a y)
    (flux_deriv h a) (hi.sub' hj) (flux_integrable h a)
  rw [integral_sub hi hj,sub_eq_zero] at he
  have hd : deriv (mmse μ U V) = mmseD μ U V :=
    funext fun t => (under_integral h t).2.2.2.1.deriv
  rw [hd,(under_integral h a).2.2.2.2.deriv,mmseDD,he,←integral_div]
  exact integral_congr_ae (.of_forall fun y => by unfold splitPart;ring)

end Wits.Gaussian.V13.FixedPath

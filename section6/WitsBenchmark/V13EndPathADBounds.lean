/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADCommutation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem argE_cont (θ : ℝ) (i : Fin 13) : Continuous (argE θ i) :=
  Complex.continuous_re.comp ((ell_analytic θ i).continuous.comp Complex.continuous_ofReal)

theorem dotE_cont (θ : ℝ) (i : Fin 13) : Continuous (dotE θ i) := by
  have hd : Differentiable ℂ (accelerationDisk i θ) := fun z =>
    (row_diff (h:=rowT) (phaseS θ) (dh:=rowD z) (fun k => first_T k z) i).differentiableAt
  have hz : Differentiable ℂ (mixedDisk i θ) := fun z =>
    (row_diff (h:=rowD) (phaseD θ) (dh:=rowS z) (fun k => second_T k z) i).differentiableAt
  have ha : Continuous (dotD θ i) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  have hb : Continuous (dotZ θ i) :=
    Complex.continuous_re.comp (hz.continuous.comp Complex.continuous_ofReal)
  have hc : Continuous (dotV θ i) := by unfold dotV nodeOp;fun_prop
  have hs : Continuous (argZ θ i) :=
    Complex.continuous_re.comp ((slope_analytic θ i).continuous.comp Complex.continuous_ofReal)
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  unfold dotE
  fun_prop

def ampBody (θ : ℝ) (i : Fin 13) (x : ℝ) := argW θ i x*2*argE θ i x
def dotBody (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*2*argE θ i x + argW θ i x*2*dotE θ i x

theorem ampBody_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => ampBody t i x) (dotBody θ i x) θ :=
  ((argW_diff θ i x).mul_const _).mul (rateE_diff ht i x)

theorem ampBody_cont (θ : ℝ) (i : Fin 13) :
    Continuous (ampBody θ i) ∧ Continuous (dotBody θ i) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hd : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  exact ⟨(hw.mul continuous_const).mul (argE_cont θ i),
    ((hd.mul continuous_const).mul (argE_cont θ i)).add
      ((hw.mul continuous_const).mul (dotE_cont θ i))⟩

end Wits.Gaussian.V13.FixedPath

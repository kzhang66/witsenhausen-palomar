/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathADReal

@[expose] public section

/-! ### V13EndPathADPhysical -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem ell_physical (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    argE θ i x = deriv (fun s => cellSeries s i x) θ -
      deriv (fun s => argX s i x) θ * deriv (realSignal θ i) (argX θ i x) := by
  have hp := (by norm_num : (0:ℝ)<6.58).trans (length_full ht i).1
  have h₀ : localZ θ i (argX θ i x) = x := by
    rw [localZ,argX,(point_identity θ i x).1]
    field_simp; ring
  rw [ell_formula,(argU_diff θ i x).deriv,(argX_diff θ i x).deriv,(physical_slope _ _ _).deriv,
    h₀,(argZ_diff θ i x).unique (slope_derivative θ i x)]
  ring

theorem argB_ends (θ : ℝ) : argB θ 0 = 0 ∧ argB θ 13 = 0 ∧ argB θ 7 = 1 := by
  refine ⟨(argB_diff θ 0).unique ?_,(argB_diff θ 13).unique ?_,(argB_diff θ 7).unique ?_⟩
  · simp only [fun t => (anchored_switches t).1]
    exact hasDerivAt_const _ _
  · simp only [fun t => (anchored_switches t).2.1]
    exact hasDerivAt_const _ _
  simp only [fun t => (anchored_switches t).2.2]
  exact hasDerivAt_id' _

theorem argV_ends (θ : ℝ) (i : Fin 13) :
    argV θ i 1 = argB θ i.succ ∧ argV θ i (-1) = argB θ i.castSucc := by
  constructor
  · apply (argX_diff θ i 1).unique
    simp only [argX,fun t => (phase_endpoints t i).1]
    exact argB_diff _ _
  apply (argX_diff θ i (-1)).unique
  simp only [argX,fun t => (phase_endpoints t i).2]
  exact argB_diff _ _

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADWeight -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def rateW (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argL θ i/2*sourcePdf (argX θ i x) + phaseLength θ i/2*
    ((-argX θ i x/25*sourcePdf (argX θ i x))*argV θ i x)

theorem argW_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argW θ i x = phaseLength θ i/2*sourcePdf (argX θ i x) := rfl

theorem argW_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun s => argW s i x) (rateW θ i x) θ :=
  ((argL_diff θ i).div_const _).mul ((source_derivative _).comp θ (argX_diff θ i x))

theorem rateW_divergence (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun z => argV θ i z*sourcePdf (argX θ i z)) (rateW θ i x) x := by
  refine HasDerivAt.congr_deriv (by simpa only [] using! (argV_space θ i x).mul ((source_derivative _).comp x (argX_space θ i x))) (Eq.symm ?_)
  unfold rateW
  simp only [Function.comp_apply]
  ring

def rateP (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x * gauss (y-cellSeries θ i x) +
    rowMass θ y i x*((y-cellSeries θ i x)*argD θ i x)

theorem argP_diff (θ y : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun s => rowMass s y i x) (rateP θ y i x) θ := by
  refine HasDerivAt.congr_deriv (by simpa only [] using! (argW_diff θ i x).mul ((gauss_deriv _).comp θ
    ((argU_diff θ i x).const_sub y))) (Eq.symm ?_)
  unfold rateP rowMass argW
  simp only [Function.comp_apply]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

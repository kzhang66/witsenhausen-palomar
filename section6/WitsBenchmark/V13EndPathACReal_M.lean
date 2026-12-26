/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACMixing_M

@[expose] public section

/-! ### V13EndPathACReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem phase_cell_value (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    realSignal θ i (pointW (phaseCut θ) i x) = cellSeries θ i x := by
  have hp := (by norm_num : (0:ℝ) < 6.58).trans (length_full ht i).1
  rw [realSignal,localZ,(point_identity θ i x).1]
  congr 1
  field_simp; ring

theorem real_phase_source (i : Fin 13) (θ x : ℝ) :
    phaseSource i θ x = (sourceW (phaseCut θ) i x:ℂ) := by
  rw [phaseSource,diskNode_real,diskLength,length_extension,sourceW,sourceShape]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  rfl

theorem real_phase_kernel (i : Fin 13) (θ y x : ℝ) :
    phaseKernel i θ y x = (rowMass θ y i x:ℂ) := by
  rw [phaseKernel,real_phase_source,profile_extension,←Complex.ofReal_sub,real_phi,
    rowMass,Complex.ofReal_mul]

theorem real_posterior (θ y : ℝ) :
    phaseReceiver false θ y = (fitted0 θ y:ℂ) := by
  simp only [phaseReceiver,phaseDen,phaseNum,phaseBlend,Bool.false_eq_true,if_false,
    real_phase_kernel,profile_extension,←Complex.ofReal_mul,intervalIntegral.integral_ofReal,
    fitted0,density0,moment0,referenceW,Complex.ofReal_div,Complex.ofReal_sum]

theorem real_grid_mass (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    ruleCoeff j * rowMass θ y i (ruleNode j) = singleDensity θ y i j := by
  rw [singleDensity,nodeSignal,nodePoint,phase_cell_value ht]
  unfold rowMass sourceW nodeWeight sourcePdf nodePoint
  simp only [spanW,phaseLength,mul_assoc]

theorem real_discrete_posterior (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    phaseReceiver true θ y = (gridFit θ y:ℂ) := by
  have eq (i : Fin 13) (j : Fin 48) : cellSeries θ i (ruleNode j) = nodeSignal θ i j :=
    (phase_cell_value ht i _).symm
  simp only [phaseReceiver,phaseDen,phaseNum,phaseBlend,if_true,real_phase_kernel,
    profile_extension,←Complex.ofReal_mul,←mul_assoc,real_grid_mass ht,eq,
    gridFit,gridDensity,Complex.ofReal_div,Complex.ofReal_sum]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACRows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def cRowPoint (q : Bool) (U H : ℂ) (y : ℝ) :=
  integrandFactor q (U-H) (y-U)*complexPhi (y-U)
def cPart (d q : Bool) (i : Fin 13) (t : ℂ) (x y : ℝ) :=
  cRowPoint q (signalDisk i t x) (phaseReceiver d t y) y
def cRow (d q : Bool) (i : Fin 13) (t : ℂ) (x : ℝ) :=
  let w := signalDisk i t x - diskNode i t x
  0.04*(if q then w else w^2) + ∫ y in (-60:ℝ)..60, cPart d q i t x y
def cJump (d : Bool) (k : Fin 12) (t : ℂ) :=
  cRow d false k.castSucc t 1 - cRow d false k.succ t (-1)

theorem cRowPoint_cont (q : Bool) :
    Continuous (fun p : ℂ × ℂ × ℝ => cRowPoint q p.1 p.2.1 p.2.2) := by
  cases q <;> simp only [cRowPoint,integrandFactor,Bool.false_eq_true,if_true,if_false,complexPhi] <;>
    fun_prop

theorem cPart_diff (d q : Bool) (i : Fin 13) (x : ℝ) (hne : phaseDen d τ y ≠ 0) :
    DifferentiableAt ℂ (fun t => cPart d q i t x y) τ := by
  have hu := (signal_calculus i τ x).1.differentiableAt
  have hh := phase_receiver_diff d hne
  cases q <;> simp only [cPart,cRowPoint,integrandFactor,Bool.false_eq_true,if_true,if_false,
    complexPhi] <;> fun_prop

end Wits.Gaussian.V13.FixedPath
end
end

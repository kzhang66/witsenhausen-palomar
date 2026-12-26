/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseObservation
public import WitsBenchmark.V14PhaseEllipseFinalColumns
public import WitsBenchmark.V14PhaseEllipseIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ t : ℝ} {v : Fin 14 → ℝ}

theorem along_small (hv : ∀ j, |v j| ≤ 0.002) (ht : t ∈ Icc (0:ℝ) 1) (j : Fin 14) :
    |along v t j| ≤ 0.002 := by
  rw [along,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hv j)

theorem real_integrable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (u : ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) :
    Integrable (actualTest θ v u i k q) := by
  have hr := row_integrable q (fitted_continuous ht hv) (trueH_continuous ht hv i k)
    (true_bound ht hv) (fun y => trueH_size ht hv y i k) u
  refine hr.norm.mono' (continuous_test ht hv u i k q).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have he : rowValue q (fitted θ v) (fun s => trueH θ v s i k) u y =
      (actualTest θ v u i k q y:ℂ) := by
    rw [rowValue,←Complex.ofReal_sub y u,real_phi]
    cases q <;> simp [testFactor,actualTest,kernelReal,V13.Flow.D,V13.Flow.E,mul_assoc]
  rw [he,Complex.norm_real]

theorem test_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (q : Bool) (u : ℝ) :
    (∫ y, kernelReal q (postAt (trialCells θ v) sourcePdf t y) y u *
      Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) =
    ∑ k, (∫ y, actualTest θ (along v t) u i k q y)*scaledVel v k := by
  have hi (k : Fin 11) (_ : k ∈ Finset.univ) :
      Integrable (fun y => actualTest θ (along v t) u i k q y*scaledVel v k) :=
    (real_integrable ht (along_small hv ha) u i k q).mul_const _
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [trial_receiver θ v t y,Hrow_columns θ v h₇,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold actualTest
  ring

def bColumn (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (x u : ℝ) :=
  0.04*(u-x)*unitLift i k - ∫ y, actualTest θ v u i k false y

theorem gfield_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (x : ℝ) :
    gfield (n:=12) (trialCells θ v) sourcePdf 0.04 t i x =
    ∑ k, gColumn θ (along v t) i k (raised θ (along v t) i x)*scaledVel v k := by
  let u := raised θ (along v t) i x
  have hh := test_linear ht hv h₇ ha i true u
  change 0.04*lifted v i - (∫ y, V13.Flow.D (postAt (trialCells θ v) sourcePdf t y) y
    (val (trialCells θ v i) t x)*Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) = _
  rw [trial_value]
  simp only [gColumn,realG,sub_mul,Finset.sum_sub_distrib,←mul_assoc]
  refine congrArg₂ (· - ·) ?_ hh
  rw [lift_decompose,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bRow_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (i : Fin 13) (x : ℝ) :
    bRow (n:=12) (trialCells θ v) sourcePdf 0.04 t x (realSignal θ i x) (lifted v i) =
    ∑ k, bColumn θ (along v t) i k x (raised θ (along v t) i x)*scaledVel v k := by
  let u := raised θ (along v t) i x
  have hh := test_linear ht hv h₇ ha i false u
  change 0.04*(val (trialCells θ v i) t x-x)*lifted v i -
    (∫ y, V13.Flow.E (postAt (trialCells θ v) sourcePdf t y) y (val (trialCells θ v i) t x)*
    Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t) = _
  rw [trial_value]
  simp only [bColumn,sub_mul,Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ hh
  rw [lift_decompose,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ellipse

end Wits.Gaussian.V14.Phase

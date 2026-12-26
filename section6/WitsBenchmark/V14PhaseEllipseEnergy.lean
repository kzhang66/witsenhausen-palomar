/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseSeams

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

variable {θ a : ℝ} {v w : Fin 14 → ℝ}

def bodyMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (q : Bool) :=
  pairMatrix θ v w (fun i k => bulkColumn θ w i k q) (gColumn θ w)

def sampleMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (q : Bool) (k l : Fin 11) :=
  ∑ i, mixedMesh θ v w i (profileProduct θ w q k l i)

theorem contribution_pad (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (q : Bool) (k l : Fin 11) :
    |bodyMatrix θ v w q k l - sampleMatrix θ v w q k l| ≤ matrixPad :=
  (final_matrix_pad ht hv hw q k l).le

theorem response_identity (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    responseEnergy θ v x a =
    quad11 (bodyMatrix θ (along v x) (along v a) true) (scaledVel v) := by
  refine Eq.trans ?_ (finite_pair θ (along v x) (along v a) _ _
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous)
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous) (scaledVel v))
  unfold responseEnergy pairing
  simp_rw [gfield_linear ht hv h₇ ha]
  rfl

theorem cross_identity (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    crossEnergy θ v x a =
    quad11 (fun k l => bodyMatrix θ (along v x) (along v a) false k l +
      seamMatrix θ (along v x) (along v a) k l) (scaledVel v) := by
  rw [crossEnergy,gram,quad_add,seam_sum ht hv h₇ ha]
  congr 1
  refine Eq.trans ?_ (finite_pair θ (along v x) (along v a) _ _
    (fun i k => (bulk_analytic ht (along_small hv ha) i k false).continuous)
    (fun i k => (bulk_analytic ht (along_small hv ha) i k true).continuous) (scaledVel v))
  unfold pairing
  simp_rw [gfield_linear ht hv h₇ ha]
  have he (i : Fin 13) (y : ℝ) : fieldQ (n:=12) (trialCells θ v) i y =
      ∑ k, unitLift i k*scaledVel v k := lift_decompose _ _
  simp_rw [he]
  rfl

def exactNodes (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  gColumn θ w i k (raised θ w i (moveX θ v i j))

def weights (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) :=
  moveM θ v (i,j)

theorem samples_eq (θ : ℝ) (v w : Fin 14 → ℝ) :
    sampleMatrix θ v w true = nodeForm (weights θ v) (exactNodes θ v w) := rfl

theorem samples_cross (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :
    sampleMatrix θ v w false k l =
    ∑ i, ∑ j, weights θ v i j*(unitLift i k*exactNodes θ v w i j l) := rfl

end Ellipse

end Wits.Gaussian.V14.Phase

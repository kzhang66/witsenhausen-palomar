/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseColumns
public import WitsBenchmark.V14PhaseEllipseStripKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ c : ℝ} {v : Fin 14 → ℝ} {z : ℂ} {i : Fin 13}

def stripBulk (θ : ℝ) (v : Fin 14 → ℝ) (z : ℂ) (i : Fin 13) : ℂ :=
  (∑ j, cWeight (moveM θ v) (moveU θ v) z (i,j)*
    testFactor true (cReceiver (moveM θ v) (moveU θ v) z) z (moveU θ v (i,j))) /
    cDensity (moveM θ v) (moveU θ v) z

def stripEdge (θ : ℝ) (v : Fin 14 → ℝ) (z : ℂ) (c : ℝ) (i : Fin 13) : ℂ :=
  ((sourcePdf c:ℂ)*complexPhi (z-raised θ v i c))*
    ((raised θ v i c:ℂ)-cReceiver (moveM θ v) (moveU θ v) z) /
    cDensity (moveM θ v) (moveU θ v) z

def stripH (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (z : ℂ) : ℂ :=
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  cColumn (fun l => (qLift l k-qLift i k)/lam k) (stripBulk θ v z)
    (lam k)⁻¹ (stripEdge θ v z c j.castSucc) (stripEdge θ v z c j.succ)

end Ellipse

end Wits.Gaussian.V14.Phase

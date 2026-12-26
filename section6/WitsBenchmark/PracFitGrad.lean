/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBend_M
public import WitsBenchmark.PracBasis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def probeGrad (z : ℝ) :=
  (0.03811411)*z^0 + (0.47444771)*z^1 + (0.0720212)*z^2 + (-0.04808599)*z^3 + (-0.00391839)*z^4 + (0.00167334)*z^5

def probeGradF0 (z : ℝ) := val0 1.3 (probeGrad z) (1.93-0.73*z) (-0.73) 0
def probeGradM0 : ℝ :=
  (-9072076174001530557/32500000000000000000)

def probeGradF1 (z : ℝ) := val1 1.3 (probeGrad z) (1.93-0.73*z) (-0.73) (z-0.52) (1+0.52*(z-0.52)) (2*0.52+0.52^2*(z-0.52))
def probeGradM1 : ℝ :=
  (91596784018117710896804996874707/61988830566406250000000000000000)

def probeGradF2 (z : ℝ) := val2 1.3 (probeGrad z) (z-0.52) (1+0.52*(z-0.52))
def probeGradM2 : ℝ :=
  (43886723937234582180217822781033/96857547760009765625000000000000)

end Wits.Gaussian.Local.Low

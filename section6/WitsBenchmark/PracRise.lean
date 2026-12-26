/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFitGrad0_M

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

theorem steep (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0) (hr : R h 0 < 0.16) :
    0.08*(4.15-0.52)+0.003 < deriv (R h) 0.52 := by
  have hh := three_terms (d := 0.52) (g := probeGradF1) (h := probeGradF2)
    (by unfold probeGradF1 val1 probeGrad;fun_prop)
    (by unfold probeGradF2 val2 probeGrad;fun_prop)
    probeGrad_avg0 probeGrad_avg1 probeGrad_avg2
  have hi := hh.mono (avg_gradLoss hc hb hg) (fun z => by
    refine le_trans (residual (by norm_num : (0:ℝ)<1.3) (grad_floor z) (-0.73) 0 (h z)
      (probeGrad z) (1+0.52*(z-0.52)) (2*0.52+0.52^2*(z-0.52))) (le_of_eq ?_)
    unfold gradLoss tiltDer score
    ring)
  have h2 : 0 ≤ probeGradM2 := by norm_num [probeGradM2]
  have ht := mul_le_mul_of_nonneg_right (expo_le (by norm_num : (0:ℝ) ≤ 0.52^2) (by norm_num)) h2
  linarith only [ha,hr,probeGrad_pos,hi,ht]

end Wits.Gaussian.Local.Low

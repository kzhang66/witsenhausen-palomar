/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFitNear0_M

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

theorem probeNear_bend (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 0 ≤ d) (hu : d ≤ 0.32) (hr : R h (-d) < 0.16)
    (hs : deriv (R h) 0 ≤ 0.08*(4.15-d)) : 0.203 < deriv (deriv (R h)) 0/2 := by
  have hh := three_terms (d := -d) (g := probeNearF1 d) (h := probeNearF2)
    (by unfold probeNearF1 val1 probeNear rawB rawA;fun_prop)
    (by unfold probeNearF2 val2 probeNear;fun_prop)
    (probeNear_avg0 d) (probeNear_avg1 d) (probeNear_avg2 d)
  have hi := hh.mono (avg_bendLoss hc hb hg d 2.1 0.05) (fun z =>
    bend_lower (by norm_num : (0:ℝ)<1.32)
      (bend_floor (by norm_num : (0:ℝ)<2.1) hl hu (by norm_num [baseCap]) (by norm_num [baseCap]) z)
      (probeNear z))
  have h2 : 0 ≤ probeNearM2 d := by
    rw [← (probeNear_avg2 d).2]
    exact integral_nonneg (fun z => by unfold probeNearF2 val2;positivity)
  have ht := mul_le_mul_of_nonneg_right
    (expo_le (sq_nonneg (-d)) (by nlinarith [hl,hu] : (-d)^2 ≤ 1)) h2
  linarith only [hr,hs,probeNear_pos hl hu,hi,ht]

end Wits.Gaussian.Local.Low

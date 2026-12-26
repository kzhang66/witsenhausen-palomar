/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFitMid0_M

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

theorem probeMid_bend (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 0.32 ≤ d) (hu : d ≤ 0.43) (hr : R h (-d) < 0.16)
    (hs : deriv (R h) 0 ≤ 0.08*(4.15-d)) : 0.203 < deriv (deriv (R h)) 0/2 := by
  have hh := three_terms (d := -d) (g := probeMidF1 d) (h := probeMidF2)
    (by unfold probeMidF1 val1 probeMid rawB rawA;fun_prop)
    (by unfold probeMidF2 val2 probeMid;fun_prop)
    (probeMid_avg0 d) (probeMid_avg1 d) (probeMid_avg2 d)
  have hi := hh.mono (avg_bendLoss hc hb hg d 2.38 0.35) (fun z =>
    bend_lower (by norm_num : (0:ℝ)<1.52)
      (bend_floor (by norm_num : (0:ℝ)<2.38) hl hu (by norm_num [baseCap]) (by norm_num [baseCap]) z)
      (probeMid z))
  have h2 : 0 ≤ probeMidM2 d := by
    rw [← (probeMid_avg2 d).2]
    exact integral_nonneg (fun z => by unfold probeMidF2 val2;positivity)
  have ht := mul_le_mul_of_nonneg_right
    (expo_le (sq_nonneg (-d)) (by nlinarith [hl,hu] : (-d)^2 ≤ 1)) h2
  linarith only [hr,hs,probeMid_pos hl hu,hi,ht]

end Wits.Gaussian.Local.Low

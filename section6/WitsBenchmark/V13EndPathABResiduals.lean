/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABCap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def force7 := solve7 (phaseSamples force430)
def paddedEndpoint := val430 (source430 (phaseCut pinned 13))+1/10^110
def codeSumD7 := 1.00001*((∑ k ∈ seamSet true, paddedCut k*Db k^2)+
  paddedEndpoint*amplitude7 force7^2)+1/10^33

theorem extra_square : sumD7 ≤ codeSumD7 := by
  have hc : |phaseCut pinned 13| ≤ 50 := by rw [switch_zero];exact (cut_radius _).trans (by norm_num)
  have hh := (abs_le.mp (phase_source hc)).1
  have hp : 0 ≤ paddedEndpoint := by
    rw [paddedEndpoint]
    linarith only [hh,eps430_tiny,sourcePdf_pos (phaseCut pinned 13)]
  unfold sumD7 codeSumD7
  linarith only [mul_nonneg hp (sq_nonneg (amplitude7 force7))]

theorem residuals_from_samples (ht : |θ-pinned| ≤ 0.000000035)
    (hG : ∀ i j, PhaseDisk (fun t => meshG t i j))
    (hD : ∀ k, PhaseDisk (fun t => costJump true t k))
    (hg : sumG7 < 1.767/10^30) (hd : codeSumD7 < 2.66/10^32) : phaseResiduals θ := by
  constructor
  · refine le_trans ?_ hg.le
    unfold totalBody sumG7
    simp only [Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => Gbound7 ht i j (hG i j)) le_rfl
  refine le_trans ?_ (extra_square.trans hd.le)
  unfold totalCostTerm sumD7
  rw [Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun k _ => Dbound7 ht k (hD k)) le_rfl

end Wits.Gaussian.V13.FixedPath

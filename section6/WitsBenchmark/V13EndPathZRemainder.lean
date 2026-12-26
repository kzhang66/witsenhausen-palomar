/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZExpansion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {f : ℝ → ℝ} {B r : ℝ} {F : ℂ → ℂ}

def truncW (F : ℂ → ℂ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, x^k*tcoeff F k

theorem positive_B (h : DiskBound f F B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 (by norm_num))

theorem series_tail (h : DiskBound f F B) (hx : |x| ≤ r) (hr : r ≤ 1.001) (n : ℕ) :
    |f x-truncW F n x| ≤ B*(r/3.5)^n*(1-r/3.5)⁻¹ := by
  have hr₀ := (abs_nonneg _).trans hx
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ r/3.5 by positivity)
    (by rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3.5)];linarith)
  have hh := (hasSum_nat_add_iff' n).mpr (h.sum_series (hx.trans hr))
  rw [← Real.norm_eq_abs]
  refine hh.norm_le_of_bounded (hg.mul_left (B*(r/3.5)^n)) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx (k+n)) (h.coefficient _)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [←mul_assoc, mul_comm (r^(k+n)),mul_assoc,←mul_pow,←div_eq_mul_inv, pow_add]
  exact le_of_eq (by ring)

theorem error45 (h : DiskBound f F 1000000) (hx : |x| ≤ 1.00061) :
    |f x-truncW F 46 x| < 1.4/10^19 :=
  (series_tail h hx (by norm_num) 46).trans_lt (by norm_num)

theorem error95 (h : DiskBound f F B) (hx : |x| ≤ 1) :
    |f x-truncW F 96 x| ≤ B*((3.5:ℝ)⁻¹)^96*1.4 := by
  have he := series_tail h hx (by norm_num) 96
  rw [one_div,show (1-(3.5:ℝ)⁻¹)⁻¹ = 1.4 by norm_num] at he
  exact he

end Wits.Gaussian.V13.FixedPath
